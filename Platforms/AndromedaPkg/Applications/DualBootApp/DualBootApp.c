/** @file  DualBootApp.c  —  K20 Pro 双系统切换器（UEFI 应用骨架）

  设计要点
  ----------
  1. 不编进固件：作为 .efi 放在 ESP，由 Mu 的 Boot Manager 启动。
  2. 选 Android：把 ESP 上的 android/boot.img 写进 GPT 名为 boot 的分区，
     然后 ColdReset；ABL 重新上电后加载的即为 Android 内核。
  3. 选 Windows：直接返回 EFI_SUCCESS，交回固件继续按原顺序引导。
  4. 所有写操作前后都校验（magic / 回读），失败只报错不重启。

  待办 / 需实测
  ----------
  - 音量键能否通过 ConIn 读到（取决于 Mu 的按键映射）
  - 中文字形依赖固件自带字体，图形字体缺失时需换成点阵图
  - 触摸暂未支持
**/

#include <Uefi.h>
#include <Library/UefiLib.h>
#include <Library/UefiBootServicesTableLib.h>
#include <Library/UefiRuntimeServicesTableLib.h>
#include <Library/MemoryAllocationLib.h>
#include <Library/BaseMemoryLib.h>
#include <Library/PrintLib.h>
#include <Library/DevicePathLib.h>

#include <Guid/FileInfo.h>
#include <Protocol/GraphicsOutput.h>
#include <Protocol/SimpleFileSystem.h>
#include <Protocol/BlockIo.h>
#include <Protocol/PartitionInfo.h>
#include <Protocol/HiiFont.h>
#include <Protocol/DevicePath.h>
#include <Protocol/LoadedImage.h>
#include <Protocol/AbsolutePointer.h>
#include <Protocol/DevicePathFromText.h>
/* PartitionInfo.h 与 PartitionTableUpdate.h 的宏冲突，先清掉再引入 BootLib 头 */
#undef PARTITION_TYPE_MBR
#undef PARTITION_TYPE_GPT
#undef MBR_SIGNATURE
#include <Library/BootLinux.h>
#include <Library/Board.h>

/* 避免与 Protocol/PartitionInfo.h 的宏冲突，这里只声明需要的函数 */
EFI_STATUS EnumeratePartitions (VOID);
VOID       UpdatePartitionEntries (VOID);

/* A-only 设备不需要 A/B 重试计数，这里提供桩实现补齐链接 */
BOOLEAN IsABRetryCountUpdateRequired (VOID)
{
  return FALSE;
}
#include "font5x7.h"

#define UI_BG       0x000B0D10
#define UI_CARD     0x00151A21
#define UI_CARD_SEL 0x00101A2B
#define UI_LINE     0x002A323D
#define UI_TEXT     0x00E8EDF5
#define UI_DIM      0x008A96A8
#define UI_ACCENT   0x004FC3F7
#define UI_WARN     0x00FFB020
#define UI_WHITE    0x00FFFFFF

#define IMG_WIN     L"\\android\\windows.bmp"
#define IMG_AND     L"\\android\\android.bmp"
#define IMG_BOOT    L"\\android\\boot.img"

#ifndef ARRAY_SIZE
#define ARRAY_SIZE(a) (sizeof (a) / sizeof ((a)[0]))
#endif

#define TIMEOUT_SEC  10
#define MAX_IMG_SIZE (160u * 1024u * 1024u)

typedef enum { SEL_WINDOWS = 0, SEL_ANDROID = 1, SEL_ADVANCED = 2 } SELECTION;
typedef enum { ADV_RECOVERY = 0, ADV_FASTBOOT = 1, ADV_REBOOT = 2, ADV_ANDROID = 3, ADV_TWRP = 4, ADV_FWLOAD = 5, ADV_BACK = 6 } ADVITEM;

STATIC EFI_GRAPHICS_OUTPUT_PROTOCOL *mGop      = NULL;
STATIC EFI_DEVICE_PATH_PROTOCOL     *mEspDevPath = NULL;
STATIC UINTN                         mSfsCount   = 0;
STATIC BOOLEAN                       mEspOk      = FALSE;
STATIC EFI_HANDLE                    mOwnDevHandle = NULL;
STATIC EFI_STATUS                    mChainStatus  = 0;
STATIC EFI_ABSOLUTE_POINTER_PROTOCOL *mAbsPtr      = NULL;
STATIC UINTN                         mWaitCount    = 2;
extern CHAR8                        *gDualBootPartOverride;
extern UINT32                        gBootTrace[32];
extern UINT32                        gBootTraceIdx;
extern UINT32                        gBootDbg[16];
extern UINT64                        gForceDtAddr;
extern UINT64                        gForceKernelAddr;
extern UINT64                        gForceRamdiskAddr;
extern VOID                         *gForceSocDtb;
extern UINT32                        gForceSocDtbSize;
STATIC UINTN                         mChainPath    = 0;
STATIC EFI_STATUS                    mChainStat[4] = {0,0,0,0};
STATIC EFI_FILE_PROTOCOL            *mRootForLog = NULL;
STATIC EFI_HII_FONT_PROTOCOL        *mFont     = NULL;
STATIC UINTN                         mWidth    = 0;
STATIC UINTN                         mHeight   = 0;
STATIC EFI_IMAGE_OUTPUT             *mBlt      = NULL;

STATIC CONST CHAR16 *mTitle   = L"K20 PRO DUAL BOOT";
STATIC CONST CHAR16 *mSub     = L"SELECT SYSTEM";
STATIC CONST CHAR16 *mWinName = L"WINDOWS 11";
STATIC CONST CHAR16 *mWinDesc = L"ARM64 / ESP BOOT";
STATIC CONST CHAR16 *mAndName = L"ANDROID";
STATIC CONST CHAR16 *mAndDesc = L"WRITE BOOT + REBOOT";
STATIC CONST CHAR16 *mHint    = L"VOL+/- SELECT   POWER = OK";
STATIC CONST CHAR16 *mConfirm = L"SWITCH TO ANDROID?";
STATIC CONST CHAR16 *mConfirm2= L"WILL WRITE BOOT PARTITION";
STATIC CONST CHAR16 *mYesNo   = L"VOL+ YES    VOL- NO";

/* ------------------------------------------------------------------ */
/* 基础绘图                                                            */
/* ------------------------------------------------------------------ */

STATIC EFI_GRAPHICS_OUTPUT_BLT_PIXEL
MakePixel (UINT32 Rgb)
{
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL P;
  P.Blue     = (UINT8)( Rgb        & 0xFF);
  P.Green    = (UINT8)((Rgb >> 8)  & 0xFF);
  P.Red      = (UINT8)((Rgb >> 16) & 0xFF);
  P.Reserved = 0;
  return P;
}

STATIC EFI_STATUS
FillRect (UINTN X, UINTN Y, UINTN W, UINTN H, UINT32 Rgb)
{
  EFI_STATUS                         Status;
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL      Pixel;
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL     *Row;
  UINTN                              i;

  if (mGop == NULL || W == 0 || H == 0) {
    return EFI_INVALID_PARAMETER;
  }
  if (X + W > mWidth)  { W = mWidth  - X; }
  if (Y + H > mHeight) { H = mHeight - Y; }

  Pixel.Blue  = (UINT8)(Rgb & 0xFF);
  Pixel.Green = (UINT8)((Rgb >> 8) & 0xFF);
  Pixel.Red   = (UINT8)((Rgb >> 16) & 0xFF);
  Pixel.Reserved = 0;

  Row = AllocatePool (W * sizeof (EFI_GRAPHICS_OUTPUT_BLT_PIXEL));
  if (Row == NULL) {
    return EFI_OUT_OF_RESOURCES;
  }
  for (i = 0; i < W; i++) {
    Row[i] = Pixel;
  }

  for (i = 0; i < H; i++) {
    Status = mGop->Blt (
      mGop, Row, EfiBltBufferToVideo,
      0, 0, X, Y + i, W, 1, 0
      );
    if (EFI_ERROR (Status)) {
      break;
    }
  }

  FreePool (Row);
  return Status;
}

STATIC VOID
StageColor (UINT32 Rgb)
{
  if (mGop == NULL) {
    return;
  }
  FillRect (0, 0, mWidth, mHeight, Rgb);
  gBS->Stall (700000);
}

STATIC VOID
StrokeRect (UINTN X, UINTN Y, UINTN W, UINTN H, UINTN T, UINT32 Rgb)
{
  FillRect (X, Y, W, T, Rgb);
  FillRect (X, Y + H - T, W, T, Rgb);
  FillRect (X, Y, T, H, Rgb);
  FillRect (X + W - T, Y, T, H, Rgb);
}

STATIC UINTN
DbStrLen (CONST CHAR16 *S)
{
  UINTN N = 0;
  while (S != NULL && S[N] != 0) N++;
  return N;
}

/* 用内置 5x7 点阵字体画 ASCII 字符串，Scale 为放大倍数 */
STATIC VOID
DrawText (UINTN X, UINTN Y, CONST CHAR16 *Str, UINT32 Rgb, UINT32 BgRgb, UINTN Scale)
{
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL *Buf;
  UINTN                          Len, W, H, i, r, c, gi;
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL  Fg;

  if (Str == NULL || Scale == 0) {
    return;
  }
  Len = DbStrLen (Str);
  if (Len == 0) {
    return;
  }
  W = Len * 6 * Scale;
  H = 7 * Scale;

  Buf = AllocatePool (W * H * sizeof (EFI_GRAPHICS_OUTPUT_BLT_PIXEL));
  if (Buf == NULL) {
    return;
  }
  Fg = MakePixel (Rgb);
  {
    EFI_GRAPHICS_OUTPUT_BLT_PIXEL Bg = MakePixel (BgRgb);
    for (i = 0; i < W * H; i++) {
      Buf[i] = Bg;
    }
  }

  for (i = 0; i < Len; i++) {
    CHAR16 Ch = Str[i];
    UINTN  Off = 0;
    BOOLEAN Found = FALSE;
    for (gi = 0; gi < FONT_COUNT; gi++) {
      if ((CHAR16)mFontChars[gi] == Ch) {
        Off = gi;
        Found = TRUE;
        break;
      }
    }
    if (!Found) {
      continue;
    }
    for (r = 0; r < 7; r++) {
      UINT8 Row = mFont5x7[Off][r];
      for (c = 0; c < 5; c++) {
        if ((Row & (0x10 >> c)) == 0) {
          continue;
        }
        {
          UINTN px, py;
          for (py = 0; py < Scale; py++) {
            for (px = 0; px < Scale; px++) {
              UINTN idx = (r * Scale + py) * W + (i * 6 + c) * Scale + px;
              if (idx < W * H) {
                Buf[idx] = Fg;
              }
            }
          }
        }
      }
    }
  }

  for (r = 0; r < H; r++) {
    if (Y + r >= mHeight) break;
    mGop->Blt (mGop, Buf + r * W, EfiBltBufferToVideo,
               0, 0, X, Y + r, W, 1, W * sizeof (EFI_GRAPHICS_OUTPUT_BLT_PIXEL));
  }
  FreePool (Buf);
}

/* ------------------------------------------------------------------ */
/* BMP 解码（仅 24/32bpp BI_RGB，bottom-up）                            */
/* ------------------------------------------------------------------ */

STATIC EFI_STATUS
BlitBmp (CONST UINT8 *Data, UINTN Size, UINTN DstX, UINTN DstY, UINTN MaxW, UINTN MaxH, UINT32 BackColor)
{
  UINT32                        DataOffset, HdrSize;
  INT32                         W, H;
  UINT16                        Bpp;
  UINT32                        Compression;
  UINTN                         RowBytes, SrcStride, DstStride;
  EFI_GRAPHICS_OUTPUT_BLT_PIXEL *Buf;
  UINTN                         x, y, Row;
  UINT8                         R, G, B, A;

  if (Size < 54 || Data[0] != 'B' || Data[1] != 'M') {
    return EFI_INVALID_PARAMETER;
  }

  DataOffset  = *(UINT32 *)(Data + 10);
  HdrSize     = *(UINT32 *)(Data + 14);
  W           = *(INT32  *)(Data + 18);
  H           = *(INT32  *)(Data + 22);
  Bpp         = *(UINT16 *)(Data + 28);
  Compression = *(UINT32 *)(Data + 30);

  if ((Bpp != 24 && Bpp != 32) || Compression != 0 || W <= 0 || H == 0) {
    return EFI_UNSUPPORTED;
  }

  SrcStride = ((UINTN)W * (Bpp / 8) + 3) & ~(UINTN)3;
  RowBytes  = (UINTN)W * sizeof (EFI_GRAPHICS_OUTPUT_BLT_PIXEL);

  Buf = AllocatePool (RowBytes * (UINTN)(H < 0 ? -H : H));
  if (Buf == NULL) {
    return EFI_OUT_OF_RESOURCES;
  }

  for (y = 0; y < (UINTN)(H < 0 ? -H : H); y++) {
    Row = (H > 0) ? (UINTN)(H - 1 - y) : y;   /* bottom-up */
    for (x = 0; x < (UINTN)W; x++) {
      CONST UINT8 *P = Data + DataOffset + Row * SrcStride + x * (Bpp / 8);
      B = P[0]; G = P[1]; R = P[2];
      A = (Bpp == 32) ? P[3] : 0xFF;
      if (A != 0xFF) {
        UINT8 Br = (UINT8)((BackColor >> 16) & 0xFF);
        UINT8 Bg = (UINT8)((BackColor >> 8)  & 0xFF);
        UINT8 Bb = (UINT8)( BackColor        & 0xFF);
        R = (UINT8)((R * A + Br * (255 - A)) / 255);
        G = (UINT8)((G * A + Bg * (255 - A)) / 255);
        B = (UINT8)((B * A + Bb * (255 - A)) / 255);
      }
      Buf[y * (UINTN)W + x].Red = R;
      Buf[y * (UINTN)W + x].Green = G;
      Buf[y * (UINTN)W + x].Blue = B;
      Buf[y * (UINTN)W + x].Reserved = 0;
    }
  }

  DstStride = RowBytes;
  for (y = 0; y < (UINTN)(H < 0 ? -H : H); y++) {
    if (DstY + y >= mHeight) break;
    mGop->Blt (mGop, Buf + y * (UINTN)W, EfiBltBufferToVideo,
               0, 0, DstX, DstY + y, (UINTN)W, 1, DstStride);
  }

  FreePool (Buf);
  return EFI_SUCCESS;
}

/* ------------------------------------------------------------------ */
/* 文件系统                                                            */
/* ------------------------------------------------------------------ */

STATIC EFI_DEVICE_PATH_PROTOCOL *
GetOwnDevicePath (EFI_HANDLE ImageHandle)
{
  EFI_STATUS                 Status;
  EFI_LOADED_IMAGE_PROTOCOL *Li = NULL;
  EFI_DEVICE_PATH_PROTOCOL  *Dp = NULL;

  Status = gBS->HandleProtocol (ImageHandle, &gEfiLoadedImageProtocolGuid, (VOID **)&Li);
  if (EFI_ERROR (Status) || Li == NULL || Li->DeviceHandle == NULL) {
    return NULL;
  }
  mOwnDevHandle = Li->DeviceHandle;
  Status = gBS->HandleProtocol (Li->DeviceHandle, &gEfiDevicePathProtocolGuid, (VOID **)&Dp);
  if (EFI_ERROR (Status)) {
    return NULL;
  }
  return Dp;
}

STATIC VOID
ConnectAll (VOID)
{
  EFI_STATUS  Status;
  EFI_HANDLE *Handles = NULL;
  UINTN       Count = 0, i;

  Status = gBS->LocateHandleBuffer (AllHandles, NULL, NULL, &Count, &Handles);
  if (EFI_ERROR (Status)) {
    return;
  }
  for (i = 0; i < Count; i++) {
    gBS->ConnectController (Handles[i], NULL, NULL, TRUE);
  }
  FreePool (Handles);
}

STATIC BOOLEAN
FileExists (EFI_FILE_PROTOCOL *Root, CONST CHAR16 *Path)
{
  EFI_FILE_PROTOCOL *F = NULL;
  if (Root == NULL || Path == NULL) {
    return FALSE;
  }
  if (EFI_ERROR (Root->Open (Root, &F, (CHAR16 *)Path, EFI_FILE_MODE_READ, 0))) {
    return FALSE;
  }
  F->Close (F);
  return TRUE;
}

STATIC EFI_FILE_PROTOCOL *
OpenEspRoot (VOID)
{
  EFI_STATUS                      Status;
  EFI_HANDLE                     *Handles = NULL;
  UINTN                           Count = 0, i;
  EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *Fs;
  EFI_FILE_PROTOCOL              *Root = NULL;
  EFI_FILE_PROTOCOL              *FirstRoot = NULL;

  Status = gBS->LocateHandleBuffer (ByProtocol, &gEfiSimpleFileSystemProtocolGuid,
                                    NULL, &Count, &Handles);
  if (EFI_ERROR (Status)) {
    return NULL;
  }
  mSfsCount = Count;

  for (i = 0; i < Count; i++) {
    EFI_FILE_PROTOCOL *R = NULL;

    if (EFI_ERROR (gBS->HandleProtocol (Handles[i], &gEfiSimpleFileSystemProtocolGuid, (VOID **)&Fs))) {
      continue;
    }
    if (EFI_ERROR (Fs->OpenVolume (Fs, &R)) || R == NULL) {
      continue;
    }

    /* 优先：就是加载我们的那个卷 */
    if (mOwnDevHandle != NULL && Handles[i] == mOwnDevHandle) {
      EFI_DEVICE_PATH_PROTOCOL *Dp = NULL;
      if (!EFI_ERROR (gBS->HandleProtocol (Handles[i], &gEfiDevicePathProtocolGuid, (VOID **)&Dp)) && Dp != NULL) {
        mEspDevPath = Dp;      /* 以实际选中的卷为准 */
      }
      Root = R;
      break;
    }

    /* 其次：含我们需要的文件 */
    if (FileExists (R, L"\\android\\boot.img") ||
        FileExists (R, L"\\EFI\\Microsoft\\Boot\\bootmgfw_orig.efi") ||
        FileExists (R, L"\\EFI\\DualBoot\\DualBootApp.efi")) {
      if (mEspDevPath == NULL) {
        gBS->HandleProtocol (Handles[i], &gEfiDevicePathProtocolGuid, (VOID **)&mEspDevPath);
      }
      Root = R;
      break;
    }

    if (FirstRoot == NULL) {
      FirstRoot = R;
    }
  }

  FreePool (Handles);

  if (Root == NULL) {
    Root = FirstRoot;
  }
  return Root;
}

STATIC EFI_STATUS
ReadWholeFile (EFI_FILE_PROTOCOL *Dir, CONST CHAR16 *Path, UINT8 **OutBuf, UINTN *OutSize)
{
  EFI_STATUS         Status;
  EFI_FILE_PROTOCOL *File = NULL;
  EFI_FILE_INFO     *Info = NULL;
  UINTN              InfoSize = 0, Size;
  UINT8             *Buf;

  Status = Dir->Open (Dir, &File, (CHAR16 *)Path, EFI_FILE_MODE_READ, 0);
  if (EFI_ERROR (Status)) {
    return Status;
  }

  Status = File->GetInfo (File, &gEfiFileInfoGuid, &InfoSize, NULL);
  if (Status != EFI_BUFFER_TOO_SMALL) { File->Close (File); return Status; }
  Info = AllocatePool (InfoSize);
  if (Info == NULL) { File->Close (File); return EFI_OUT_OF_RESOURCES; }
  Status = File->GetInfo (File, &gEfiFileInfoGuid, &InfoSize, Info);
  if (EFI_ERROR (Status)) { FreePool (Info); File->Close (File); return Status; }

  Size = (UINTN)Info->FileSize;
  FreePool (Info);
  if (Size == 0 || Size > MAX_IMG_SIZE) { File->Close (File); return EFI_LOAD_ERROR; }

  Buf = AllocatePool (Size);
  if (Buf == NULL) { File->Close (File); return EFI_OUT_OF_RESOURCES; }

  Status = File->Read (File, &Size, Buf);
  File->Close (File);
  if (EFI_ERROR (Status)) { FreePool (Buf); return Status; }

  *OutBuf  = Buf;
  *OutSize = Size;
  return EFI_SUCCESS;
}

/* ------------------------------------------------------------------ */
/* 分区与写入                                                          */
/* ------------------------------------------------------------------ */

STATIC VOID LogMsg (CONST CHAR16 *Msg);

STATIC VOID
DumpPartitionNames (VOID)
{
  EFI_STATUS                   Status;
  EFI_HANDLE                  *Handles = NULL;
  UINTN                        Count = 0, i, Shown = 0;
  EFI_PARTITION_INFO_PROTOCOL *Pi;

  Status = gBS->LocateHandleBuffer (ByProtocol, &gEfiPartitionInfoProtocolGuid,
                                    NULL, &Count, &Handles);
  if (EFI_ERROR (Status)) {
    LogMsg (L"DUMP_NO_PROTO");
    return;
  }
  {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"DUMP_N=%d", (UINT32)Count);
    LogMsg (Lb);
  }
  for (i = 0; i < Count && Shown < 60; i++) {
    CHAR16 Lb[80];
    if (EFI_ERROR (gBS->HandleProtocol (Handles[i], &gEfiPartitionInfoProtocolGuid, (VOID **)&Pi))) {
      continue;
    }
    if (Pi->Type != 2) {
      continue;
    }
    UnicodeSPrint (Lb, sizeof (Lb), L"P:%s t=%d", (CHAR16 *)Pi->Info.Gpt.PartitionName,
                   (UINT32)Pi->Type);
    LogMsg (Lb);
    Shown++;
  }
  FreePool (Handles);
}

STATIC EFI_BLOCK_IO_PROTOCOL *
FindPartitionByName (CONST CHAR16 *Name)
{
  EFI_STATUS                Status;
  EFI_HANDLE               *Handles = NULL;
  UINTN                     Count = 0, i;
  EFI_PARTITION_INFO_PROTOCOL *Pi;
  EFI_BLOCK_IO_PROTOCOL    *Bio = NULL;

  Status = gBS->LocateHandleBuffer (ByProtocol, &gEfiPartitionInfoProtocolGuid,
                                    NULL, &Count, &Handles);
  if (EFI_ERROR (Status)) {
    return NULL;
  }

  for (i = 0; i < Count; i++) {
    Status = gBS->HandleProtocol (Handles[i], &gEfiPartitionInfoProtocolGuid, (VOID **)&Pi);
    if (EFI_ERROR (Status)) continue;
    if (Pi->Type != 2) continue;
    if (Pi->Info.Gpt.PartitionName[0] == 0) continue;
    if (StrCmp ((CHAR16 *)Pi->Info.Gpt.PartitionName, (CHAR16 *)Name) == 0) {
      if (!EFI_ERROR (gBS->HandleProtocol (Handles[i], &gEfiBlockIoProtocolGuid, (VOID **)&Bio))) {
        break;
      }
    }
  }

  FreePool (Handles);
  if (Bio == NULL) {
    CHAR16 Lb[64];
    UnicodeSPrint (Lb, sizeof (Lb), L"PART_%s_NOTFOUND n=%d", (CHAR16 *)Name, (UINT32)Count);
    LogMsg (Lb);
  }
  return Bio;
}

/* 往 misc 分区写 ABL 命令，让下次启动进 recovery / fastboot */
STATIC EFI_STATUS
WriteMiscCommand (CONST CHAR8 *Cmd)
{
  EFI_BLOCK_IO_PROTOCOL *Bio;
  UINTN                  BlockSize, i;
  UINT8                 *Buf;
  EFI_STATUS             Status;

  Bio = FindPartitionByName (L"misc");
  if (Bio == NULL) {
    LogMsg (L"MISC_NO_PART");
    return EFI_NOT_FOUND;
  }
  if (Bio->Media == NULL) {
    LogMsg (L"MISC_NO_MEDIA");
    return EFI_NOT_FOUND;
  }
  if (!Bio->Media->MediaPresent) {
    LogMsg (L"MISC_NO_PRESENT");
    return EFI_NOT_FOUND;
  }
  if (Bio->Media->ReadOnly) {
    LogMsg (L"MISC_READONLY");
    return EFI_WRITE_PROTECTED;
  }
  {
    CHAR16 Lb[64];
    UnicodeSPrint (Lb, sizeof (Lb), L"MISC_BS=%d LS=%d", (UINT32)Bio->Media->BlockSize,
                   (UINT32)(Bio->Media->LastBlock & 0xFFFF));
    LogMsg (Lb);
  }
  BlockSize = Bio->Media->BlockSize;
  Buf = AllocatePool (BlockSize);
  if (Buf == NULL) {
    return EFI_OUT_OF_RESOURCES;
  }
  Status = Bio->ReadBlocks (Bio, Bio->Media->MediaId, 0, BlockSize, Buf);
  if (EFI_ERROR (Status)) {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"MISC_READ_ERR=0x%lx", (UINT64)Status);
    LogMsg (Lb);
    FreePool (Buf);
    return Status;
  }
  LogMsg (L"MISC_READ_OK");
  /* bootloader_message.command[32] 在偏移 0 */
  for (i = 0; i < 32; i++) {
    Buf[i] = 0;
  }
  for (i = 0; Cmd[i] != 0 && i < 31; i++) {
    Buf[i] = (UINT8)Cmd[i];
  }
  Status = Bio->WriteBlocks (Bio, Bio->Media->MediaId, 0, BlockSize, Buf);
  if (!EFI_ERROR (Status)) {
    Bio->FlushBlocks (Bio);
    LogMsg (L"MISC_WRITE_OK");
  } else {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"MISC_WRITE_ERR=0x%lx", (UINT64)Status);
    LogMsg (Lb);
  }
  FreePool (Buf);
  return Status;
}

/* 依据 boot 头部算出真实长度，去掉整分区转储的尾部空白 */
STATIC UINTN
TrimBootImageSize (CONST UINT8 *Img, UINTN Size)
{
  UINT32 *H = (UINT32 *)Img;
  UINT32 Hv, Ksz, Rsz, Ssz, Psz;
  UINTN  Need;

  if (Size < 4096) {
    return Size;
  }
  Hv  = H[10];
  /* 只对 v0 安卓引导裁剪；v1/v2/v3（如 TWRP）保持原样，避免裁掉 dtbo 区域 */
  if (Hv != 0) {
    return Size;
  }
  Ksz = H[2];
  Rsz = (Hv >= 3) ? H[3] : H[4];
  Ssz = (Hv >= 3) ? 0 : H[6];
  Psz = (Hv >= 3) ? 4096 : H[9];
  if (Psz < 512 || Psz > 65536) {
    Psz = 4096;
  }
  Need  = Psz;
  Need += ((Ksz + Psz - 1) / Psz) * Psz;
  Need += ((Rsz + Psz - 1) / Psz) * Psz;
  Need += ((Ssz + Psz - 1) / Psz) * Psz;
  if (Need > 4096 && Need <= Size) {
    return Need;
  }
  return Size;
}

/* 抹掉镜像尾部的 AVB 页脚（AVBf），让 ABL 视为未验证镜像放行 */
STATIC BOOLEAN
StripAvbFooter (UINT8 *Img, UINTN Size)
{
  UINTN Start, i;

  if (Img == NULL || Size < 128) {
    return FALSE;
  }
  Start = (Size > 65536) ? (Size - 65536) : 0;
  for (i = Size - 64; i > Start; i--) {
    if (Img[i] == 'A' && Img[i+1] == 'V' && Img[i+2] == 'B' && Img[i+3] == 'f') {
      ZeroMem (Img + i, 64);
      return TRUE;
    }
  }
  return FALSE;
}

/* 往 boot 镜像头部的 cmdline 追加参数，让 recovery 槽位也能正常启动安卓 */
STATIC VOID
PatchBootCmdline (UINT8 *Img, CONST CHAR8 *Extra)
{
  UINT32 *H = (UINT32 *)Img;
  UINT32  Hv;
  CHAR8  *Cmd;
  UINT32  Cap;
  UINTN   Len, i;

  Hv = H[10];
  if (Hv >= 3) {
    Cmd = (CHAR8 *)Img + 44;
    Cap = 1536;
  } else {
    Cmd = (CHAR8 *)Img + 64;
    Cap = 512;
  }
  for (Len = 0; Len < Cap && Cmd[Len] != 0; Len++) {
  }
  /* 已经加过就不重复 */
  for (i = 0; i + 5 < Len; i++) {
    if (Cmd[i] == 'f' && Cmd[i+1] == 'o' && Cmd[i+2] == 'r' &&
        Cmd[i+3] == 'c' && Cmd[i+4] == 'e') {
      return;
    }
  }
  {
    UINTN EL = 0;
    while (Extra[EL] != 0) EL++;
    if (Len + 1 + EL + 1 >= Cap) {
      return;
    }
    Cmd[Len++] = ' ';
    CopyMem (Cmd + Len, (VOID *)Extra, EL);
    Len += EL;
    Cmd[Len] = 0;
  }
}

/* 写完回读前 4KB 与源数据比对，确认真的写进去了 */
STATIC BOOLEAN
VerifyPartitionWrite (EFI_BLOCK_IO_PROTOCOL *Bio, CONST UINT8 *Image, UINTN Size)
{
  UINT8 *Chk = NULL;
  UINTN  Len = (Size < 4096) ? Size : 4096;
  BOOLEAN Ok = FALSE;

  if (Bio == NULL || Bio->Media == NULL || Image == NULL || Len == 0) {
    return FALSE;
  }
  Chk = AllocatePool (Len);
  if (Chk == NULL) {
    return FALSE;
  }
  if (!EFI_ERROR (Bio->ReadBlocks (Bio, Bio->Media->MediaId, 0, Len, Chk))) {
    Ok = (CompareMem (Chk, Image, Len) == 0);
  }
  FreePool (Chk);
  return Ok;
}

STATIC EFI_STATUS
WriteImageToBoot (EFI_BLOCK_IO_PROTOCOL *Bio, CONST UINT8 *Image, UINTN Size)
{
  EFI_STATUS Status;
  UINTN      BlockSize, Chunk, Offset;
  UINT8     *Tmp;
  UINT64     Capacity;

  if (Bio == NULL || Bio->Media == NULL || !Bio->Media->MediaPresent) {
    return EFI_NOT_FOUND;
  }
  if (Size < 8 || CompareMem (Image, "ANDROID!", 8) != 0) {
    return EFI_INVALID_PARAMETER;   /* 不是 Android boot image */
  }

  BlockSize = Bio->Media->BlockSize;
  Capacity  = (Bio->Media->LastBlock + 1) * BlockSize;
  if (Size > Capacity) {
    return EFI_VOLUME_FULL;
  }

  Chunk = 4 * 1024 * 1024;
  Chunk = (Chunk / BlockSize) * BlockSize;   /* 对齐到块 */
  if (Chunk == 0) Chunk = BlockSize;

  Tmp = AllocatePool (Chunk);
  if (Tmp == NULL) return EFI_OUT_OF_RESOURCES;

  for (Offset = 0; Offset < Size; Offset += Chunk) {
    UINTN Len = Size - Offset;
    if (Len > Chunk) Len = Chunk;
    UINTN BlocksThis = (Len + BlockSize - 1) / BlockSize;
    UINTN BytesThis  = BlocksThis * BlockSize;

    ZeroMem (Tmp, Chunk);
    CopyMem (Tmp, Image + Offset, Len);

    Status = Bio->WriteBlocks (Bio, Bio->Media->MediaId, Offset / BlockSize, BytesThis, Tmp);
    if (EFI_ERROR (Status)) {
      FreePool (Tmp);
      return Status;
    }
  }

  FreePool (Tmp);

  /* 回读校验首块 */
  Tmp = AllocatePool (BlockSize);
  if (Tmp != NULL) {
    Status = Bio->ReadBlocks (Bio, Bio->Media->MediaId, 0, BlockSize, Tmp);
    if (!EFI_ERROR (Status) && CompareMem (Tmp, Image, 8) != 0) {
      Status = EFI_DEVICE_ERROR;
    }
    FreePool (Tmp);
  }

  return Status;
}

/* ------------------------------------------------------------------ */
/* 调试日志（写到 ESP 的 \dualboot.log，TWRP 里可以读）                 */
/* ------------------------------------------------------------------ */

STATIC VOID
LogMsg (CONST CHAR16 *Msg)
{
  EFI_STATUS      Status;
  EFI_FILE_PROTOCOL *F = NULL;
  CHAR8           Ascii[128];
  UINTN           i, Len = 0;
  UINT64          Size = 0;
  UINTN           Wrote;

  if (mRootForLog == NULL) {
    return;
  }
  Status = mRootForLog->Open (mRootForLog, &F, L"\\dualboot.log",
             EFI_FILE_MODE_CREATE | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_READ, 0);
  if (EFI_ERROR (Status)) {
    return;
  }
  for (i = 0; Msg[i] != 0 && Len < sizeof (Ascii) - 2; i++) {
    Ascii[Len++] = (Msg[i] < 128) ? (CHAR8)Msg[i] : '?';
  }
  Ascii[Len++] = '\n';

  F->SetPosition (F, 0xFFFFFFFFFFFFFFFFULL);
  Status = F->GetPosition (F, &Size);
  F->SetPosition (F, Size);
  Wrote = Len;
  F->Write (F, &Wrote, Ascii);
  F->Flush (F);
  F->Close (F);
}

/* ------------------------------------------------------------------ */
/* 转发启动（把自己当成 Windows 引导的“外壳”）                          */
/* ------------------------------------------------------------------ */

STATIC EFI_STATUS
ChainloadFile (EFI_HANDLE ImageHandle, CONST CHAR16 *Path)
{
  EFI_STATUS                Status;
  EFI_DEVICE_PATH_PROTOCOL *DevPath;
  EFI_HANDLE                Child = NULL;

  if (mEspDevPath == NULL) {
    return EFI_NOT_FOUND;
  }

  /* 记录卷设备路径的节点结构，便于排查 */
  {
    EFI_DEVICE_PATH_PROTOCOL *N = mEspDevPath;
    UINTN Idx = 0;
    while (N != NULL && Idx < 6) {
      CHAR16 Lb[48];
      UINTN  Len = (N->Length[0] | (N->Length[1] << 8));
      UnicodeSPrint (Lb, sizeof (Lb), L"VN%d t=%d s=%d l=%d",
                     (UINT32)Idx, (UINT32)N->Type, (UINT32)N->SubType, (UINT32)Len);
      LogMsg (Lb);
      if (N->Type == 0x7F) break;
      if (Len < 4) break;
      N = (EFI_DEVICE_PATH_PROTOCOL *)((UINT8 *)N + Len);
      Idx++;
    }
  }

  DevPath = FileDevicePath (mEspDevPath, (CHAR16 *)Path);
  if (DevPath == NULL) {
    return EFI_OUT_OF_RESOURCES;
  }
  {
    EFI_DEVICE_PATH_PROTOCOL *N = DevPath;
    UINTN Idx = 0;
    while (N != NULL && Idx < 8) {
      CHAR16 Lb[48];
      UINTN  Len = (N->Length[0] | (N->Length[1] << 8));
      UnicodeSPrint (Lb, sizeof (Lb), L"FN%d t=%d s=%d l=%d",
                     (UINT32)Idx, (UINT32)N->Type, (UINT32)N->SubType, (UINT32)Len);
      LogMsg (Lb);
      if (N->Type == 0x7F) break;
      if (Len < 4) break;
      N = (EFI_DEVICE_PATH_PROTOCOL *)((UINT8 *)N + Len);
      Idx++;
    }
  }

  /* 方式 1：让固件自己去读文件并加载（带设备路径） */
  Status = gBS->LoadImage (FALSE, ImageHandle, DevPath, NULL, 0, &Child);
  if (!EFI_ERROR (Status)) {
    Status = gBS->StartImage (Child, NULL, NULL);
    mChainStatus = Status;
    if (!EFI_ERROR (Status)) {
      return EFI_SUCCESS;
    }
    gBS->UnloadImage (Child);
    Child = NULL;
  } else {
    mChainStatus = Status;
  }

  /* 方式 2：我们自己读进内存，再带设备路径加载 */
  {
    UINT8 *Buf = NULL;
    UINTN  Size = 0;
    if (!EFI_ERROR (ReadWholeFile (mRootForLog, Path, &Buf, &Size))) {
      Status = gBS->LoadImage (FALSE, ImageHandle, DevPath, Buf, Size, &Child);
      if (!EFI_ERROR (Status)) {
        Status = gBS->StartImage (Child, NULL, NULL);
        mChainStatus = Status;
        gBS->UnloadImage (Child);
      } else {
        mChainStatus = Status;
      }
      FreePool (Buf);
      if (!EFI_ERROR (Status)) {
        return EFI_SUCCESS;
      }
    }
  }

  /* 方式 3：纯内存加载，不带设备路径（最后兜底） */
  {
    UINT8 *Buf3 = NULL;
    UINTN  Size3 = 0;
    if (!EFI_ERROR (ReadWholeFile (mRootForLog, Path, &Buf3, &Size3))) {
      Status = gBS->LoadImage (FALSE, ImageHandle, NULL, Buf3, Size3, &Child);
      if (!EFI_ERROR (Status)) {
        LogMsg (L"MEM_LOAD_OK");
        Status = gBS->StartImage (Child, NULL, NULL);
        mChainStatus = Status;
        gBS->UnloadImage (Child);
      } else {
        mChainStatus = Status;
        LogMsg (L"MEM_LOAD_FAIL");
      }
      FreePool (Buf3);
      if (!EFI_ERROR (Status)) {
        return EFI_SUCCESS;
      }
    }
  }

  FreePool (DevPath);
  return mChainStatus;
}

/* 重命名 ESP 上的文件（纯目录操作，比复制安全得多） */
STATIC EFI_STATUS
RenameFile (EFI_FILE_PROTOCOL *Root, CONST CHAR16 *OldName, CONST CHAR16 *NewName)
{
  EFI_STATUS         Status;
  EFI_FILE_PROTOCOL *F = NULL;
  EFI_FILE_INFO     *Info = NULL;
  UINTN              InfoSize = 0;

  if (Root == NULL) {
    return EFI_NOT_FOUND;
  }
  /* 目标已存在就先删掉 */
  Status = Root->Open (Root, &F, (CHAR16 *)NewName, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE, 0);
  if (!EFI_ERROR (Status)) {
    F->Delete (F);
  }

  Status = Root->Open (Root, &F, (CHAR16 *)OldName, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE, 0);
  if (EFI_ERROR (Status)) {
    return Status;
  }

  Status = F->GetInfo (F, &gEfiFileInfoGuid, &InfoSize, NULL);
  if (Status != EFI_BUFFER_TOO_SMALL) {
    F->Close (F);
    return Status;
  }
  Info = AllocatePool (InfoSize);
  if (Info == NULL) {
    F->Close (F);
    return EFI_OUT_OF_RESOURCES;
  }
  Status = F->GetInfo (F, &gEfiFileInfoGuid, &InfoSize, Info);
  if (EFI_ERROR (Status)) {
    FreePool (Info);
    F->Close (F);
    return Status;
  }
  StrCpyS (Info->FileName, (InfoSize - SIZE_OF_EFI_FILE_INFO) / sizeof (CHAR16), NewName);
  Status = F->SetInfo (F, &gEfiFileInfoGuid, InfoSize, Info);
  FreePool (Info);
  F->Close (F);
  return Status;
}

STATIC EFI_STATUS
ChainloadWindows (EFI_HANDLE ImageHandle)
{
  STATIC CONST CHAR16 *Paths[] = {
    L"\\EFI\\Microsoft\\Boot\\bootmgfw_orig.efi",
    L"\\EFI\\BOOT\\BOOTAA64_orig.EFI",
    L"\\EFI\\BOOT\\bootaa64_orig.efi",
    L"\\EFI\\Microsoft\\Boot\\bootmgr.efi"
  };
  UINTN i;

  for (i = 0; i < ARRAY_SIZE (Paths); i++) {
    EFI_STATUS St;
    mChainPath = i + 1;
    mChainStat[i] = (EFI_STATUS)-1;
    St = ChainloadFile (ImageHandle, Paths[i]);
    mChainStat[i] = St;
    {
      CHAR16 Lb[64];
      UnicodeSPrint (Lb, sizeof (Lb), L"PATH%d=0x%lx", (UINT32)(i + 1), (UINT64)St);
      LogMsg (Lb);
    }
    LogMsg ((St == EFI_SUCCESS) ? L"CHAIN_OK" : L"CHAIN_FAIL");
    if (!EFI_ERROR (St)) {
      return EFI_SUCCESS;
    }
  }
  return EFI_NOT_FOUND;
}

/* ------------------------------------------------------------------ */
/* 真双系统：把 ESP 里的安卓镜像写进 rawdump，再由 BootLinux 加载        */
/* ------------------------------------------------------------------ */

/* 启动固件里自带的 LinuxLoader（完整平台初始化 + 自己的启动逻辑） */
STATIC EFI_STATUS
LaunchFirmwareLoader (VOID)
{
  EFI_DEVICE_PATH_FROM_TEXT_PROTOCOL *FromText = NULL;
  EFI_DEVICE_PATH_PROTOCOL           *Dp = NULL;
  EFI_HANDLE                          Child = NULL;
  EFI_STATUS                          Status;

  LogMsg (L"FW_START");
  Status = gBS->LocateProtocol (&gEfiDevicePathFromTextProtocolGuid, NULL, (VOID **)&FromText);
  if (EFI_ERROR (Status) || FromText == NULL) {
    LogMsg (L"FW_NO_PROTO");
    return EFI_NOT_FOUND;
  }
  Dp = FromText->ConvertTextToDevicePath (
         L"FvFile(f536d559-459f-48fa-8bbc-43b554ecae8d)");
  if (Dp == NULL) {
    LogMsg (L"FW_NO_DP");
    return EFI_NOT_FOUND;
  }
  LogMsg (L"FW_LOAD");
  Status = gBS->LoadImage (FALSE, gImageHandle, Dp, NULL, 0, &Child);
  {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"FW_LOAD_RET=0x%lx", (UINT64)Status);
    LogMsg (Lb);
  }
  if (EFI_ERROR (Status)) {
    return Status;
  }
  Status = gBS->StartImage (Child, NULL, NULL);
  {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"FW_START_RET=0x%lx", (UINT64)Status);
    LogMsg (Lb);
  }
  gBS->UnloadImage (Child);
  return Status;
}

STATIC EFI_STATUS
BootDirectFrom (CONST CHAR16 *PartName)
{
  EFI_BLOCK_IO_PROTOCOL *SrcBio = NULL;
  EFI_STATUS             Status;
  UINT8                 *Img = NULL;
  UINT8                 *Dtbo = NULL;
  UINTN                  ImgSize = 0, DtboSize = 0;
  EFI_BLOCK_IO_PROTOCOL *DtboBio;
  BootInfo               Info;

  LogMsg (L"AD_START");
  LogMsg (PartName != NULL ? PartName : L"AD_SRC_ESP");
  DumpPartitionNames ();
  SrcBio = (PartName != NULL) ? FindPartitionByName (PartName) : NULL;

  if (PartName != NULL) {
    /* 从分区原始读取（用于 recovery 对照测试） */
    if (SrcBio == NULL || SrcBio->Media == NULL) {
      LogMsg (L"AD_NO_PART_SRC");
      return EFI_NOT_FOUND;
    }
    ImgSize = (SrcBio->Media->LastBlock + 1) * SrcBio->Media->BlockSize;
    Img = AllocatePool (ImgSize);
    if (Img == NULL) {
      return EFI_OUT_OF_RESOURCES;
    }
    Status = SrcBio->ReadBlocks (SrcBio, SrcBio->Media->MediaId, 0, ImgSize, Img);
    if (EFI_ERROR (Status)) {
      FreePool (Img);
      LogMsg (L"AD_READ_FAIL");
      return Status;
    }
  } else {
    /* 从 ESP 的 /android/boot.img 读取 */
    if (mRootForLog == NULL) {
      LogMsg (L"AD_NO_ROOT");
      return EFI_NOT_FOUND;
    }
    Status = ReadWholeFile (mRootForLog, L"\\android\\boot.img", &Img, &ImgSize);
    if (EFI_ERROR (Status) || ImgSize == 0) {
      LogMsg (L"AD_NO_IMAGE");
      return EFI_NOT_FOUND;
    }
  }
  {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_IMG=%d", (UINT32)ImgSize);
    LogMsg (Lb);
  }

  /* 只在加载安卓时使用 ESP 里导出的设备树；TWRP 用它镜像自带的 */
  if (PartName == NULL && gForceSocDtbSize == 0 && mRootForLog != NULL) {
    UINT8 *Db = NULL;
    UINTN  DbSize = 0;
    if (!EFI_ERROR (ReadWholeFile (mRootForLog, L"\\android\\board.dtb", &Db, &DbSize)) &&
        DbSize > 1024) {
      UINT32 Total = ((UINT32)Db[4] << 24) | ((UINT32)Db[5] << 16) |
                     ((UINT32)Db[6] << 8)  |  (UINT32)Db[7];
      if (Db[0] == 0xD0 && Db[1] == 0x0D && Db[2] == 0xFE && Db[3] == 0xED &&
          Total > 1024 && Total <= DbSize) {
        gForceSocDtb = Db;
        gForceSocDtbSize = Total;
      } else {
        FreePool (Db);
      }
      if (gForceSocDtbSize != 0) {
        CHAR16 Lb[64];
        UnicodeSPrint (Lb, sizeof (Lb), L"AD_BOARD_DTB SZ=%08x", (UINT32)gForceSocDtbSize);
        LogMsg (Lb);
      } else {
        LogMsg (L"AD_BOARD_DTB_BAD");
      }
    } else {
      LogMsg (L"AD_NO_BOARD_DTB");
    }
  }

  /* 扫描原始镜像里的 FDT 魔数，确认设备树位置 */
  {
    UINTN k, Cnt = 0, First = 0;
    for (k = 0; k + 4 <= ImgSize; k++) {
      if (Img[k] == 0xD0 && Img[k+1] == 0x0D && Img[k+2] == 0xFE && Img[k+3] == 0xED) {
        if (Cnt == 0) { First = k; }
        Cnt++;
        if (Cnt >= 200) break;
      }
    }
    {
      CHAR16 Lb[80];
      UnicodeSPrint (Lb, sizeof (Lb), L"AD_RAW_FDT=%08x N=%d", (UINT32)First, (UINT32)Cnt);
      LogMsg (Lb);
    }

    /* 校验 FDT 头部并把设备树单独复制出来，交给 BootLinux */
    {
      UINTN k;
      for (k = 0; k + 8 <= ImgSize; k += 4) {
        if (Img[k] == 0xD0 && Img[k+1] == 0x0D && Img[k+2] == 0xFE && Img[k+3] == 0xED) {
          UINT32 Total = ((UINT32)Img[k+4] << 24) | ((UINT32)Img[k+5] << 16) |
                         ((UINT32)Img[k+6] << 8)  |  (UINT32)Img[k+7];
          if (Total >= 1024 && Total <= 4 * 1024 * 1024 && k + Total <= ImgSize) {
            VOID *Copy = AllocatePool (Total);
            if (Copy != NULL) {
              CopyMem (Copy, Img + k, Total);
              gForceSocDtb = Copy;
              gForceSocDtbSize = Total;
              {
                CHAR16 Lb[80];
                UnicodeSPrint (Lb, sizeof (Lb), L"AD_SOC_DTB=%08x SZ=%08x",
                               (UINT32)k, (UINT32)Total);
                LogMsg (Lb);
              }
              break;
            }
          }
        }
      }
      if (gForceSocDtbSize == 0) {
        LogMsg (L"AD_SOC_DTB_BAD");
      }
    }
  }

  /* 按 boot 头部裁掉尾部空白，避免申请 128MB 连续内存失败 */
  if (ImgSize >= 4096) {
    UINT32 *H = (UINT32 *)Img;
    UINT32 Hv = H[10];
    UINT32 Ksz = H[2];
    UINT32 Rsz = (Hv >= 3) ? H[3] : H[4];
    UINT32 Ssz = (Hv >= 3) ? 0 : H[6];
    UINT32 Psz = (Hv >= 3) ? 4096 : H[9];
    UINTN  Need;
    if (Psz < 512 || Psz > 65536) {
      Psz = 4096;
    }
    Need = Psz;
    Need += ((Ksz + Psz - 1) / Psz) * Psz;
    Need += ((Rsz + Psz - 1) / Psz) * Psz;
    Need += ((Ssz + Psz - 1) / Psz) * Psz;
    {
      CHAR16 Lb[80];
      UnicodeSPrint (Lb, sizeof (Lb), L"AD_TRIM hv=%d k=%d r=%d p=%d need=%d",
                     (UINT32)Hv, (UINT32)Ksz, (UINT32)Rsz, (UINT32)Psz, (UINT32)Need);
      LogMsg (Lb);
    }
    if (Need > 4096 && Need <= ImgSize) {
      UINT8 *Tiny = AllocatePool (Need);
      if (Tiny != NULL) {
        CopyMem (Tiny, Img, Need);
        FreePool (Img);
        Img = Tiny;
        ImgSize = Need;
        LogMsg (L"AD_FREED_BIG");
      } else {
        ImgSize = Need;
      }
    }
  }

  /* 1) 平台初始化（BootLinux 依赖分区表与板级信息） */
  Status = EnumeratePartitions ();
  LogMsg (EFI_ERROR (Status) ? L"AD_ENUM_FAIL" : L"AD_ENUM_OK");
  UpdatePartitionEntries ();
  Status = BoardInit ();
  LogMsg (EFI_ERROR (Status) ? L"AD_BOARD_FAIL" : L"AD_BOARD_OK");

  /* 3) 把内存中的 boot.img 直接交给 BootLinux */
  gDualBootPartOverride = NULL;
  ZeroMem (&Info, sizeof (Info));
  Info.MultiSlotBoot    = FALSE;
  Info.BootIntoRecovery = FALSE;
  Info.BootReasonAlarm  = FALSE;
  StrCpyS (Info.Pname, MAX_GPT_NAME_SIZE, L"boot");

  Info.Images[0].Name        = "boot";
  Info.Images[0].ImageBuffer = Img;
  Info.Images[0].ImageSize   = ImgSize;
  Info.NumLoadedImages       = 1;

  /* dtbo 分区整块读进来，交给 BootLinux 选设备树 */
  DtboBio = FindPartitionByName (L"dtbo");
  if (DtboBio != NULL && DtboBio->Media != NULL) {
    DtboSize = (DtboBio->Media->LastBlock + 1) * DtboBio->Media->BlockSize;
    Dtbo = AllocatePool (DtboSize);
    if (Dtbo != NULL) {
      if (EFI_ERROR (DtboBio->ReadBlocks (DtboBio, DtboBio->Media->MediaId, 0,
                                          DtboSize, Dtbo))) {
        FreePool (Dtbo);
        Dtbo = NULL;
        LogMsg (L"AD_DTBO_READ_FAIL");
      } else {
        Info.Images[1].Name        = "dtbo";
        Info.Images[1].ImageBuffer = Dtbo;
        Info.Images[1].ImageSize   = DtboSize;
        Info.NumLoadedImages       = 2;
        LogMsg (L"AD_DTBO_OK");
        {
          UINTN k, Cnt = 0, First = 0;
          for (k = 0; k + 4 <= DtboSize; k++) {
            if (Dtbo[k] == 0xD0 && Dtbo[k+1] == 0x0D && Dtbo[k+2] == 0xFE && Dtbo[k+3] == 0xED) {
              if (Cnt == 0) { First = k; }
              Cnt++;
              if (Cnt >= 200) break;
            }
          }
          {
            CHAR16 Lb[80];
            UnicodeSPrint (Lb, sizeof (Lb), L"AD_DTBO_FDT=%08x N=%d", (UINT32)First, (UINT32)Cnt);
            LogMsg (Lb);
          }
        }
      }
    }
  } else {
    LogMsg (L"AD_NO_DTBO_PART");
  }
  LogMsg (L"AD_IMAGES_READY");

  {
    CHAR16 Lb[96];
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_ADDR K=%08x R=%08x D=%08x",
                   (UINT32)gForceKernelAddr, (UINT32)gForceRamdiskAddr,
                   (UINT32)gForceDtAddr);
    LogMsg (Lb);
  }
  LogMsg (L"AD_CALL_BOOTLINUX");
  gBootTraceIdx = 0;
  gForceKernelAddr  = 0x0000000090000000ULL;  /* 避开 UEFI 占用的低地址 */
  gForceRamdiskAddr = 0x0000000094000000ULL;
  gForceDtAddr      = 0x0000000098000000ULL;
  Status = BootLinux (&Info);
  {
    CHAR16 Lb[96];
    UINT32 k, Last = 0;
    for (k = 0; k < gBootTraceIdx && k < 32; k++) {
      Last = gBootTrace[k];
    }
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_TRACE_N=%d LAST=%d", (UINT32)gBootTraceIdx, Last);
    LogMsg (Lb);
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_K=%08x DT=%08x SZ=%08x GZ=%d PG=%d AV=%08x",
                   (UINT32)gBootDbg[0], (UINT32)gBootDbg[1], (UINT32)gBootDbg[2],
                   (UINT32)gBootDbg[3], (UINT32)gBootDbg[4], (UINT32)gBootDbg[5]);
    LogMsg (Lb);
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_DTB=%08x OUT=%08x",
                   (UINT32)gBootDbg[6], (UINT32)gBootDbg[7]);
    LogMsg (Lb);
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_FDT=%08x", (UINT32)gBootDbg[14]);
    LogMsg (Lb);
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_SUB=%d,%d,%d,%d,%d,%d,%d",
                   (UINT32)gBootDbg[8], (UINT32)gBootDbg[9], (UINT32)gBootDbg[10],
                   (UINT32)gBootDbg[11], (UINT32)gBootDbg[12], (UINT32)gBootDbg[13],
                   (UINT32)gBootDbg[15]);
    LogMsg (Lb);
  }
  {
    CHAR16 Lb[48];
    UnicodeSPrint (Lb, sizeof (Lb), L"AD_RET=0x%lx", (UINT64)Status);
    LogMsg (Lb);
  }
  if (Dtbo != NULL) {
    FreePool (Dtbo);
  }
  FreePool (Img);
  return Status;
}

/* ------------------------------------------------------------------ */
/* 界面                                                                */
/* ------------------------------------------------------------------ */

STATIC VOID
DrawCard (UINTN X, UINTN Y, UINTN W, UINTN H, BOOLEAN Selected,
          CONST UINT8 *Icon, UINTN IconSize, CONST CHAR16 *Name, CONST CHAR16 *Desc)
{
  UINT32 Bg = Selected ? UI_CARD_SEL : UI_CARD;

  FillRect (X, Y, W, H, Bg);
  StrokeRect (X, Y, W, H, Selected ? 4 : 2, Selected ? UI_ACCENT : UI_LINE);

  if (Icon != NULL) {
    BlitBmp (Icon, IconSize, X + 24, Y + (H - 128) / 2, 128, 128, Bg);
  }

  DrawText (X + 176, Y + H / 2 - 34, Name, UI_TEXT, Bg, 3);
  DrawText (X + 176, Y + H / 2 + 4,  Desc, UI_DIM, Bg, 2);
}

STATIC VOID
DrawDiag (VOID)
{
  CHAR16 Buf[64];
  UINTN  Y = 60;

  UnicodeSPrint (Buf, sizeof (Buf), L"SFS=%d ESP=%d DP=%d TP=%d CH=%lx P=%d",
                 (UINT32)mSfsCount, (UINT32)(mEspOk ? 1 : 0),
                 (UINT32)(mEspDevPath != NULL ? 1 : 0),
                 (UINT32)(mAbsPtr != NULL ? 1 : 0),
                 (UINT64)mChainStatus, (UINT32)mChainPath);
  DrawText (48, Y, Buf, UI_WARN, UI_BG, 2);
}

STATIC UINTN mLayLeft, mLayCardW, mLayCardH, mLayTop, mLayPillX, mLayPillY, mLayPillW, mLayPillH;

STATIC VOID
ComputeLayout (VOID)
{
  mLayLeft  = 48;
  mLayCardW = mWidth - 96;
  mLayCardH = 190;
  mLayTop   = 260;
  mLayPillW = mLayCardW / 2;
  mLayPillH = 76;
  mLayPillX = mLayLeft + (mLayCardW - mLayPillW) / 2;
  mLayPillY = mLayTop + mLayCardH * 2 + 48;
}

STATIC CONST CHAR16 *mAdvName = L"ADVANCED OPTIONS";
STATIC CONST CHAR16 *mAdvTitle = L"ADVANCED OPTIONS";
STATIC CONST CHAR16 *mAdvItems[] = { L"RECOVERY", L"FASTBOOT", L"REBOOT SYSTEM", L"ANDROID DIRECT", L"TWRP DIRECT", L"FIRMWARE BOOT", L"BACK" };
STATIC CONST CHAR16 *mAdvDesc[]  = { L"BOOT TWRP", L"BOOT BOOTLOADER", L"RESTART NOW", L"UEFI LOADS KERNEL", L"LOAD RECOVERY IMG", L"USE FW LOADER", L"RETURN" };

STATIC VOID
DrawPill (UINTN X, UINTN Y, UINTN W, UINTN H, BOOLEAN Selected, CONST CHAR16 *Text)
{
  UINT32 Bg = Selected ? UI_CARD_SEL : UI_CARD;
  FillRect (X, Y, W, H, Bg);
  StrokeRect (X, Y, W, H, Selected ? 3 : 2, Selected ? UI_ACCENT : UI_LINE);
  DrawText (X + (W - DbStrLen (Text) * 6 * 2) / 2, Y + (H - 14) / 2,
            Text, Selected ? UI_ACCENT : UI_DIM, Bg, 2);
}

STATIC BOOLEAN
HitTest (UINTN X, UINTN Y, UINTN *Item)
{
  if (Y >= mLayPillY && Y < mLayPillY + mLayPillH &&
      X >= mLayPillX && X < mLayPillX + mLayPillW) {
    *Item = 2;
    return TRUE;
  }
  if (X >= mLayLeft && X < mLayLeft + mLayCardW) {
    if (Y >= mLayTop && Y < mLayTop + mLayCardH) {
      *Item = 0;
      return TRUE;
    }
    if (Y >= mLayTop + mLayCardH + 24 && Y < mLayTop + mLayCardH * 2 + 24) {
      *Item = 1;
      return TRUE;
    }
  }
  return FALSE;
}

STATIC VOID
DrawAdvanced (UINTN Sel)
{
  UINTN CardW = mWidth - 96;
  UINTN CardH = 110;
  UINTN Left  = 48;
  UINTN Top   = 240;
  UINTN i;

  FillRect (0, 0, mWidth, mHeight, UI_BG);
  DrawDiag ();
  DrawText (Left, 120, mAdvTitle, UI_TEXT, UI_BG, 4);
  DrawText (Left, 180, L"VOL+/- SELECT   POWER = OK", UI_DIM, UI_BG, 2);

  for (i = 0; i < 7; i++) {
    UINTN Y = Top + i * (CardH + 24);
    UINT32 Bg = (Sel == i) ? UI_CARD_SEL : UI_CARD;
    FillRect (Left, Y, CardW, CardH, Bg);
    StrokeRect (Left, Y, CardW, CardH, (Sel == i) ? 3 : 2, (Sel == i) ? UI_ACCENT : UI_LINE);
    DrawText (Left + 40, Y + 30, mAdvItems[i], (Sel == i) ? UI_ACCENT : UI_TEXT, Bg, 3);
    DrawText (Left + 40, Y + 80, mAdvDesc[i], UI_DIM, Bg, 2);
  }
}

STATIC VOID
DrawUi (SELECTION Sel, UINTN RemainSec, CONST UINT8 *WinIcon, UINTN WinIconSize,
        CONST UINT8 *AndIcon, UINTN AndIconSize)
{
  UINTN CardW = mLayCardW, CardH = mLayCardH, Left = mLayLeft, Top = mLayTop;
  UINTN PillW = mLayPillW, PillH = mLayPillH, PillX = mLayPillX, PillY = mLayPillY;
  CHAR16 Buf[96];

  FillRect (0, 0, mWidth, mHeight, UI_BG);

  DrawDiag ();
  DrawText (Left, 120, mTitle, UI_TEXT, UI_BG, 4);
  DrawText (Left, 180, mSub, UI_DIM, UI_BG, 2);

  DrawCard (Left, Top,                    CardW, CardH, Sel == SEL_WINDOWS,
            WinIcon, WinIconSize, mWinName, mWinDesc);
  DrawCard (Left, Top + CardH + 24,       CardW, CardH, Sel == SEL_ANDROID,
            AndIcon, AndIconSize, mAndName, mAndDesc);
  DrawPill (PillX, PillY, PillW, PillH, Sel == SEL_ADVANCED, mAdvName);

  DrawText (Left, mHeight - 190, mHint, UI_DIM, UI_BG, 2);
  UnicodeSPrint (Buf, sizeof (Buf), L"%d SEC -> ANDROID", (UINT32)RemainSec);
  DrawText (Left, mHeight - 150, Buf, UI_WARN, UI_BG, 2);
}

STATIC BOOLEAN
ConfirmSwitch (VOID)
{
  UINTN  Left = mWidth / 2 - 300;
  UINTN  Top  = mHeight / 2 - 140;

  FillRect (Left, Top, 600, 280, UI_CARD);
  StrokeRect (Left, Top, 600, 280, 4, UI_ACCENT);
  DrawText (Left + 40, Top + 60,  mConfirm, UI_TEXT, UI_CARD, 3);
  DrawText (Left + 40, Top + 110, mConfirm2, UI_DIM, UI_CARD, 2);
  DrawText (Left + 40, Top + 190, mYesNo, UI_ACCENT, UI_CARD, 2);

  for (;;) {
    EFI_INPUT_KEY Key;
    if (!EFI_ERROR (gST->ConIn->ReadKeyStroke (gST->ConIn, &Key))) {
      if (Key.ScanCode == 0x01) return TRUE;    /* SCAN_UP   -> 确认 */
      if (Key.ScanCode == 0x02) return FALSE;   /* SCAN_DOWN -> 取消 */
      if (Key.UnicodeChar == L'y' || Key.UnicodeChar == L'Y') return TRUE;
      if (Key.UnicodeChar == 0x1B) return FALSE;
      if (Key.UnicodeChar == 0x0D) return TRUE;
    }
    gBS->Stall (20000);
  }
  return FALSE;
}

/* ------------------------------------------------------------------ */
/* 入口                                                                */
/* ------------------------------------------------------------------ */

EFI_STATUS
EFIAPI
UefiMain (IN EFI_HANDLE ImageHandle, IN EFI_SYSTEM_TABLE *SystemTable)
{
  EFI_STATUS               Status;
  EFI_FILE_PROTOCOL       *Root = NULL;
  UINT8                   *WinIcon = NULL, *AndIcon = NULL, *BootImg = NULL;
  UINTN                    WinIconSize = 0, AndIconSize = 0, BootImgSize = 0;
  EFI_EVENT                TimerEvent = NULL, WaitList[3];
  SELECTION                Sel = SEL_ANDROID;
  UINTN                    Remain = TIMEOUT_SEC;
  BOOLEAN                  Timeout = FALSE;

  ConnectAll ();
  mEspDevPath = GetOwnDevicePath (ImageHandle);
  Root = OpenEspRoot ();
  mRootForLog = Root;
  mEspOk = (Root != NULL);
  LogMsg (L"START");
  WriteMiscCommand ("");
  LogMsg (L"MISC_CLEARED");

  Status = gBS->LocateProtocol (&gEfiGraphicsOutputProtocolGuid, NULL, (VOID **)&mGop);
  if (EFI_ERROR (Status)) {
    LogMsg (L"NO_GOP");
    return Status;
  }
  mWidth  = mGop->Mode->Info->HorizontalResolution;
  mHeight = mGop->Mode->Info->VerticalResolution;
  LogMsg (L"GOP_OK");
  StageColor (0x00CC0000);        /* 1 红：程序跑起来 + 拿到 GOP */

  (VOID)gBS->LocateProtocol (&gEfiHiiFontProtocolGuid, NULL, (VOID **)&mFont);
  mBlt = AllocateZeroPool (sizeof (EFI_IMAGE_OUTPUT));
  (VOID)gBS->LocateProtocol (&gEfiAbsolutePointerProtocolGuid, NULL, (VOID **)&mAbsPtr);
  ComputeLayout ();

  if (Root != NULL) {
    StageColor (0x00FF8000);      /* 2 橙：找到 ESP 文件系统 */
  }
  mRootForLog = Root;
  if (Root != NULL) {
    ReadWholeFile (Root, IMG_WIN, &WinIcon, &WinIconSize);
    ReadWholeFile (Root, IMG_AND, &AndIcon, &AndIconSize);
  }

  LogMsg (L"ICONS_LOADED");
  StageColor (0x00FFD700);        /* 3 黄：图标读完 */
  Status = gBS->CreateEvent (EVT_TIMER, TPL_APPLICATION, NULL, NULL, &TimerEvent);
  if (EFI_ERROR (Status)) {
    return Status;
  }
  gBS->SetTimer (TimerEvent, TimerPeriodic, 10000000ULL);  /* 1s */

  WaitList[0] = gST->ConIn->WaitForKey;
  WaitList[1] = TimerEvent;
  {
    UINTN WCount = 2;
    if (mAbsPtr != NULL && mAbsPtr->WaitForInput != NULL) {
      WaitList[2] = mAbsPtr->WaitForInput;
      WCount = 3;
    }
    /* 存到静态，供循环使用 */
    mWaitCount = WCount;
  }

  /* ---- 主菜单（BACK 会回到这里）---- */
  BOOLEAN ShowMenu = TRUE;
  while (ShowMenu) {
  ShowMenu = FALSE;
  for (;;) {
    UINTN Index = 0;

    DrawUi (Sel, Remain, WinIcon, WinIconSize, AndIcon, AndIconSize);

    {
      Status = gBS->WaitForEvent (mWaitCount, WaitList, &Index);
      if (Index == 1) {
        if (Remain > 0) {
          Remain--;
          continue;
        }
        Timeout = TRUE;
        break;
      }
    }

    if (Index == 2 && mAbsPtr != NULL) {
      EFI_ABSOLUTE_POINTER_STATE St;
      UINTN                     Item = 0;
      if (!EFI_ERROR (mAbsPtr->GetState (mAbsPtr, &St)) && (St.ActiveButtons & 1) != 0) {
        UINTN Tx = St.CurrentX;
        UINTN Ty = St.CurrentY;
        /* 触摸屏坐标范围可能不是屏幕分辨率，按比例映射 */
        if (mAbsPtr->Mode != NULL && mAbsPtr->Mode->AbsoluteMaxX > 0 && mAbsPtr->Mode->AbsoluteMaxY > 0) {
          Tx = Tx * mWidth  / (mAbsPtr->Mode->AbsoluteMaxX + 1);
          Ty = Ty * mHeight / (mAbsPtr->Mode->AbsoluteMaxY + 1);
        }
        if (HitTest (Tx, Ty, &Item)) {
          if ((SELECTION)Item == Sel) {
            break;                      /* 再点一次 = 确认 */
          }
          Sel = (SELECTION)Item;
          Remain = TIMEOUT_SEC;
        }
        gBS->Stall (250000);
        while (mAbsPtr->GetState (mAbsPtr, &St) == EFI_SUCCESS && (St.ActiveButtons & 1) != 0) {
          gBS->Stall (20000);
        }
      }
      continue;
    }

    {
      EFI_INPUT_KEY Key;
      if (EFI_ERROR (gST->ConIn->ReadKeyStroke (gST->ConIn, &Key))) {
        continue;
      }
      if (Key.ScanCode == 0x01 || Key.UnicodeChar == L'1') {
        Sel = (Sel == SEL_WINDOWS) ? SEL_ADVANCED : (SELECTION)(Sel - 1);
        Remain = TIMEOUT_SEC;
      } else if (Key.ScanCode == 0x02 || Key.UnicodeChar == L'2') {
        Sel = (Sel == SEL_ADVANCED) ? SEL_WINDOWS : (SELECTION)(Sel + 1);
        Remain = TIMEOUT_SEC;
      } else if (Key.UnicodeChar == 0x0D) {
        break;
      } else if (Key.UnicodeChar == 0x1B) {
        Sel = SEL_WINDOWS;
        break;
      }
    }
  }

  /* ---- 高级选项子菜单（进入即停止倒计时）---- */
  if (Sel == SEL_ADVANCED) {
    UINTN   ASel = 0;
    UINTN   AIdx = 0;
    BOOLEAN Done = FALSE;
    gBS->SetTimer (TimerEvent, TimerCancel, 0);

    while (!Done) {
      EFI_INPUT_KEY Key;
      DrawAdvanced (ASel);
      gBS->WaitForEvent (1, &gST->ConIn->WaitForKey, &AIdx);
      if (EFI_ERROR (gST->ConIn->ReadKeyStroke (gST->ConIn, &Key))) {
        continue;
      }
      if (Key.ScanCode == 0x01 || Key.UnicodeChar == L'1') {
        ASel = (ASel == 0) ? 6 : ASel - 1;
      } else if (Key.ScanCode == 0x02 || Key.UnicodeChar == L'2') {
        ASel = (ASel + 1) % 7;
      } else if (Key.UnicodeChar == 0x1B) {
        Done = TRUE;
        ShowMenu = TRUE;
        Remain = TIMEOUT_SEC;
      } else if (Key.UnicodeChar == 0x0D) {
        { CHAR16 Lb[48]; UnicodeSPrint (Lb, sizeof (Lb), L"ADV_CLICK=%d", (UINT32)ASel); LogMsg (Lb); }
        switch (ASel) {
          case ADV_RECOVERY:
          {
            UINT8 *TImg = NULL;
            UINTN  TSize = 0;
            EFI_BLOCK_IO_PROTOCOL *TBio;
            /* 把 ESP 里的 twrp.img 写回 recovery 槽位 */
            if (mRootForLog != NULL &&
                !EFI_ERROR (ReadWholeFile (mRootForLog, L"\\android\\twrp.img", &TImg, &TSize)) &&
                TSize > 0) {
              TBio = FindPartitionByName (L"recovery");
              if (TBio != NULL) {
                EFI_STATUS WSt;
                TSize = TrimBootImageSize (TImg, TSize);
                WSt = WriteImageToBoot (TBio, TImg, TSize);
                {
                  CHAR16 Lb[80];
                  UnicodeSPrint (Lb, sizeof (Lb), L"TWRP_SLOT=%d rc=0x%lx vfy=%d",
                                 (UINT32)TSize, (UINT64)WSt,
                                 (UINT32)(VerifyPartitionWrite (TBio, TImg, TSize) ? 1 : 0));
                  LogMsg (Lb);
                }
              }
              FreePool (TImg);
            }
            if (EFI_ERROR (WriteMiscCommand ("boot-recovery"))) {
              DrawText (mLayLeft, mHeight - 120, L"MISC WRITE FAILED", UI_WARN, UI_BG, 3);
              gBS->Stall (4000000);
            } else {
              gRT->ResetSystem (EfiResetCold, EFI_SUCCESS, 0, NULL);
            }
          }
            break;
          case ADV_FASTBOOT:
            if (EFI_ERROR (WriteMiscCommand ("boot-fastboot"))) {
              DrawText (mLayLeft, mHeight - 120, L"MISC WRITE FAILED", UI_WARN, UI_BG, 3);
              gBS->Stall (4000000);
            } else {
              gRT->ResetSystem (EfiResetCold, EFI_SUCCESS, 0, NULL);
            }
            break;
          case ADV_FWLOAD:
            LaunchFirmwareLoader ();
            DrawText (mLayLeft, mHeight - 120, L"FIRMWARE LOADER RETURNED", UI_WARN, UI_BG, 3);
            gBS->Stall (6000000);
            break;
          case ADV_TWRP:
            BootDirectFrom (L"recovery");
            DrawText (mLayLeft, mHeight - 120, L"TWRP DIRECT RETURNED", UI_WARN, UI_BG, 3);
            gBS->Stall (6000000);
            break;
          case ADV_ANDROID:
            /* 真双系统：UEFI 自己加载安卓内核，不写 boot 分区 */
            BootDirectFrom (NULL);
            DrawText (mLayLeft, mHeight - 120, L"ANDROID DIRECT RETURNED", UI_WARN, UI_BG, 3);
            gBS->Stall (6000000);
            break;
          case ADV_REBOOT:
            /* 纯重启：绝不碰引导，也不 chainload */
            gRT->ResetSystem (EfiResetCold, EFI_SUCCESS, 0, NULL);
            DrawText (mLayLeft, mHeight - 120, L"RESET FAILED", UI_WARN, UI_BG, 3);
            gBS->Stall (4000000);
            break;
          default:
            Done = TRUE;
            ShowMenu = TRUE;
            Remain = TIMEOUT_SEC;
            break;
        }
      }
    }
    gBS->SetTimer (TimerEvent, TimerPeriodic, 10000000ULL);
    if (ShowMenu) {
      Sel = SEL_WINDOWS;
      continue;
    }
  }
  }  /* while (ShowMenu) */

  gBS->SetTimer (TimerEvent, TimerCancel, 0);
  gBS->CloseEvent (TimerEvent);

  {
    CHAR16 Lb[80];
    UnicodeSPrint (Lb, sizeof (Lb), L"SEL=%d SFS=%d ESP=%d DP=%d TP=%d",
                   (UINT32)Sel, (UINT32)mSfsCount, (UINT32)(mEspOk?1:0),
                   (UINT32)(mEspDevPath!=NULL?1:0), (UINT32)(mAbsPtr!=NULL?1:0));
    LogMsg (Lb);
  }
  LogMsg (L"SELECTED");
  StageColor (0x0000CC00);        /* 4 绿：进入选择结果 */
  if (Sel == SEL_ADVANCED) {
    return EFI_SUCCESS;   /* 子菜单已处理（BACK） */
  }

  if (Sel == SEL_WINDOWS) {
    LogMsg (L"CHAINLOAD");
    StageColor (0x000000CC);      /* 5 蓝：开始转发 Windows */
    /* 若本程序被放在 Windows 引导位上（bootmgfw.efi），需要主动转发 */
    Status = ChainloadWindows (ImageHandle);
    if (EFI_ERROR (Status)) {
      CHAR16 Msg[64];
      /* 兜底：把原版引导复制回去，重启由固件自己加载 Windows */
      LogMsg (L"SWAP_FALLBACK");
      DrawText (48, mHeight - 380, L"CHAINLOAD FAILED - SWAPPING BOOT FILES", UI_WARN, UI_BG, 3);
      {
        EFI_STATUS R1, R2;
        /* 把自己挪开，把原版挪到引导位（纯改名，不写数据） */
        R1 = RenameFile (mRootForLog, L"\\EFI\\Microsoft\\Boot\\bootmgfw.efi",
                                       L"\\EFI\\Microsoft\\Boot\\bootmgfw_app.efi");
        if (!EFI_ERROR (R1)) {
          R1 = RenameFile (mRootForLog, L"\\EFI\\Microsoft\\Boot\\bootmgfw_orig.efi",
                                         L"\\EFI\\Microsoft\\Boot\\bootmgfw.efi");
        }
        R2 = RenameFile (mRootForLog, L"\\EFI\\BOOT\\BOOTAA64.EFI",
                                       L"\\EFI\\BOOT\\BOOTAA64_APP.EFI");
        if (!EFI_ERROR (R2)) {
          R2 = RenameFile (mRootForLog, L"\\EFI\\BOOT\\BOOTAA64_orig.EFI",
                                         L"\\EFI\\BOOT\\BOOTAA64.EFI");
        }
        if (!EFI_ERROR (R1) && !EFI_ERROR (R2)) {
          LogMsg (L"SWAP_OK");
          DrawText (48, mHeight - 320, L"BOOT FILES RESTORED - REBOOTING", UI_ACCENT, UI_BG, 3);
          gBS->Stall (2000000);
          gRT->ResetSystem (EfiResetCold, EFI_SUCCESS, 0, NULL);
        }
      }
      LogMsg (L"SWAP_FAIL");
      FillRect (0, mHeight - 320, mWidth, 200, UI_BG);
      DrawText (48, mHeight - 300, L"WINDOWS CHAINLOAD FAILED", UI_WARN, UI_BG, 3);
      UnicodeSPrint (Msg, sizeof (Msg),
                     L"1=%012lx 2=%012lx 3=%012lx 4=%012lx",
                     (UINT64)mChainStat[0], (UINT64)mChainStat[1],
                     (UINT64)mChainStat[2], (UINT64)mChainStat[3]);
      DrawText (48, mHeight - 240, Msg, UI_TEXT, UI_BG, 2);
      UnicodeSPrint (Msg, sizeof (Msg), L"LAST PATH = %d", (UINT32)mChainPath);
      DrawText (48, mHeight - 190, Msg, UI_DIM, UI_BG, 2);
      gBS->Stall (8000000);
    }
    return EFI_SUCCESS;
  }

  /* ---- 切 Android ---- */
  /* 超时自动选择时不再弹确认框：主人要求 10 秒无操作直接进 Android */
  if (!Timeout && !ConfirmSwitch ()) {
    return EFI_SUCCESS;
  }

  if (Root == NULL || EFI_ERROR (ReadWholeFile (Root, IMG_BOOT, &BootImg, &BootImgSize))) {
    FillRect (0, mHeight - 240, mWidth, 80, UI_BG);
    DrawText (48, mHeight - 210, L"NO /ANDROID/BOOT.IMG", UI_WARN, UI_BG, 3);
    gBS->Stall (3000000);
    return EFI_NOT_FOUND;
  }

  {
    EFI_BLOCK_IO_PROTOCOL *Bio = FindPartitionByName (L"recovery");
    if (Bio == NULL) {
      DrawText (48, mHeight - 210, L"NO RECOVERY SLOT", UI_WARN, UI_BG, 3);
      gBS->Stall (3000000);
      return EFI_NOT_FOUND;
    }

    BootImgSize = TrimBootImageSize (BootImg, BootImgSize);
    PatchBootCmdline (BootImg, "androidboot.force_normal_boot=1");
    LogMsg (StripAvbFooter (BootImg, BootImgSize) ? L"AVB_STRIPPED" : L"AVB_NONE");
    {
      CHAR16 Lb[64];
      UnicodeSPrint (Lb, sizeof (Lb), L"SLOT_IMG=%d", (UINT32)BootImgSize);
      LogMsg (Lb);
    }
    Status = WriteImageToBoot (Bio, BootImg, BootImgSize);
    if (EFI_ERROR (Status)) {
      {
        CHAR16 Lb[64];
        UnicodeSPrint (Lb, sizeof (Lb), L"SLOT_WRITE_ERR=0x%lx", (UINT64)Status);
        LogMsg (Lb);
      }
      DrawText (48, mHeight - 210, L"WRITE SLOT FAILED", UI_WARN, UI_BG, 3);
      gBS->Stall (5000000);
      return Status;
    }
    {
      CHAR16 Lb[64];
      UnicodeSPrint (Lb, sizeof (Lb), L"SLOT_VFY=%d",
                     (UINT32)(VerifyPartitionWrite (Bio, BootImg, BootImgSize) ? 1 : 0));
      LogMsg (Lb);
    }
    /* 让 ABL 去启动 recovery 槽位（里面现在是安卓引导） */
    Status = WriteMiscCommand ("boot-recovery");
    if (EFI_ERROR (Status)) {
      DrawText (48, mHeight - 210, L"MISC WRITE FAILED", UI_WARN, UI_BG, 3);
      gBS->Stall (5000000);
      return Status;
    }
  }

  FreePool (BootImg);
  if (WinIcon != NULL) FreePool (WinIcon);
  if (AndIcon != NULL) FreePool (AndIcon);

  gRT->ResetSystem (EfiResetCold, EFI_SUCCESS, 0, NULL);
  return EFI_SUCCESS;
}
