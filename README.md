# Latebra Prototype

## Disclaimer

Nobody should actually use this for real data, real secrecy, or anything important. Latebra is an experimental prototype for exploring concealed virtual disk storage inside media containers. It can corrupt data, destroy source media when destructive options are selected, produce suspicious files, and has not had the kind of cryptographic, filesystem, or steganographic review needed for real use.

## What It Is

Latebra tries to expose a Windows virtual disk backed by writable byte ranges inside media container files. The current direction is video-container based:

- MKV `Void` regions for conservative remux carriers.
- MP4 `free` boxes where explicitly included.
- Fake PCM tracks inside MKV files for aggressive storage capacity.
- Encrypted and authenticated logical blocks over those spans.

Standalone audio carriers and manifest files are intentionally not part of the final workflow.

## Requirements

- Windows.
- Python with the project dependencies installed.
- WinFsp and `winfspy` for mounting.
- `ffmpeg` for carrier preparation.
- `cryptography` for encryption.
- `rich` for the interactive wizard.

## Basic Commands

Scan a folder without changing files:

```powershell
python .\latebra.py prepare <media-folder> --recursive
```

Plan an aggressive prepared disk with fake PCM storage tracks:

```powershell
python .\latebra.py prepare-plan <media-folder> --size 4GB --mode aggressive --capacity-basis recommended --pcm-tracks-per-video 1 --recursive
```

Create planned carriers only after reviewing the plan:

```powershell
python .\latebra.py prepare-carriers <media-folder> --size 4GB --mode aggressive --capacity-basis recommended --pcm-tracks-per-video 1 --recursive --yes
```

Format encrypted metadata into discovered spans:

```powershell
python .\latebra.py crypto-format <media-folder> --recursive --include-mkv-void --include-mkv-pcm --include-mp4-free --yes
```

Mount an already prepared and formatted folder:

```powershell
python .\latebra.py mount <media-folder> X: --recursive --include-mkv-void --include-mkv-pcm --include-mp4-free
```

Interactive wizard:

```powershell
python .\latebra.py tui
```

## Safety Notes

The default carrier creation policy creates copies beside the source videos. The `replace-originals` policy is destructive and removes original video files after replacement carriers are created.

Use clean test folders. Repeated runs can leave generated carrier files in the folder, and those should usually be removed before testing again.
