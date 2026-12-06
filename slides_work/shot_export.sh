#!/usr/bin/env bash
# shot_export.sh HASH NAME: screenshot export/GPU_Diff_slides.html at #HASH into render/x-NAME.png
cd "$(dirname "$0")"; mkdir -p render
u="file:///$(wslpath -w $PWD/export/GPU_Diff_slides.html | tr '\\' '/')#$1"
"/mnt/c/Program Files/Google/Chrome/Application/chrome.exe" --headless --disable-gpu --hide-scrollbars --window-size=1920,1080 --virtual-time-budget=4000 --screenshot="$(wslpath -w $PWD)\\render\\x-$2.png" "$u" 2>/dev/null
echo render/x-$2.png
