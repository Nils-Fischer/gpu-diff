#!/usr/bin/env bash
# shot.sh FRAME.html: screenshot one GIF frame (1664 x 680) next to it as .png
f=$1; png=${f%.html}.png; ud=$(mktemp -d /tmp/claude-1000/chr.XXXX)
"/mnt/c/Program Files/Google/Chrome/Application/chrome.exe" --headless --disable-gpu --hide-scrollbars --user-data-dir="$(wslpath -w $ud)" --window-size=1664,680 --virtual-time-budget=2500 --screenshot="$(wslpath -w $png)" "$(wslpath -w $f)" >/dev/null 2>&1
rm -rf $ud
