#!/usr/bin/env bash
# render.sh ID [final]: screenshot one slide of deck/ (initial state, or all fragments visible) into render/
cd "$(dirname "$0")"; mkdir -p render
id=$1; suf=0; P=${P:-deck/project}
html=$(cat $P/slides/$id.html)
if [[ ${2:-} == final ]]; then suf=9; html=$(echo "$html" | sed 's/class="\([^"]*\)fragment\([^"]*\)"/class="\1fragment visible\2"/g'); fi
{ echo '<!doctype html><html><head><meta charset="utf-8"><link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700;800&family=JetBrains+Mono:wght@400;700&display=swap" rel="stylesheet"><style>'
  cat $P/deck.css
  echo 'html,body{margin:0}section{position:relative;width:1920px;height:1080px}aside{display:none}p{margin:0;overflow-wrap:anywhere}svg text{font-family:Inter}</style></head><body>'
  echo "$html"; echo '</body></html>'; } > render/p-$id-$suf.html
python3 - render/p-$id-$suf.html <<'PY'
import json, sys, subprocess
p = sys.argv[1]; s = open(p).read()
for sid, blob in json.load(open('blobs.json')).items():
    w = subprocess.run(['wslpath', '-w', f'kgif/{sid}.gif'], capture_output=True, text=True).stdout.strip()
    s = s.replace(f'src="{blob}"', 'src="file:///' + w.replace(chr(92), '/') + '"')
open(p, 'w').write(s)
PY
"/mnt/c/Program Files/Google/Chrome/Application/chrome.exe" --headless --disable-gpu --hide-scrollbars --window-size=1920,1080 --virtual-time-budget=3000 --screenshot="$(wslpath -w $PWD)\\render\\p-$id-$suf.png" "$(wslpath -w $PWD/render/p-$id-$suf.html)" 2>/dev/null
echo $PWD/render/p-$id-$suf.png
