#!/usr/bin/env bash
# Kernel check of every law except the open `minimal` law.
# Copies the sources to a temp dir and removes `minimal` from LAWS.bend there.
set -e
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp main.bend SPEC.bend PROOF.bend "$tmp/"
uv run python - "$tmp/LAWS.bend" <<'PY'
import sys
s = open('LAWS.bend').read()
a = s.index('# LAW: in minimal mode, no valid script'); b = s.index('# Phases (xdl_recs_cmp')
open(sys.argv[1], 'w').write(s[:a] + s[b:])
PY
cd "$tmp" && bend PROOF.bend --verdict
