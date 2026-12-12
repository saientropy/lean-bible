#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 generate.py
git diff --exit-code -- Bible/Corpus.lean
lake build
lake env lean Tests.lean
lake env lean Audit.lean
python3 reader.py --check
lake env lean --run Main.lean audit
phrase='love your neighbor as yourself'
lake env lean --run Main.lean find "$phrase" | diff -u <(grep -F "$phrase" Data/engwebp.txt) -
lake env lean --run Main.lean joh 11:35 | grep -Fx 'JOH 11:35 Jesus wept.'
lake env lean --run Main.lean ACT 8:37 | grep -Fx 'ACT 8:37 [blank in source]'
if lake env lean --run Main.lean REV 22:22; then
  echo 'Out-of-range verse was accepted.' >&2
  exit 1
else
  [[ $? == 1 ]]
fi
echo 'All checks passed.'
