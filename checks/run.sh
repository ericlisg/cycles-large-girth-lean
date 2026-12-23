#!/bin/sh
set -eu
cd "$(dirname "$0")/../lean"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
while IFS= read -r m; do
  echo "BUILD $m"
  lean -j1 -o "$m.olean" "$m.lean" < /dev/null
  echo "PASS $m"
done < modules
lean -j1 --run ../checks/Extras.lean
lean -j1 --run ../checks/LogicalClosure.lean .
lean -j1 --run ../checks/ReplayAudit.lean
lean -j1 ../checks/Statements.lean
