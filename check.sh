#!/usr/bin/env bash
# Independent kernel checks of the built package (run `python3 build.py` first).
# usage: bash check.sh [BUILD_DIR]        (default BUILD_DIR=build; works in Git Bash, macOS, Linux)
# Uses the binaries of the toolchain that `lean` (or $LEAN) belongs to:
#   1. tools/AxScan.lean           axiom scan of every declaration (exit 0 required)
#   2. leanchecker --fresh         Lean's kernel replays PublicAPI and all imports from an empty state
#   3. leanexport                  export of the declarations that no other declaration uses
#                                  (their dependency closure contains every declaration of the package)
#   4. leanchecker --from-export   Lean's kernel replays the export; the export must declare no axiom
#   5. nanoda_bin                  second kernel (Rust) on the same export, permitted_axioms = []
set -u
cd "$(dirname "$0")"
OUT="${1:-build}"
LEAN="${LEAN:-lean}"
ROOT_MOD=TruncPolyF2Lower.PublicAPI
PREFIX="$("$LEAN" --print-prefix)" || { echo "cannot run $LEAN"; exit 1; }
if command -v cygpath >/dev/null 2>&1; then PREFIX="$(cygpath -u "$PREFIX")"; fi
BIN="$PREFIX/bin"
export LEAN_PATH="$OUT"
export LEAN_NUM_THREADS=1
fail=0
step() { printf '%s\n' "$*"; }

[ -f "$OUT/TruncPolyF2Lower/PublicAPI.olean" ] || { echo "no $OUT/TruncPolyF2Lower/PublicAPI.olean: run python3 build.py first"; exit 1; }
"$LEAN" --version

out=$("$LEAN" --run tools/AxScan.lean "$ROOT_MOD" "$OUT/axscan.json" 2>&1); rc=$?
step "[1] AxScan rc=$rc: $(printf '%s\n' "$out" | tail -n 1)"
[ $rc -eq 0 ] && printf '%s' "$out" | grep -q '^AXSCAN_OK' || fail=1

"$BIN/leanchecker" --fresh "$ROOT_MOD" > "$OUT/leanchecker_fresh.log" 2>&1; rc=$?
step "[2] leanchecker --fresh $ROOT_MOD rc=$rc"
[ $rc -eq 0 ] || fail=1

names=$(tr -d '\r' < "$OUT/axscan.json.leaves.txt" | tr '\n' ' ')
count=$(printf '%s' "$names" | wc -w | tr -d ' ')
chars=$(( ${#names} + ${#ROOT_MOD} + 64 ))
step "[3] export roots: $count names, command line about $chars characters (limit 30000)"
if [ "$chars" -ge 30000 ] || [ "$count" -eq 0 ]; then echo "    command line too long or empty"; fail=1; fi
# shellcheck disable=SC2086
"$BIN/leanexport" "$ROOT_MOD" -- $names > "$OUT/proof.ndjson" 2> "$OUT/leanexport.err"; rc=$?
bytes=$(wc -c < "$OUT/proof.ndjson" | tr -d ' ')
panic=$(grep -c -i 'panic' "$OUT/leanexport.err")
axl=$(grep -c '"axiom"' "$OUT/proof.ndjson")
step "    leanexport rc=$rc bytes=$bytes panic_lines=$panic axiom_lines=$axl"
if [ $rc -ne 0 ] || [ "$bytes" -eq 0 ] || [ "$panic" -ne 0 ] || [ "$axl" -ne 0 ]; then fail=1; fi

"$BIN/leanchecker" --from-export "$OUT/proof.ndjson" > "$OUT/leanchecker_export.log" 2>&1; rc=$?
step "[4] leanchecker --from-export rc=$rc"
[ $rc -eq 0 ] || fail=1

sed "s#\"export_file_path\": *\"[^\"]*\"#\"export_file_path\": \"$OUT/proof.ndjson\"#" tools/nanoda.json > "$OUT/nanoda.run.json"
out=$("$BIN/nanoda_bin" "$OUT/nanoda.run.json" 2>&1); rc=$?
printf '%s\n' "$out" > "$OUT/nanoda.log"
checked=$(printf '%s\n' "$out" | grep -o 'Checked [0-9]* declarations with no errors' | tail -n 1)
step "[5] nanoda_bin rc=$rc: ${checked:-no success line}"
if [ $rc -ne 0 ] || [ -z "$checked" ]; then fail=1; fi

if [ $fail -eq 0 ]; then echo "CHECK_OK"; else echo "CHECK_FAIL"; fi
exit $fail
