#!/usr/bin/env bash
# Check this repository: the steps of README.md, "Check it yourself", in the README's order.
#
#   scripts/verify.sh             steps 2 to 4: the build and its `sorry` warnings, the
#                                 axioms, Lean's Comparator
#   scripts/verify.sh --all       and the "More checks": the compiled types, the announced
#                                 theorems, and the Comparator on every Palomar entry
#   scripts/verify.sh --no-cache  skip `lake exe cache get` (Mathlib's compiled files are there)
#
# The Comparator needs `bubblewrap`, which exists only on Linux (README, step 4). Without it, the
# script says that the Comparator was not run; it does not count that as a pass.
# The script ends with one line per check and exits 1 if any check failed.
set -uo pipefail
ALL=0
CACHE=1
for a in "$@"; do
  case "$a" in
    --all) ALL=1 ;;
    --no-cache) CACHE=0 ;;
    *) echo "usage: scripts/verify.sh [--all] [--no-cache]"; exit 2 ;;
  esac
done
cd "$(dirname "$0")/.." || exit 2
LOG=$(mktemp -d)
SUMMARY=()
FAILED=0
report() {  # report <check> <ok|FAILED|not run> [<reason>]
  SUMMARY+=("$1: $2${3:+ ($3)}")
  [ "$2" = FAILED ] && FAILED=1
  return 0
}
run() {  # run <check> <log> <command...>: run it, keep its output, report a failure
  local check=$1 log=$2
  shift 2
  echo "== $check: $*"
  if "$@" 2>&1 | tee "$LOG/$log"; then return 0; fi
  report "$check" FAILED "see $LOG/$log"
  return 1
}
expect() {  # expect <check> <log> <text>: the log must contain the text
  if grep -qF -- "$3" "$LOG/$2"; then report "$1" ok; else report "$1" FAILED "expected: $3"; fi
}

# 2. Build it.
if [ "$CACHE" = 1 ]; then
  run "Mathlib cache" cache.log lake exe cache get || true
fi
if run "Build" build.log lake build; then
  report "Build" ok
  run "Sorry warnings" sorry.log python3 scripts/check_sorry.py "$LOG/build.log" \
    && report "Sorry warnings" ok
  # 3. Check the axioms.
  if run "Axioms" axioms.log python3 scripts/check_axioms.py; then
    expect "Axioms" axioms.log "125 proved, 0 open (sorry), 0 with other axioms, of 125"
  fi
  # 4. Run Lean's Comparator.
  if command -v bwrap > /dev/null 2>&1; then
    export PATH="$(lean --print-prefix)/bin:$PATH"
    if run "Comparator" comparator.log lake comparator --config comparator.all.json; then
      if grep -qF "Lean default kernel accepts the solution" "$LOG/comparator.log" \
          && grep -qF "Your solution is okay!" "$LOG/comparator.log"; then
        report "Comparator" ok
      else
        report "Comparator" FAILED "no verdict line; see $LOG/comparator.log"
      fi
    fi
  else
    report "Comparator" "not run" "bubblewrap is not installed; see README.md, step 4"
  fi
  # More checks.
  if [ "$ALL" = 1 ]; then
    run "Compiled types" types.log lake env lean scripts/check_compiled_types.lean \
      && report "Compiled types" ok
    run "Announced theorems" announced.log lake env lean scripts/check_announced.lean \
      && report "Announced theorems" ok
    if command -v bwrap > /dev/null 2>&1; then
      for cfg in palomar/*/comparator.json; do
        [ -e "$cfg" ] || continue
        id=$(basename "$(dirname "$cfg")")
        if run "Palomar $id" "palomar-$id.log" lake comparator --config "$cfg"; then
          expect "Palomar $id" "palomar-$id.log" "Your solution is okay!"
        fi
      done
    else
      report "Palomar entries" "not run" "bubblewrap is not installed"
    fi
  fi
fi

echo
echo "== Summary (logs in $LOG)"
printf '%s\n' "${SUMMARY[@]}"
exit "$FAILED"
