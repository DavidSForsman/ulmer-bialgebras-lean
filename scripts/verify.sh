#!/usr/bin/env bash
# Check this repository: the steps of README.md, "Check it yourself", in the README's order.
#
#   scripts/verify.sh             steps 2 to 4: the build and its `sorry` warnings, the
#                                 axioms, Lean's Comparator
#   scripts/verify.sh --all       and the "More checks": the compiled types, the announced
#                                 theorems, and the Comparator on every Palomar entry
#   scripts/verify.sh --no-cache  skip `lake exe cache get` (Mathlib's compiled files are there)
#   scripts/verify.sh --no-comparator  skip Lean's Comparator (on purpose: see below)
#
# The script ends with one line per check. It exits 1 if a check failed, 3 if none failed but a
# check could not run, and 0 if every check ran and passed. The Comparator needs `bubblewrap`,
# which exists only on Linux (README, step 4): without it, the Comparator does not run, and the
# script exits 3, not 0. With `--no-comparator`, it skips the Comparator and can exit 0.
set -uo pipefail
ALL=0
CACHE=1
COMPARATOR=1
for a in "$@"; do
  case "$a" in
    --all) ALL=1 ;;
    --no-cache) CACHE=0 ;;
    --no-comparator) COMPARATOR=0 ;;
    *) echo "usage: scripts/verify.sh [--all] [--no-cache] [--no-comparator]"; exit 2 ;;
  esac
done
cd "$(dirname "$0")/.." || exit 2
LOG=$(mktemp -d)
SUMMARY=()
FAILED=0
NOT_RUN=0
report() {  # report <check> <ok|FAILED|not run|skipped> [<reason>]
  SUMMARY+=("$1: $2${3:+ ($3)}")
  [ "$2" = FAILED ] && FAILED=1
  [ "$2" = "not run" ] && NOT_RUN=1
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
  if [ "$COMPARATOR" = 0 ]; then
    report "Comparator" skipped "--no-comparator"
  elif command -v bwrap > /dev/null 2>&1; then
    export PATH="$(lean --print-prefix)/bin:$PATH"
    for cfg in comparator.json UlmerBialgebras/Extras/comparator.json; do
      check="Comparator ($cfg)"
      log="comparator-$(echo "$cfg" | tr / -).log"
      if run "$check" "$log" lake comparator --config "$cfg"; then
        if grep -qF "Lean default kernel accepts the solution" "$LOG/$log" \
            && grep -qF "Your solution is okay!" "$LOG/$log"; then
          report "$check" ok
        else
          report "$check" FAILED "no verdict line; see $LOG/$log"
        fi
      fi
    done
  else
    report "Comparator" "not run" "bubblewrap is not installed; see README.md, step 4"
  fi
  # More checks.
  if [ "$ALL" = 1 ]; then
    run "Compiled types" types.log lake env lean scripts/check_compiled_types.lean \
      && report "Compiled types" ok
    run "Announced theorems" announced.log lake env lean scripts/check_announced.lean \
      && report "Announced theorems" ok
    if [ "$COMPARATOR" = 0 ]; then
      report "Palomar entries" skipped "--no-comparator"
    elif command -v bwrap > /dev/null 2>&1; then
      for cfg in Palomar/*/comparator.json; do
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
if [ "$FAILED" = 1 ]; then
  exit 1
fi
if [ "$NOT_RUN" = 1 ]; then
  echo "Not every check ran (exit status 3); scripts/verify.sh --no-comparator skips the Comparator."
  exit 3
fi
exit 0
