#!/bin/sh
# Run the Singular checks of the module structures on inverse curves.
# Usage: sh inverse_curves.sh             (exit 0 when every case of both programs agrees)
#        CORRUPT=1 sh inverse_curves.sh   (wrong inputs; must exit 1)
#        LARGE=1 sh inverse_curves.sh     (the large cases of pair_strings.sing instead of the small ones)
# Exit status: 0 when both programs ran cleanly, printed the expected number of case verdicts
# and every verdict is OK; 1 when they ran cleanly with the expected number of verdicts and at
# least one is MISMATCH; 2 when a run cannot be trusted: Singular printed an error line
# (beginning "?"), exited nonzero, or printed a different number of verdicts or a summary
# that disagrees with them.  SINGULAR_DIR=DIR runs the programs found in DIR instead of this
# folder; wrapper_controls.sh uses it to check that damaged programs give status 2.
set -eu
here=$(cd "$(dirname "$0")" && pwd -P)
dir=${SINGULAR_DIR:-$here}
status=0
for prog in inverse_curves.sing pair_strings.sing; do
  if [ -n "${CORRUPT:-}" ]; then
    want=1
  elif [ "$prog" = inverse_curves.sing ]; then
    want=11
  elif [ -n "${LARGE:-}" ]; then
    want=3
  else
    want=30
  fi
  rc=0
  out=$(cd "$dir" && Singular -q "$prog" </dev/null 2>&1) || rc=$?
  printf '%s\n' "$out"
  errors=$(printf '%s\n' "$out" | grep -c '^[[:space:]]*?' || true)
  ok=$(printf '%s\n' "$out" | grep -c '  OK$' || true)
  bad=$(printf '%s\n' "$out" | grep -c '  MISMATCH$' || true)
  if [ "$bad" -eq 0 ]; then
    summary=$(printf '%s\n' "$out" | grep -c '^all cases agree$' || true)
  else
    summary=$(printf '%s\n' "$out" | grep -c "^$bad case(s) disagree\$" || true)
  fi
  if [ "$rc" -ne 0 ] || [ "$errors" -ne 0 ] || [ $((ok + bad)) -ne "$want" ] || [ "$summary" -ne 1 ]; then
    echo "$prog: UNTRUSTED RUN (Singular exit $rc, $errors error lines, $ok OK and $bad MISMATCH verdicts of $want expected, summary lines $summary)"
    status=2
  elif [ "$bad" -ne 0 ]; then
    echo "$prog: $bad of $want cases disagree"
    [ "$status" -eq 2 ] || status=1
  else
    echo "$prog: $ok of $want cases agree"
  fi
done
exit "$status"
