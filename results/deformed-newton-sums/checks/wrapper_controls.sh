#!/bin/sh
# Controls for inverse_curves.sh, in CORRUPT mode (well under a minute).  The shipped corruption
# must give status 1.  Three damaged copies of the two programs must give status 2:
#   misspelled: the case procedure is called by a wrong name, so Singular reports an undefined
#               procedure, no case runs, and the program still prints "all cases agree";
#   late-error: the case runs and reports its mismatch, then an undefined call raises an error;
#   no-verdict: the case call is replaced by a statement that sets no failure, so no error
#               occurs, no verdict is printed and the program prints "all cases agree".
# Usage: sh wrapper_controls.sh   (exit 0 when every control gives its expected status)
set -eu
here=$(cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0

run() { # expected status, label, then the SINGULAR_DIR to use
  rc=0
  CORRUPT=1 SINGULAR_DIR="$3" sh "$here/inverse_curves.sh" >"$tmp/$2.log" 2>&1 || rc=$?
  if [ "$rc" -eq "$1" ]; then
    echo "control $2: exit $rc as expected"
  else
    echo "control $2: exit $rc, expected $1"
    fail=1
  fi
}

damage() { # label, sed expression applied to both programs
  mkdir "$tmp/$1"
  for prog in inverse_curves.sing pair_strings.sing; do
    sed "$2" "$here/$prog" >"$tmp/$1/$prog"
    if cmp -s "$here/$prog" "$tmp/$1/$prog"; then
      echo "control $1: the damage did not change $prog"
      fail=1
    fi
  done
}

run 1 shipped "$here"

damage misspelled 's/1 - runCase(/1 - runCsae(/; s/1 - stringCase(/1 - stringCsae(/'
run 2 misspelled "$tmp/misspelled"

damage late-error 's/^if (failures > 0) {/undefinedControlCall(); &/'
run 2 late-error "$tmp/late-error"

damage no-verdict '/runCase(2, 2, 2, 1, -1, 3,/s/.*/  failures = failures + 0;/; /stringCase(3, 1, 3,/s/.*/  failures = failures + 0;/'
run 2 no-verdict "$tmp/no-verdict"

if [ "$fail" -eq 0 ]; then echo "all controls behave as expected"; fi
exit "$fail"
