#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 check.py dual.json "$work/views"
python3 audit.py dual.json "$work/views"
python3 - "$work/bad" <<'PY'
import json,sys
with open("dual.json") as f:
    t = json.load(f)
t[1][1][0] += 1
with open(sys.argv[1],"w") as f:
    json.dump(t,f)
PY
sed '1d' "$work/views" > "$work/gap"
reject() {
    reason=$1
    shift
    if python3 "$@" > "$work/log" 2>&1; then
        echo "corruption accepted" >&2
        exit 1
    else
        code=$?
    fi
    echo "$1 rejected, status $code"
    grep -F "AssertionError: $reason" "$work/log" || { cat "$work/log"; exit 1; }
}
reject "saturated equality" check.py "$work/bad" "$work/other"
reject "bad saturated row" audit.py "$work/bad" "$work/views"
reject "('missing orbit'" audit.py dual.json "$work/gap"
