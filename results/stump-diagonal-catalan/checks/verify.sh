#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
sed '1s/0 4/0 2/' witness.txt > "$tmp/wrong"
for checker in trace.py check_g4_diagonal.py; do
    python3 -I "$checker" witness.txt
    if python3 -I "$checker" "$tmp/wrong" > "$tmp/log" 2>&1; then
        echo "bad certificate passed $checker" >&2
        exit 1
    fi
    grep -Eq 'wrong determinant multiplicity at \(0, 2\)|\(0, 2\) has determinant multiplicity 0' "$tmp/log"
done
python3 -I hcheck.py > "$tmp/actual"
diff -u weights.txt "$tmp/actual"
python3 -I axis.py weights.txt
sed 's/^20 2 3 5 2$/20 2 3 6 3/' weights.txt > "$tmp/overclaim"
if diff -u "$tmp/overclaim" "$tmp/actual" > "$tmp/difference"; then exit 1; fi
grep -q '^+20 2 3 5 2$' "$tmp/difference"
if python3 -I axis.py "$tmp/overclaim" > "$tmp/log" 2>&1; then exit 1; fi
grep -q 'bad ranks at 20,2' "$tmp/log"
tail -1 "$tmp/actual"
echo "Both G4 checkers rejected the spurious degree. Both H3 checks rejected the inflated weight."
python3 -I specialization.py
