"""Validate the construction results and emit a solver-independent transcript."""
import json
import sys

rows = [json.loads(line) for line in sys.stdin]
cases = [row for row in rows if row["n"] <= row["d"] + 3]
if len(cases) != 179 or {row["d"] for row in cases} != set(range(2, 9)):
    sys.exit("incomplete set of construction cases")
for row in cases:
    if row["construct"] is not True:
        sys.exit(f"construction failed for {row['kind']} in dimension {row['d']}")
    # Floating-point search diagnostics may depend on the solver and platform.
    exact = {key: value for key, value in row.items() if key != "search"}
    print(json.dumps(exact, sort_keys=True))
