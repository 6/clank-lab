"""Check root presence and exported axioms. Change one proof to its own type."""

import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
target = sys.argv[2]
wanted = set(sys.argv[2:])
names = {0: ""}
axioms = set()
seen = set()
with (out / "proof.ndjson").open("rb") as good, (out / "wrong.ndjson").open("wb") as bad:
    for number, line in enumerate(good, 1):
        # Lean 4.34.0 NDJSON emits one record per line. Expression records
        # are copied verbatim. Nanoda checks the complete expression graph.
        if line.startswith(b'{"in":'):
            entry = json.loads(line)
            part = entry.get("str") or entry["num"]
            leaf = part["str"] if "str" in part else str(part["i"])
            prefix = names[part["pre"]]
            names[entry["in"]] = prefix + "." + leaf if prefix else leaf
        elif line.startswith(b'{"axiom":'):
            axioms.add(names[json.loads(line)["axiom"]["name"]])
        elif line.startswith(b'{"thm":'):
            record = json.loads(line)
            thm = record["thm"]
            name = names[thm["name"]]
            if name in wanted:
                if name in seen or type(thm.get("value")) is not int or thm["value"] == thm["type"]:
                    raise SystemExit(f"missing, invalid or duplicate proof for {name}")
                seen.add(name)
                print(f"{name} at line {number}, type {thm['type']}, value {thm['value']}")
                if name == target:
                    thm["value"] = thm["type"]
                    line = (json.dumps(record, separators=(",", ":")) + "\n").encode()
        bad.write(line)

if seen != wanted:
    raise SystemExit(f"missing theorems {wanted - seen}")
if axioms != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"unexpected axiom set {axioms}")
print("exported axioms", sorted(axioms))
print(f"replaced only the proof of {target} with its type")
