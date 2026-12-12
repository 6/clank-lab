"""Confirm the theorem bodies are present and generate an invalid proof control."""

import json
from pathlib import Path


REQUIRED = set("""
SZ.recovery SZ.generic SZ.main_of_inputs SZ.nodes SZ.chart SZ.recover
SZ.nonempty_open SZ.realizes SZ.interp SZ.place SZ.specialize
SZ.Local.branch_of_interpolation SZ.Local.extreme SZ.Local.unsigned SZ.Local.separate
""".split())

names = {0: ""}
seen = set()
with open("proof.ndjson", encoding="utf-8") as source, open(
    "broken.ndjson", "w", encoding="utf-8"
) as broken:
    for line in source:
        row = json.loads(line)
        if "in" in row:
            part = row.get("str") or row["num"]
            prefix = names[part["pre"]]
            names[row["in"]] = f"{prefix}.{part.get('str', part.get('i'))}".lstrip(".")
        theorem = row.get("thm")
        if theorem is not None and names[theorem["name"]] in REQUIRED:
            name = names[theorem["name"]]
            if not isinstance(theorem.get("value"), int) or theorem["value"] == theorem["type"]:
                raise SystemExit(f"Missing proof body for {name}")
            if name in seen:
                raise SystemExit(f"Repeated proof body for {name}")
            seen.add(name)
            if name == "SZ.recovery":
                theorem["value"] = theorem["type"]
                line = json.dumps(row, separators=(",", ":")) + "\n"
        broken.write(line)

if missing := REQUIRED - seen:
    raise SystemExit(f"Missing theorems from export {sorted(missing)}")
print(f"Found all {len(seen)} proof bodies", flush=True)

for config, export in [("valid", "proof"), ("corrupt", "broken")]:
    data = {
        "export_file_path": str(Path(f"{export}.ndjson").resolve()),
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "unpermitted_axiom_hard_error": True,
        "num_threads": 2,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    Path(f"{config}.json").write_text(json.dumps(data), encoding="utf-8")
