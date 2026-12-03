#!/bin/sh
# Check the explicit configuration and the Jacobian minors for the seven
# listed (n, d), then confirm that two altered certificates are rejected.
set -eu
cd "$(dirname "$0")"
python3 -B -I replay_minors.py
python3 -B -I - <<'PY'
import copy
import json
import sys
from pathlib import Path

sys.path.insert(0, ".")
from direct_tangent import run
from replay_minors import check

certificates = json.loads(Path("certificates.json").read_text())
for certificate in certificates:
    n, d, mode = certificate["n"], certificate["d"], certificate["mode"]
    if json.loads(json.dumps(run(n, d, mode))) != certificate:
        raise SystemExit(f"mismatch at {(n, d, mode)}")

sample = next(c for c in certificates if c["mode"] == "valid")
for field in ("wrong residue", "repeated column"):
    broken = copy.deepcopy(sample)
    if field == "wrong residue":
        broken["column_minor_det_mod_p"] = (broken["column_minor_det_mod_p"] + 1) % broken["p"]
    else:
        broken["pivot_columns"][-1] = broken["pivot_columns"][0]
    try:
        check(broken)
    except AssertionError:
        continue
    raise SystemExit(f"accepted an altered certificate: {field}")
print(f"{len(certificates)} configurations recomputed; both altered certificates rejected")
PY
