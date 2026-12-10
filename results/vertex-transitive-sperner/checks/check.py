#!/usr/bin/env python3
"""Run both checkers on the certificate and on four altered certificates."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
COUNTS = [1, 16, 64, 64, 32] + [0] * 12
# Each altered certificate and the reason each checker must give for rejecting it.
ALTERED = (
    ("missing-independent-set", "independent_layer_cover", "INDEPENDENT_LAYER_COVER"),
    ("invalid-antichain-member", "antichain_member_not_independent",
     "ANTICHAIN_MEMBER_NOT_INDEPENDENT"),
    ("nonautomorphism-permutation", "automorphism_adjacency", "ADJACENCY_PRESERVATION"),
    ("duplicate-antichain-member", "mask_order_or_duplicate", "SCHEMA_SORTED_UNIQUE"),
)


def run(checker, certificate):
    return subprocess.run(
        [sys.executable, "-I", str(ROOT / "checks" / checker), str(certificate)],
        capture_output=True, text=True, check=False)


def rejection_reason(checker, result):
    if result.returncode != 1:
        return None
    if checker == "checker_a.py":
        text = result.stderr.strip()
        return text.split(":")[1].strip() if text.startswith("REJECT:") else None
    return json.loads(result.stderr).get("reason")


def main():
    certificate = ROOT / "data" / "certificate.json"
    for checker in ("checker_a.py", "checker_b.py"):
        result = run(checker, certificate)
        if result.returncode != 0:
            sys.exit(f"{checker} rejected the certificate: {result.stderr.strip()}")
        report = json.loads(result.stdout)
        if (report["status"] != "PASS" or report["layer_counts"] != COUNTS
                or report["antichain_size"] != 80 or report["largest_layer"] != 64):
            sys.exit(f"{checker}: unexpected report {report}")
        print(f"{checker}: independent sets by size {COUNTS[:5]}, "
              f"antichain of size 80, largest layer 64")
    for name, reason_a, reason_b in ALTERED:
        altered = ROOT / "data" / "corruptions" / f"{name}.json"
        for checker, reason in (("checker_a.py", reason_a), ("checker_b.py", reason_b)):
            got = rejection_reason(checker, run(checker, altered))
            if got != reason:
                sys.exit(f"{checker} on {name}: expected rejection {reason}, got {got}")
    print("Both checkers reject all four altered certificates for the stated reasons.")
    print("PASS")


if __name__ == "__main__":
    main()
