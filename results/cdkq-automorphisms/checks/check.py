#!/usr/bin/env python3
"""Single public entry point for finite checks of the CD(k, q) automorphism proof.

Run from the result folder:
    python3 -I checks/check.py

Requires Python 3.10+ (standard library only) and a C++17 compiler (g++).
Runs:
  1. checks/verify_finite_steps.py and its --tamper negative test.
  2. Compilation and execution of checks/verify_cdkq_aut.cpp and its --tamper negative test.
"""

from pathlib import Path
import subprocess
import sys
import tempfile


def run_ok(cmd, label):
    print(f"=== {label} ===")
    res = subprocess.run(cmd, check=False)
    if res.returncode != 0:
        print(f"FAIL: {label} exited with code {res.returncode}", file=sys.stderr)
        sys.exit(res.returncode)


def run_must_fail(cmd, label):
    res = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    if res.returncode == 0:
        print(f"FAIL: {label} unexpectedly exited 0!", file=sys.stderr)
        sys.exit(1)
    print(f"PASS: {label} rejected (exit {res.returncode}).")


def main():
    root = Path(__file__).resolve().parent.parent
    checks = root / "checks"

    py_verifier = checks / "verify_finite_steps.py"
    cpp_source = checks / "verify_cdkq_aut.cpp"

    run_ok([sys.executable, "-I", str(py_verifier)], "Python finite-step algebraic and combinatorial checks")
    run_must_fail([sys.executable, "-I", str(py_verifier), "--tamper"], "verify_finite_steps.py --tamper")

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "verify_cdkq_aut"
        run_ok(["g++", "-O3", "-std=c++17", str(cpp_source), "-o", str(exe)], "Compile C++17 3-path stabilizer verifier")
        run_ok([str(exe)], "C++17 exact 3-path stabilizer and polarity checks")
        run_must_fail([str(exe), "--tamper"], "verify_cdkq_aut --tamper")
        run_must_fail([str(exe), "--tamper-table"], "verify_cdkq_aut --tamper-table")

    print("ALL FINITE CHECKS PASSED.")


if __name__ == "__main__":
    main()
