"""Replay the exact finite certificate, identities and analytic constants."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

CHECKS = Path(__file__).resolve().parent
MANIFEST = CHECKS.parent / "data" / "finite.manifest"


def run_python(script, *args):
    subprocess.run([sys.executable, "-B", CHECKS / script, *args], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true",
                        help="also run the independent node checker (native binary128 long double and GMP)")
    args = parser.parse_args()
    run_python("check_identity.py")
    run_python("check_from_definitions.py")
    run_python("check_constants.py")
    run_python("check_finite.py", "replay", MANIFEST)
    if args.direct:
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "check_nodes"
            subprocess.run(["g++", "-O3", "-std=c++17", "-frounding-math", "-ffp-contract=off",
                            "-fno-fast-math", CHECKS / "independent_checker.cpp", "-lgmpxx",
                            "-lgmp", "-o", exe], check=True)
            subprocess.run([exe, MANIFEST], check=True)


if __name__ == "__main__":
    main()
