"""Reconstruct the CM multiplicities by both methods and challenge each with an altered value."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    if not __debug__ or sys.flags.optimize:
        sys.exit("Use Python with assertions enabled.")
    checks = Path(__file__).resolve().parent
    expected = checks / "cm_seed_11_7_19_expected.json"
    with TemporaryDirectory() as directory:
        altered = json.loads(expected.read_text())
        altered["quartic_at_sqrt77_plus_1"] = 1
        wrong = Path(directory) / "altered.json"
        wrong.write_text(json.dumps(altered))
        for command, diagnostic in ((["cm_seed_11_7_19.py", "--expect"], "expected multiplicities"),
                                    (["verify_pari.py"], "multiplicity mismatch")):
            args = [sys.executable, *command]
            subprocess.run([*args, expected], cwd=checks, check=True)
            result = subprocess.run([*args, wrong], cwd=checks, capture_output=True, text=True)
            if result.returncode == 0 or diagnostic not in (result.stdout + result.stderr).lower():
                sys.exit(f"Expected a multiplicity mismatch from {command[0]}: {result.stderr}")


if __name__ == "__main__":
    main()
