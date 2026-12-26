"""Apply seven corruptions to the certificate, one at a time.

Each program must reject each corrupted file with the intended message.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WITNESS = HERE.parent / "data" / "witness.txt"


def corrupt(lines):
    yield "threshold", 0, "14 8792 10048 10072"
    yield "costs", 1, lines[1].replace("4655", "4654")
    yield "partition", 3, "2 12"
    yield "partition", 4, "3 25"
    yield "lower", 24, "9 18 26"
    yield "upper", 31, "2 11"
    yield "remainder", 44, "39"


rejected = 0
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "bad.txt"
    original = WITNESS.read_text(encoding="ascii").splitlines()
    for reason, index, replacement in corrupt(original):
        altered = original.copy()
        altered[index] = replacement
        if reason == "lower":
            # Swap 25 and 26 across bins while preserving loads and coverage.
            altered[27] = "25 27 28 29 30"
        if reason == "upper":
            # The only exact fit at the larger capacity is the pair (5418, 4655).
            # A strict fit there reproduces the packing at the smaller capacity.
            altered[30:44] = original[16:30]
        if altered == original:
            raise SystemExit("a corruption changed nothing")
        path.write_text("\n".join(altered) + "\n", encoding="ascii")
        bins = subprocess.run([sys.executable, "-I", str(HERE / "check_bins.py"), str(path)],
                              capture_output=True, text=True, timeout=20)
        items = subprocess.run([sys.executable, "-I", str(HERE / "check_items.py"), str(path)],
                               capture_output=True, text=True, timeout=20)
        for checker, result in (("check_bins.py", bins), ("check_items.py", items)):
            error = result.stderr.strip()
            if (result.returncode != 1 or reason not in error.lower()
                    or "Traceback" in error):
                raise SystemExit(f"{checker} did not reject the corrupted {reason}")
            rejected += 1
print(f"OK: {rejected} of 14 corruption tests rejected as intended")
