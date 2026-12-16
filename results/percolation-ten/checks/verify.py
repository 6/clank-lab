"""Run both exact computations. A failure in either rejects the result."""
import subprocess
import sys
from pathlib import Path

for program in ("bound.py", "independent.py"):
    print(f"Running {program}", flush=True)
    subprocess.run([sys.executable, "-B", Path(__file__).with_name(program)], check=True)
