#!/usr/bin/env python3
"""Build and run the circular census against the paper's finite claims."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


MAXIMA = {
    1: (1, ["0"]),
    2: (2, ["10"]),
    3: (4, ["201", "210"]),
    4: (9, ["3201", "3210"]),
    5: (21, ["43021", "43102", "43201", "43210"]),
    6: (51, ["453210", "543021", "543102", "543201", "543210"]),
    7: (131, ["5643210"]),
    8: (341, ["67543210"]),
    9: (897, ["786543210"]),
    10: (2400, ["8975643210"]),
}
TEN = {"8976543210": 2383, "8967543210": 2391, "8975643210": 2400}


def check(executable, n):
    queries = TEN if n == 10 else {}
    result = subprocess.run(
        [str(executable), str(n)],
        input="\n".join(queries),
        text=True,
        capture_output=True,
        check=True,
    )
    lines = result.stdout.splitlines()
    observed = [line for line in lines if not line.startswith("word ")]
    maximum, permutations = MAXIMA[n]
    expected = [
        f"total {(n + 1) ** (n - 1)}",
        f"max {maximum}",
        *(f"maximizer {permutation}" for permutation in permutations),
        *(f"query {i} {size}" for i, size in enumerate(queries.values())),
    ]
    if observed != expected:
        raise SystemExit(f"n={n} census mismatch\nExpected {expected}\nObserved {observed}")
    print(f"n={n}: maximum {maximum}; maximizers {', '.join(permutations)}")
    if queries:
        for permutation, size in queries.items():
            print(f"  {permutation}: {size}")


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        executable = Path(work) / "census"
        source = Path(__file__).with_name("replay_circle.cpp")
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
             "-Werror", str(source), "-o", str(executable)],
            check=True,
        )
        for n in MAXIMA:
            check(executable, n)
