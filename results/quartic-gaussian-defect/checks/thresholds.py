"""Evaluate the cubic products on both sides of the dimension thresholds."""

from math import comb

import numpy as np
from flint import nmod_mat


def check():
    modulus = 1009
    rng = np.random.default_rng(11)
    for cubes, cases in (
        (False, [(8, 15), (8, 16), (9, 18), (9, 19), (12, 30), (12, 31)]),
        (True, [(8, 13), (8, 14), (8, 11), (9, 12), (12, 15)]),
    ):
        for n, k in cases:
            points = rng.integers(modulus, size=(k * (n + 1) + 60, n))
            columns = []
            for _ in range(k):
                matrix = rng.integers(modulus, size=(n, n))
                values = np.sum(((points @ matrix) % modulus) * points, axis=1) % modulus
                columns.append(values[:, None] * points % modulus)
                if cubes:
                    mean = points @ rng.integers(modulus, size=n) % modulus
                    columns.append((mean ** 3 % modulus)[:, None])
            evaluated = np.concatenate(columns, axis=1)
            rank = nmod_mat(evaluated.tolist(), modulus).rank()
            if rank != min(k * (n + int(cubes)), comb(n + 2, 3)):
                raise ValueError(f"Unexpected cubic evaluation rank at {(n, k, cubes)}")
            print(f"Cubics n={n} k={k} with pure cubes={cubes}: rank {rank}")
    scalar = nmod_mat([[4, 1, 0], [16, 6, 2], [10, 4, 2]], modulus)
    linear = nmod_mat([[3, 1], [4, 2]], modulus)
    if (int(scalar.det()), int(linear.det())) != (4, 2):
        raise ValueError("Incorrect diagonal lift pivots")
    for n in range(943, 950):
        capacity = 11 * comb(n // 8, 2)
        if (capacity >= (n + 3) * (n + 4) // 12) != (n >= 944):
            raise ValueError(f"Incorrect block cutoff at {n}")
    print("Lift pivots 4, 2, 2 and block cutoff 944")
