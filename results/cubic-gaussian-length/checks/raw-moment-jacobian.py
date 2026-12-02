#!/usr/bin/env python3
"""Generate and independently differentiate ordinary Gaussian mixture moments."""
import argparse
import hashlib
import itertools
import sys

N = 16
PRIME = 1009
SEED = 0x5A17C0DE
PAIRS = list(itertools.combinations_with_replacement(range(N), 2))
ROWS = [row for degree in range(4)
        for row in itertools.combinations_with_replacement(range(N), degree)]
STRIDE = 1 + N + len(PAIRS)
PAIR_INDEX = {pair: 1 + N + i for i, pair in enumerate(PAIRS)}


def components(duplicate):
    state = SEED

    def draw():
        nonlocal state
        state = (1664525 * state + 1013904223) & 0xffffffff
        return state >> 16

    data = []
    for weight in (2, 3, 5):
        mean = [draw() % 17 - 8 for _ in range(N)]
        b = [[draw() % 7 - 3 for _ in range(N)] for _ in range(N)]
        cov = [[int(i == j) + sum(x * y for x, y in zip(b[i], b[j]))
                for j in range(N)] for i in range(N)]
        data.append((weight, mean, cov))
    if duplicate:
        weight, mean, cov = data[1]
        data[2] = (weight, mean[:], [r[:] for r in cov])
    return data


def raw(row, mean, cov):
    if not row:
        return 1
    if len(row) == 1:
        return mean[row[0]]
    if len(row) == 2:
        i, j = row
        return mean[i] * mean[j] + cov[i][j]
    i, j, k = row
    return (mean[i] * mean[j] * mean[k] + mean[i] * cov[j][k]
            + mean[j] * cov[i][k] + mean[k] * cov[i][j])


def jacobian(data):
    matrix = []
    for row in ROWS:
        values = [0] * (len(data) * STRIDE)
        for component, (weight, mean, cov) in enumerate(data):
            base = component * STRIDE
            values[base] = raw(row, mean, cov)
            for r, a in enumerate(row):
                other = row[:r] + row[r + 1:]
                values[base + 1 + a] += weight * raw(other, mean, cov)
                for t in range(r + 1, len(row)):
                    pair = a, row[t]
                    rest = row[:r] + row[r + 1:t] + row[t + 1:]
                    values[base + PAIR_INDEX[pair]] += weight * raw(rest, mean, cov)
        matrix.append([a % PRIME for a in values])
    return matrix


def check_all_columns(matrix, data):
    # Vary an original parameter in the literal raw moments. The other
    # summands in the mixture are constant in that parameter.
    inv12 = pow(12, -1, PRIME)
    for ci, (weight, mean, cov) in enumerate(data):
        for j in range(STRIDE):
            evaluations = []
            for delta in (1, -1, 2, -2):
                w = weight
                if j == 0:
                    w += delta
                elif j <= N:
                    mean[j - 1] += delta
                else:
                    a, b = PAIRS[j - 1 - N]
                    cov[a][b] += delta
                    if a != b:
                        cov[b][a] += delta
                evaluations.append([w * raw(row, mean, cov) for row in ROWS])
                if 0 < j <= N:
                    mean[j - 1] -= delta
                elif j > N:
                    cov[a][b] -= delta
                    if a != b:
                        cov[b][a] -= delta
            col = ci * STRIDE + j
            for i, (f1, fm1, f2, fm2) in enumerate(zip(*evaluations)):
                derivative = ((8 * (f1 - fm1) - (f2 - fm2)) * inv12) % PRIME
                if matrix[i][col] != derivative:
                    raise ArithmeticError(f"derivative mismatch at {(i, col)}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--duplicate", action="store_true")
    p.add_argument("matrix", help="output path for the generated residue matrix")
    args = p.parse_args()
    data = components(args.duplicate)
    matrix = jacobian(data)
    check_all_columns(matrix, data)
    if args.duplicate and any(r[STRIDE:2*STRIDE] != r[2*STRIDE:] for r in matrix):
        raise ArithmeticError("duplicated component blocks differ")
    digest = hashlib.sha256()
    with open(args.matrix, "wb") as stream:
        for row in ([len(ROWS), len(data) * STRIDE, PRIME], *matrix):
            line = (" ".join(map(str, row)) + "\n").encode("ascii")
            stream.write(line)
            digest.update(line)
    print(f"seed {SEED:#x}, dimensions {len(ROWS)} x {len(data)*STRIDE}, "
          f"checked {len(ROWS)*len(data)*STRIDE} partials, sum of weights "
          f"{sum(x[0] for x in data)}, duplicate {args.duplicate}, "
          f"sha256 {digest.hexdigest()}", file=sys.stderr)


if __name__ == "__main__":
    main()
