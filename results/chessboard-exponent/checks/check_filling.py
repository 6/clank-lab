"""Check the labelled square boundary from an orbit-compressed chain on 7 by 8."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path


def oriented(face):
    inversions = sum(a[0] > b[0] for i, a in enumerate(face) for b in face[i + 1:])
    return tuple(sorted(face)), (-1 if inversions % 2 else 1)


def square_chain(lines):
    chain, seen = Counter(), set()
    for line in lines:
        fields = line.split()
        if len(fields) != 2:
            raise ValueError("expected one rook word and one coefficient")
        word, coeff_text = fields
        if len(word) != 7 or any(c not in "012345678" for c in word):
            raise ValueError("invalid rook word")
        if word in seen or coeff_text not in set("12345678"):
            raise ValueError("duplicate term or invalid coefficient")
        seen.add(word)
        face = [(r, int(c) - 1) for r, c in enumerate(word) if c != "0"]
        if len(face) != 6 or len({c for _, c in face}) != 6:
            raise ValueError("term is not a six-rook matching")
        for flips in product((0, 1), repeat=5):
            image = []
            for r, c in face:
                new_r = r ^ flips[r // 2] if r < 4 else r
                new_c = c ^ flips[2 + c // 2] if c < 6 else c
                image.append((new_r, new_c))
            ordered, orientation = oriented(image)
            coeff = orientation * int(coeff_text) * (-1)**sum(flips)
            # The seventh rook lies below all six old ones. The last
            # difference is (row 7, col 8) minus (row 8, col 8), zero based.
            chain[ordered + ((7, 8),)] += coeff
            chain[ordered + ((8, 8),)] -= coeff
    if not seen:
        raise ValueError("empty certificate")
    return chain, len(seen)


def square_cycle():
    # Form the product from six disjoint two-rook differences, maintaining
    # the wedge orientation independently of the search's orbit indexing.
    pairs = [((0, 6), (1, 6)), ((2, 7), (3, 7)), ((4, 0), (4, 1)),
             ((5, 2), (5, 3)), ((6, 4), (6, 5)), ((7, 8), (8, 8))]
    z = Counter()
    for choices in product((0, 1), repeat=len(pairs)):
        term, sign = oriented([pair[i] for pair, i in zip(pairs, choices)])
        z[term] += sign * (-1)**sum(choices)
    if len(z) != 64:
        raise ValueError("square generator must have 64 terms")
    return z


def boundary(chain):
    result = Counter()
    for face, coefficient in chain.items():
        if not coefficient:
            continue
        for i in range(len(face)):
            result[face[:i] + face[i+1:]] += (-1)**i * coefficient
    return result


def run(path):
    chain, terms = square_chain(path.read_text(encoding="ascii").splitlines())
    z = square_cycle()
    if any(boundary(z).values()):
        raise ValueError("proposed square generator is not a cycle")
    residual = boundary(chain)
    residual.subtract({face: 3 * coeff for face, coeff in z.items()})
    wrong = sum(value % 9 != 0 for value in residual.values())
    if wrong:
        raise ValueError(f"boundary differs from 3z modulo 9 at {wrong} labelled faces")
    ninth = {face: value // 9 for face, value in residual.items() if value}
    if any(boundary(ninth).values()):
        raise ValueError("integer residual divided by nine is not a cycle")
    print(f"PASS {terms} orbit terms, {sum(c % 9 != 0 for c in chain.values())} "
          f"square-chain faces nonzero modulo 9, {len(z)} generator faces, {wrong} mismatches, "
          f"{len(ninth)} faces in the integral residual cycle")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    try:
        run(parser.parse_args().certificate)
    except (OSError, ValueError) as error:
        parser.exit(1, f"REJECT: {error}\n")
