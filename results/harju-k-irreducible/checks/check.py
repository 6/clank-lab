"""Exact finite inputs to Harju.main_of_inputs. Python 3."""
import re
import sys
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

square = re.compile(r"(.+)\1").search
exceptions = [(1, 4), (1, 5), (1, 7), (1, 12), (2, 6), (4, 8), (4, 9)]


def require(condition, reason):
    if not condition:
        sys.exit(reason)


def records(path):
    for line in Path(path).read_text(encoding="ascii").splitlines():
        yield line.split()


def test(code):
    for a, b in permutations(range(len(code)), 2):
        require(code[a] not in code[b], "factor")
    for length in range(4):
        for x in product(code, repeat=length):
            if all(a != b for a, b in zip(x, x[1:])):
                require(not square("".join(x)), "square")


def safe(k, w):
    return all(square(w[:i] + w[i+k:]) for i in range(1, len(w) - k))


@lru_cache(None)
def pairs(k, f, g):
    for a, b in permutations(range(3), 2):
        require(safe(k, f[a] + g[b]), "deletion")


def verify(codes, routes):
    bases = {}
    lengths = {}
    tails = set()
    for row, (tag, value, *images) in enumerate(records(codes)):
        k = int(value)
        f = tuple(images)
        require(all(re.fullmatch("[012]+", w) for w in f), "alphabet")
        if tag == "base":
            size = lengths.setdefault(k, len(f[0]))
            require(k < size <= max(34, k+1) and list(map(len, f)) == [size]*3, "size")
            test(f)
            pairs(k, f, f)
            bases[row] = (k, f)
        else:
            require(tag == "tail" and k not in tails, "tail")
            tails.add(k)
            require(list(map(len, f)) == [24]*3 + [24+k] + [24]*3, "spacer")
            test(f)
            for a, b in permutations(f[:3], 2):
                for j in range(1, 25):
                    require(square(a[:j] + b[j-1:]), "shift")
    require(tails == set(range(24)), "tails")
    require(lengths.keys() == set(range(1, 47)), "bases")

    trims, words = set(), set()
    for tag, *values in records(routes):
        k, d, row, *args = map(int, values)
        key, f = bases[row]
        require(k == key, "wrong base")
        size = lengths[k]
        if tag == "trim":
            p, q = args
            require(1 <= p <= size and 1 <= q <= size and (p+q) % size == d, "trim")
            pairs(k, tuple(w[-p:] for w in f), f)
            pairs(k, f, tuple(w[:q] for w in f))
            require((k, d) not in trims, "duplicate")
            trims.add((k, d))
        else:
            a, b, start = args
            require(tag == "word" and 0 <= a < 3 and 0 <= b < 3 and a != b, "letters")
            require(start >= 0 and d > 0, "offset")
            w = (f[a] + f[b] + f[a])[start:start+d]
            require(len(w) == d and not square(w) and safe(k, w), "short")
            require((k, d) not in words, "duplicate")
            words.add((k, d))
    require(trims == {(k, d) for k, s in lengths.items() for d in range(s)}, "residues")
    require(words == {(k, n) for k, s in lengths.items()
                      for n in range(k+2, 2*s+1)} - set(exceptions), "lengths")

    counts = []
    for k, n in exceptions:
        count = 0
        for letters in product("012", repeat=n):
            w = "".join(letters)
            if not square(w):
                count += 1
                require(not safe(k, w), "unexpected witness")
        counts.append(count)
    print(f"base={len(bases)} residues={len(trims)} short={len(words)} rows={len(tails)}"
          f" missing={len(counts)} leaves=" + ",".join(map(str, counts)))


if __name__ == "__main__":
    verify(*sys.argv[1:])
