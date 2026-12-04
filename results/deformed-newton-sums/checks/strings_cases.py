# Python 3.9 or later. All imports belong to the standard library.
"""Finite steps of Lemma 25 (Appendix G): three strings of length one and two of length three.

N = 9 entries, string length m = 3, two strings.  For a partition lam of 9 write ct(lam) for its
content sum and n(lam) = sum (i-1) lam_i.  The program

1. lists the partitions lam of 9 with 3 d = 36 - ct(lam) for some d > 0, d >= n(lam),
   lam dominating (3,3,1,1,1), and the weight of the reverse row-filled tableau equal to the
   diagonal weight of some monomial of degree d (Lemma 24 of the paper, on the first
   discrepancy); the list must be the six cases (3,(8,1)), (7,(6,3)), (8,(5,4)),
   (10,(5,2,2)), (11,(4,3,2)), (12,(3,3,3));
2. for each case except degree 10 finds a reverse standard tableau T and, for every monomial
   whose diagonal weight is that of T, two disjoint increasing triples such that every other
   monomial with the same restriction to the corresponding string component is strictly higher
   in the triangular order of Lemma 24 (a certificate);
3. checks that in degree 10 exactly one monomial has the weight of the reverse row-filled
   tableau of (5,2,2);
4. runs two controls that must fail: breaking rank ties by decreasing index changes the list
   of cases, and the certificate search for (5,2,2) in degree 10 finds no certificate (the
   ideal really contains a copy of (5,2,2) there).

Exit status 0 when every check passes and both controls fail as required, 1 otherwise.
Usage: python3 checks/strings_cases.py   (about half a minute)
"""
import itertools
import sys

N, M = 9, 3
HOOK = (3, 3, 1, 1, 1)
EXPECTED = [(3, (8, 1)), (7, (6, 3)), (8, (5, 4)), (10, (5, 2, 2)), (11, (4, 3, 2)), (12, (3, 3, 3))]


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield ()
        return
    for first in range(min(n, largest), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for rest in compositions(n - first, k - 1):
            yield (first,) + rest


def content_sum(lam):
    return sum(j - i for i, row in enumerate(lam) for j in range(row))


def n_of(lam):
    return sum(i * row for i, row in enumerate(lam))


def partial_sums(seq, length):
    out, total = [], 0
    for i in range(length):
        total += seq[i] if i < len(seq) else 0
        out.append(total)
    return out


def dominates(a, b):
    """Dominance a >= b for partitions of the same size."""
    pa, pb = partial_sums(a, N), partial_sums(b, N)
    return all(x >= y for x, y in zip(pa, pb))


def below(a, b):
    """a is strictly below b in the order of the triangularity: the sorted rearrangement of a is
    strictly dominated by that of b, or they agree and a is strictly dominated by b as a
    composition (partial sums)."""
    sa, sb = sorted(a, reverse=True), sorted(b, reverse=True)
    if sa != sb:
        return dominates(sb, sa)
    return a != b and all(x <= y for x, y in zip(partial_sums(a, N), partial_sums(b, N)))


def diagonal_weight(alpha, descending_ties=False):
    """Exponent vector of v on the diagonal of the Cherednik operators at x^alpha:
    N - r_alpha(i) - m alpha_i, ranks breaking ties by increasing index."""
    order = sorted(range(N), key=lambda i: (-alpha[i], -i if descending_ties else i))
    rank = [0] * N
    for position, i in enumerate(order):
        rank[i] = position + 1
    return tuple(N - rank[i] - M * alpha[i] for i in range(N))


def weights_in_degree(d, descending_ties=False):
    table = {}
    for alpha in compositions(d, N):
        table.setdefault(diagonal_weight(alpha, descending_ties), []).append(alpha)
    return table


def reverse_tableau_weights(lam):
    """For each standard tableau, the vector whose i-th entry is the content of the box holding
    N + 1 - i: the joint eigenvalue exponents of the reverse Murphy operators."""
    out, shape, content = [], [0] * len(lam), {}

    def grow(k):
        if k > N:
            out.append(tuple(content[N + 1 - i] for i in range(1, N + 1)))
            return
        for row in range(len(lam)):
            if shape[row] < lam[row] and (row == 0 or shape[row - 1] > shape[row]):
                content[k] = shape[row] - row
                shape[row] += 1
                grow(k + 1)
                shape[row] -= 1
    grow(1)
    return out


def row_filled_weight(lam):
    contents = [j - i for i, row in enumerate(lam) for j in range(row)]
    return tuple(reversed(contents))


def colliders(alpha, triples):
    """Monomials of the same degree with the same restriction to the component on which the
    entries indexed by each triple form a string."""
    inside = {i for triple in triples for i in triple}
    outside = [i for i in range(N) if i not in inside]
    for beta in compositions(sum(alpha), N):
        if beta != alpha and all(beta[i] == alpha[i] for i in outside) and all(
                sum(beta[i] for i in t) == sum(alpha[i] for i in t) for t in triples):
            yield beta


def certificate(alpha):
    """Two disjoint increasing triples for which every collider is strictly higher than alpha."""
    for first in itertools.combinations(range(N), 3):
        rest = [i for i in range(N) if i not in first]
        for second in itertools.combinations(rest, 3):
            if second < first:
                continue
            if all(below(alpha, beta) for beta in colliders(alpha, (first, second))):
                return first, second
    return None


def case_list(descending_ties=False):
    cases = []
    for lam in partitions(N):
        numerator = N * (N - 1) // 2 - content_sum(lam)
        if numerator <= 0 or numerator % M:
            continue
        d = numerator // M
        if d < n_of(lam) or not dominates(lam, HOOK):
            continue
        if weights_in_degree(d, descending_ties).get(row_filled_weight(lam)):
            cases.append((d, lam))
    return sorted(cases)


def certify(d, lam, tableaux):
    table = weights_in_degree(d)
    for weight in tableaux:
        candidates = table.get(weight, [])
        if not candidates:
            return weight, []
        found = [certificate(alpha) for alpha in candidates]
        if all(found):
            return weight, list(zip(candidates, found))
    return None


def one_based(triples):
    return [tuple(i + 1 for i in t) for t in triples]


def main():
    ok = True
    cases = case_list()
    print("cases (degree, partition):", cases)
    ok &= cases == EXPECTED
    for d, lam in cases:
        if d == 10:
            count = len(weights_in_degree(d).get(row_filled_weight(lam), []))
            print(f"degree 10 {lam}: {count} monomial with the row-filled weight")
            ok &= count == 1
            continue
        result = certify(d, lam, reverse_tableau_weights(lam))
        if result is None:
            print(f"degree {d} {lam}: NO CERTIFICATE")
            ok = False
            continue
        weight, certs = result
        print(f"degree {d} {lam}: tableau weight {weight}")
        for alpha, triples in certs:
            print(f"    monomial {alpha}, strings on {one_based(triples)}")
    # Controls that must fail.
    altered = case_list(descending_ties=True)
    control_ties = altered != EXPECTED
    print("control, ties broken by decreasing index:", altered,
          "(differs, as required)" if control_ties else "(UNCHANGED)")
    lam = (5, 2, 2)
    control_ten = certify(10, lam, [row_filled_weight(lam)]) is None
    print("control, certificate for (5,2,2) in degree 10:",
          "none found, as required" if control_ten else "FOUND")
    ok &= control_ties and control_ten
    print("all checks passed" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
