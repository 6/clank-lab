#!/usr/bin/env python3
"""Independent strict positive-hint RUP (LRAT) and RUP (DRAT) checker.

Checks each LRAT proof (positive RUP hints only; negative RAT hints rejected)
and each DRAT proof (direct reverse unit propagation against the exact CNF),
with optional SHA-256 verification of the CNF against a pinned manifest.
Imports neither the CNF generator, witness, nor any external SAT tool.
"""
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import sys


def verify_cnf_digest(formula_path, expected_sha256=None, manifest_path=None):
    path = Path(formula_path)
    if manifest_path is not None:
        manifest = json.loads(Path(manifest_path).read_text())
        if path.name not in manifest:
            raise ValueError(f"CNF {path.name} missing from hash manifest")
        manifest_digest = manifest[path.name]
        if expected_sha256 is not None and expected_sha256 != manifest_digest:
            raise ValueError(f"conflicting expected SHA-256 digests for {path.name}")
        expected_sha256 = manifest_digest
    if expected_sha256 is not None:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected_sha256:
            raise ValueError(
                f"CNF SHA-256 mismatch for {path.name}: got {actual}, expected {expected_sha256}"
            )
        return actual
    return None


def parse_dimacs(formula_path):
    lines = Path(formula_path).read_text().splitlines()
    if not lines:
        raise ValueError("empty DIMACS file")
    header = lines.pop(0).split()
    if len(header) != 4 or header[:2] != ["p", "cnf"]:
        raise ValueError("invalid DIMACS header")
    nv, nc = map(int, header[2:])
    db = {}
    for idx, line in enumerate(lines, 1):
        row = list(map(int, line.split()))
        if not row or row[-1] != 0 or any(not 1 <= abs(x) <= nv for x in row[:-1]):
            raise ValueError(f"invalid input clause at line {idx}")
        db[idx] = set(row[:-1])
    if nv < 1 or len(db) != nc or nc < 1:
        raise ValueError("invalid input clause count")
    return nv, nc, db


def verify_lrat(formula_path, proof_path, expected_sha256=None, manifest_path=None):
    verify_cnf_digest(formula_path, expected_sha256=expected_sha256, manifest_path=manifest_path)
    nv, nc, db = parse_dimacs(formula_path)

    last_id = nc
    additions = 0
    derived_empty = False
    for line in Path(proof_path).read_text().splitlines():
        if not line.strip():
            continue
        if derived_empty:
            raise ValueError("trailing proof lines after empty clause")
        toks = line.split()
        cid = int(toks.pop(0))
        if toks[0] == "d":
            ids = list(map(int, toks[1:]))
            if cid < last_id or ids[-1:] != [0] or 0 in ids[:-1]:
                raise ValueError("malformed deletion step")
            for did in ids[:-1]:
                if did not in db:
                    raise ValueError(f"deletion of missing clause {did}")
                del db[did]
            continue
        row = list(map(int, toks))
        z = row.index(0)
        clause = set(row[:z])
        hints = row[z + 1:-1]
        if cid <= last_id or row[-1] != 0 or not hints or any(h <= 0 for h in hints):
            raise ValueError(f"invalid RUP step or RAT hint at {cid}")
        if len(clause) != z or any(not 1 <= abs(x) <= nv or -x in clause for x in clause):
            raise ValueError(f"invalid literals in lemma {cid}")
        asgn = {abs(x): (x < 0) for x in clause}
        conflict = False
        for pos, h in enumerate(hints):
            if h not in db:
                raise ValueError(f"hint {h} missing at step {cid}")
            open_lits = []
            for lit in db[h]:
                val = asgn.get(abs(lit))
                if val is None:
                    open_lits.append(lit)
                elif val == (lit > 0):
                    raise ValueError(f"hint {h} already satisfied at step {cid}")
            if len(open_lits) > 1:
                raise ValueError(f"hint {h} not unit at step {cid}")
            if not open_lits:
                if pos != len(hints) - 1:
                    raise ValueError(f"unused hints after conflict at step {cid}")
                conflict = True
                break
            lit = open_lits[0]
            asgn[abs(lit)] = (lit > 0)
        if not conflict:
            raise ValueError(f"no conflict derived at step {cid}")
        db[cid] = clause
        last_id = cid
        additions += 1
        derived_empty = (len(clause) == 0)

    if not derived_empty:
        raise ValueError("proof ended without empty clause")
    return additions


def verify_drat(formula_path, proof_path, expected_sha256=None, manifest_path=None):
    verify_cnf_digest(formula_path, expected_sha256=expected_sha256, manifest_path=manifest_path)
    nv, _nc, db = parse_dimacs(formula_path)

    clauses = []
    occ = defaultdict(list)
    by_clause = defaultdict(list)
    unit_or_empty = set()

    def add_clause(clause_set):
        ci = len(clauses)
        key = frozenset(clause_set)
        clauses.append(key)
        by_clause[key].append(ci)
        for lit in key:
            occ[lit].append(ci)
        if len(key) <= 1:
            unit_or_empty.add(ci)

    for idx in range(1, len(db) + 1):
        add_clause(db[idx])

    def is_rup(clause_set):
        asgn = {}
        queue = deque()

        def assign_true(lit):
            var = abs(lit)
            val = lit > 0
            prev = asgn.get(var)
            if prev is not None:
                return prev != val
            asgn[var] = val
            queue.append(lit)
            return False

        for lit in clause_set:
            if assign_true(-lit):
                return True

        for ci in unit_or_empty:
            c = clauses[ci]
            if c is None:
                continue
            if not c:
                return True
            if assign_true(next(iter(c))):
                return True

        while queue:
            true_lit = queue.popleft()
            for ci in occ.get(-true_lit, ()):
                c = clauses[ci]
                if c is None:
                    continue
                satisfied = False
                unassigned = None
                unassigned_count = 0
                for lit in c:
                    val = asgn.get(abs(lit))
                    if val is None:
                        unassigned = lit
                        unassigned_count += 1
                        if unassigned_count > 1:
                            break
                    elif val == (lit > 0):
                        satisfied = True
                        break
                if satisfied or unassigned_count > 1:
                    continue
                if unassigned_count == 0:
                    return True
                if assign_true(unassigned):
                    return True
        return False

    additions = 0
    derived_empty = False
    for line in Path(proof_path).read_text().splitlines():
        if not line.strip():
            continue
        if derived_empty:
            raise ValueError("trailing proof lines after empty clause")
        toks = line.split()
        if toks[0] == "d":
            row = list(map(int, toks[1:]))
            if not row or row[-1] != 0 or 0 in row[:-1]:
                raise ValueError("malformed DRAT deletion step")
            lits = row[:-1]
            if any(not 1 <= abs(x) <= nv for x in lits):
                raise ValueError("invalid literals in DRAT deletion")
            key = frozenset(lits)
            idxs = by_clause.get(key)
            if not idxs:
                raise ValueError(f"DRAT deletion of missing clause {lits}")
            ci = idxs.pop()
            clauses[ci] = None
            unit_or_empty.discard(ci)
            continue
        row = list(map(int, toks))
        if not row or row[-1] != 0 or 0 in row[:-1]:
            raise ValueError(f"malformed DRAT clause at step {additions + 1}")
        lits = row[:-1]
        clause = frozenset(lits)
        if len(clause) != len(lits) or any(not 1 <= abs(x) <= nv or -x in clause for x in clause):
            raise ValueError(f"invalid literals in DRAT step {additions + 1}")
        if not is_rup(clause):
            raise ValueError(f"DRAT step {additions + 1} is not RUP (no conflict derived)")
        add_clause(clause)
        additions += 1
        derived_empty = (len(clause) == 0)

    if not derived_empty:
        raise ValueError("proof ended without empty clause")
    return additions


def main(argv):
    drat_mode = False
    manifest_path = None
    expected_sha256 = None
    positional = []
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--drat":
            drat_mode = True
            i += 1
        elif arg == "--manifest":
            if i + 1 >= len(argv):
                raise ValueError("--manifest requires a path")
            manifest_path = argv[i + 1]
            i += 2
        elif arg == "--sha256":
            if i + 1 >= len(argv):
                raise ValueError("--sha256 requires a digest")
            expected_sha256 = argv[i + 1]
            i += 2
        elif arg.startswith("-"):
            raise ValueError(f"unknown option {arg}")
        else:
            positional.append(arg)
            i += 1
    if len(positional) != 2:
        raise ValueError("usage: check_lrup.py [--drat] [--manifest FILE] [--sha256 HEX] FORMULA PROOF")
    formula_path, proof_path = positional
    if drat_mode:
        n = verify_drat(formula_path, proof_path, expected_sha256=expected_sha256, manifest_path=manifest_path)
        print(f"PASS DRAT {Path(proof_path).name}: {n} checked RUP lemmas including empty clause")
    else:
        n = verify_lrat(formula_path, proof_path, expected_sha256=expected_sha256, manifest_path=manifest_path)
        print(f"PASS LRUP {Path(proof_path).name}: {n} checked RUP lemmas including empty clause")


if __name__ == "__main__":
    mode = "DRAT" if "--drat" in sys.argv[1:] else "LRUP"
    try:
        main(sys.argv[1:])
    except (ValueError, IndexError, TypeError, OSError, KeyError) as exc:
        print(f"FAIL {mode}: {exc}", file=sys.stderr)
        sys.exit(1)
