#!/usr/bin/env python3
"""Planted-corruption negative tests against BOTH frozen checkers.

Each corruption must cause BOTH check_bruteforce.py and the compiled check_cpp
binary to exit nonzero with a clear rejection reason.
"""

import copy
import json
import os
import subprocess
import sys
import tempfile


def run_checker(cmd):
    proc = subprocess.run(cmd, capture_output=True, text=True)
    msg = (proc.stderr.strip() or proc.stdout.strip()).splitlines()[-1] if (proc.stderr.strip() or proc.stdout.strip()) else ""
    return proc.returncode, msg


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert.json")
    py_checker = os.path.join(here, "check_bruteforce.py")
    cpp_bin = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "check_cpp")

    with open(cert_path) as f:
        base = json.load(f)

    corruptions = []

    # Corruption 1: mutate leaf vector a in min_order_n11_r6
    c1 = copy.deepcopy(base)
    c1["strict_counterexamples"]["min_order_n11_r6"]["a"] = [1, 2, 1, 1, 2]
    corruptions.append(("wrong_leaf_vector_a", c1))

    # Corruption 2: shift r from 5 to 4 in min_r5_T2_n12 (where conjecture holds)
    c2 = copy.deepcopy(base)
    c2["strict_counterexamples"]["min_r5_T2_n12"]["r"] = 4
    corruptions.append(("off_by_one_r_to_4", c2))

    # Corruption 3: swap star counts of v1 and v4 in two_reading_ht_n31_r6
    c3 = copy.deepcopy(base)
    e3 = c3["strict_counterexamples"]["two_reading_ht_n31_r6"]
    e3["leaf_star_sizes"]["1"], e3["leaf_star_sizes"]["4"] = (
        e3["leaf_star_sizes"]["4"],
        e3["leaf_star_sizes"]["1"],
    )
    corruptions.append(("swapped_star_sizes_n31", c3))

    # Corruption 4: fully internally-consistent non-counterexample (r=4 on T_2=[2,0,1,2,2])
    # placed in strict_counterexamples so ONLY the strict counterexample check catches it!
    c4 = copy.deepcopy(base)
    c4["strict_counterexamples"]["min_r5_T2_n12"] = {
        "a": [2, 0, 1, 2, 2],
        "k": 5,
        "n": 12,
        "r": 4,
        "spine_degrees": [3, 2, 3, 4, 3],
        "Delta": 4,
        "max_pendant_leaves": 2,
        "alpha": 8,
        "mu": 5,
        "in_ht_range": False,
        "leaf_star_sizes": {"0": 68, "2": 65, "3": 70, "4": 66},
        "spine_star_sizes": {"0": 24, "1": 55, "2": 34, "3": 23, "4": 31},
        "max_star_size": 70,
        "max_star_at_Delta_leaf": 70,
        "max_star_at_Delta_closed_nbr": 70,
        "max_star_at_max_leaves_leaf": 70,
        "winning_spine_neighbors": [3],
        "winning_neighbor_degrees": [4],
        "winning_neighbor_leaves": [2],
        "refutes_existential_degree": False,
        "refutes_existential_leaves": False,
    }
    corruptions.append(("consistent_non_counterexample_r4", c4))

    with tempfile.TemporaryDirectory() as td:
        for cname, data in corruptions:
            cpath = os.path.join(td, f"{cname}.json")
            with open(cpath, "w") as f:
                json.dump(data, f, indent=2)
            rc_py, msg_py = run_checker([sys.executable, py_checker, cpath])
            rc_cpp, msg_cpp = run_checker([cpp_bin, cpath])
            if rc_py == 0 or rc_cpp == 0:
                print(f"FAIL corruption {cname}: expected nonzero exit from both, got py={rc_py}, cpp={rc_cpp}", file=sys.stderr)
                sys.exit(1)
            print(f"REJECTED {cname}: py(rc={rc_py})={msg_py} | cpp(rc={rc_cpp})={msg_cpp}")

    print(f"PASS test_corruptions.py: all {len(corruptions)} planted corruptions rejected by both checkers.")


if __name__ == "__main__":
    main()
