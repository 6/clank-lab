# Exhaustive check

Run `python3 checks/exhaustive.py` from the result directory. For each size from one through nine the checker runs West’s map on every input permutation and counts their outputs. It uses explicit forbidden subsequences to select the 231- and 4321-avoiding outputs with one preimage. It compares that set with the forest reading and independently tabulates every height for each decreasing-subsequence bound from one through three. It also checks Defant’s solved 231/321 neighbor, whose count is one per odd length, and compares the height-one recurrence with A056010 through length 51. [Defant, Theorem 10.1](https://doi.org/10.1016/j.jcta.2020.105250)

The full Lean proof and its axiom audit run with plain `lake build` in [the Lean project](../lean/Challenge.lean). The computation above only uses Python’s standard library.
