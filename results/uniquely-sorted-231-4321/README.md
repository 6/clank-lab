# Uniquely sorted permutations avoiding 231 and 4321

[![Checks](https://github.com/6/clank-lab/actions/workflows/uniquely-sorted-231-4321.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uniquely-sorted-231-4321.yml)

West’s stack-sorting map reads an ordering of distinct numbers through one stack. An output permutation is uniquely sorted when exactly one input order produces it. Colin Defant conjectured that the number of uniquely sorted permutations of length $2k+1$ that avoid the classical patterns 231 and 4321 is term $k$ of OEIS A056010, for every $k\geq0$. We prove the conjecture. The counts start $1,1,3,8,23$. [Defant’s paper](https://doi.org/10.1016/j.jcta.2020.105250) · [OEIS A056010](https://oeis.org/A056010)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123390](https://doi.org/10.5281/zenodo.25123390)

## Abstract

We prove Defant's conjecture that the number of permutations of length $2k+1$ avoiding 231 and 4321 and having one preimage under West's stack-sorting map equals term $k$ of OEIS A056010, for every $k\geq0$. The counts start $1,1,3,8,23$. Colleluori's forest reading recognizes a single preimage by a condition called height one. We split a permutation at its maximum while tracking the longest decreasing subsequence and the forest height. Extracting height one at decreasing bound three gives the sequence. Lean checks the cardinality theorem.

This work has not yet been reviewed by experts. The proof, Lean formalization, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). Run these commands from this directory.

```sh
python3 checks/exhaustive.py
cd lean
lake exe cache get Defant231 $(awk '/^import Mathlib/{print $2}' Defant4321/*.lean | sort -u)
lake build
```

The [Lean challenge](lean/Challenge.lean) displays the endpoint. The Python checker independently computes every West preimage through length nine. [Checker details](checks/README.md)

## Credits

Colin Defant posed the enumeration and credits Niven Achenjang and William Kuszmaul for computations. Hanna Mularczyk proved nine neighboring conjectures and listed this row as open. Michael H. Albert gives the ordinary maximum decomposition for 231-avoiders. Davide Colleluori proved the unrestricted forest criterion and maximum-split height rule used in the Lean proof. [Defant](https://doi.org/10.1016/j.jcta.2020.105250) · [Mularczyk](https://doi.org/10.46298/dmtcs.6494) · [Albert](https://doi.org/10.1017/CBO9780511902499.008) · [Colleluori](https://doi.org/10.5281/zenodo.24625539)

Michael Somos contributed A056010 to the OEIS. The entry records the algebraic equation and coefficient recurrence. Haobo Ma and Wenlin Zhang obtained the equation from A025262 in v3, §3.2, Corollary 4. Our contribution is the enumeration of the singleton West fibers by the bounded decreasing-subsequence and height recurrence. Lean and Mathlib provide the proof checker and algebraic library. [OEIS A056010](https://oeis.org/A056010) · [Ma and Zhang, v3](https://doi.org/10.5281/zenodo.24487651)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUniquelySorted23143212026,
  author = {Graham, Peter},
  title = {{Uniquely sorted permutations avoiding 231 and 4321}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uniquely-sorted-231-4321-v1/results/uniquely-sorted-231-4321}},
  doi          = {10.5281/zenodo.25123390}
}
```
