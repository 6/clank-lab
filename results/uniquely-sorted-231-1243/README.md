# Uniquely sorted permutations avoiding 231 and 1243

[![Checks](https://github.com/6/clank-lab/actions/workflows/uniquely-sorted-231-1243.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uniquely-sorted-231-1243.yml)

West’s [stack-sorting map](https://en.wikipedia.org/wiki/Stack-sortable_permutation) reads an ordering of distinct numbers through a single stack. A permutation is uniquely sorted when exactly one ordering gives it as output. In 2019 Colin Defant conjectured the number of uniquely sorted permutations that avoid the [classical patterns](https://en.wikipedia.org/wiki/Permutation_pattern) 231 and 1243. We prove Defant’s formula at every odd length by combining Michael Albert’s decomposition for the two patterns with Davide Colleluori’s forest reading for 231-avoiding permutations. [Defant’s paper](https://doi.org/10.1016/j.jcta.2020.105250)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123176](https://doi.org/10.5281/zenodo.25123176)

## Abstract

We prove that exactly $\binom{2k-1}{k}$ permutations of length $2k+1$ avoid 231 and 1243 and have one preimage under West's stack-sorting map, for every $k\geq1$. The count is one at length one and zero at positive even lengths. Defant conjectured the odd-length formula, and Mularczyk listed it as open after settling nine related enumerations. Colleluori's forest reading identifies permutations with one preimage by a condition called height one. We refine Albert's maximum-entry decomposition by recording forest height. An auxiliary class avoiding 231 and 132 then gives the height-one count. Lean checks the cardinality theorem.

This work has not yet been reviewed by experts. The proof, Lean formalization, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). From this folder run:

```sh
cd lean
lake exe cache get Defant231 $(awk '/^import Mathlib/{print $2}' Defant1243/*.lean | sort -u)
lake build
```

Allow several minutes for a first build with internet access. The [challenge](lean/Challenge.lean) displays the statement, and Lean builds it with the proof, sample checks and the axiom audit.

## Credits

[Colin Defant](https://doi.org/10.1016/j.jcta.2020.105250) posed the enumeration, with computations by Niven Achenjang and William Kuszmaul credited in that paper. [Hanna Mularczyk](https://doi.org/10.46298/dmtcs.6494) proved nine neighboring conjectures using lattice paths and listed this count among the remaining questions. [Michael H. Albert](https://doi.org/10.1017/CBO9780511902499.008) supplied the ordinary avoidance decomposition. [Davide Colleluori](https://doi.org/10.5281/zenodo.24625539) supplied the unrestricted 231 forest criterion and height rule that the Lean proof imports.

The new step retains the forest height in Albert’s split and extracts the height-one series, with a Catalan power series calculation in the formal proof. Lean and Mathlib provide the formal language, kernel and algebraic library. [Further credits](checks/README.md) describe the other results used in the argument.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUniquelySorted23112432026,
  author = {Graham, Peter},
  title = {{Uniquely sorted permutations avoiding 231 and 1243}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uniquely-sorted-231-1243-v1/results/uniquely-sorted-231-1243}},
  doi          = {10.5281/zenodo.25123176}
}
```
