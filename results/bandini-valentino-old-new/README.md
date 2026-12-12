# Drinfeld cusp forms at prime level split into oldforms and newforms

[![Checks](https://github.com/6/clank-lab/actions/workflows/bandini-valentino-old-new.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/bandini-valentino-old-new.yml)

[Drinfeld modular forms](https://en.wikipedia.org/wiki/Drinfeld_modular_form) are analogues of classical modular forms over function fields. Andrea Bandini and Maria Valentino asked whether a cusp form can be split uniquely into an old part coming from lower level and a new part determined by trace conditions. We prove this for every prime level, including their original level $t$. [The prime-level criterion](https://doi.org/10.1016/j.jnt.2020.03.011)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123585](https://doi.org/10.5281/zenodo.25123585)

## Abstract

We prove the oldform and newform decomposition conjectured by Bandini and Valentino for Drinfeld cusp forms at every prime level over $`\mathbb{F}_q[t]`$, in every weight and type. Their trace criterion reduces the decomposition to ruling out exceptional Hecke eigenvalues. We exclude those eigenvalues by bounding the infinity degree of the full-level Hecke operator on tree cochains. With the Hecke normalization of de Vries, every eigenvalue $\lambda$ at a prime of degree $d$ satisfies $`2\deg_\infty\lambda\le d(k-2)-(q-1)`$ in weight $k$, for every eigenvalue multiplicity. The argument applies in characteristic two. Lean checks the cochain estimate and the exclusion of the exceptional Hecke eigenvalues.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). Allow a few minutes to fetch the dependencies and compile the proof.

```bash
cd lean
lake exe cache get
sh check.sh
```

The check builds the cochain proof and verifies the statements and axiom dependencies of its five main theorems. [Lean guide](lean/README.md)

## Credits

Andrea Bandini and Maria Valentino defined the old and new spaces and gave the prime-level trace criterion used in the proof. The passage from cusp forms to cochains uses Jeremy Teitelbaum's residue theorem and Jean-Pierre Serre's description of the lattice tree and its quotient. [Trace criterion](https://doi.org/10.1016/j.jnt.2020.03.011) · [Teitelbaum](https://doi.org/10.1090/S0894-0347-1991-1099281-6) · [Serre](https://doi.org/10.1007/978-3-642-61856-7)

Sjoerd de Vries proved the decomposition under an eigenvalue multiplicity condition and proved the strong Ramanujan upper bound for power traces at every prime. Tarun Dalal, Narasimha Kumar and David Niedbala Giraudin proved earlier cases of the decomposition. The formal proof uses the Lean and Mathlib communities' software and libraries. [Further credits](checks/README.md) · [Mathlib](https://leanprover-community.github.io/)

License: Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamBandiniValentinoOldNew2026,
  author = {Graham, Peter},
  title = {{Drinfeld cusp forms at prime level split into oldforms and newforms}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/bandini-valentino-old-new-v1/results/bandini-valentino-old-new}},
  doi          = {10.5281/zenodo.25123585}
}
```
