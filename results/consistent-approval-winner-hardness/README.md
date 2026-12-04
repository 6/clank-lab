# Finding a winning approval committee is NP-hard under consistency and two-party agreement

[![Checks](https://github.com/6/clank-lab/actions/workflows/consistent-approval-winner-hardness.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/consistent-approval-winner-hardness.yml)

In [approval voting](https://en.wikipedia.org/wiki/Approval_voting), each voter marks any number of candidates for a committee. Lackner and Skowron asked whether a rule can be fast, agree with D’Hondt on party elections, and keep exactly the common winners when two electorates with a shared winner are combined. We show that even a requirement on two parties makes finding one winner NP-hard. The proof needs every committee with the prescribed seat counts to win. The question remains open if the rule need only produce those seat counts or can break ties among the committees.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24810764](https://doi.org/10.5281/zenodo.24810764)

## Abstract

Finding a winning committee is NP-hard for every consistent approval-based committee rule that satisfies two-party agreement. This condition concerns elections with as many voters as seats, at least two seats, and two parties each fielding enough candidates to fill all seats. If one voter approves the first party and all other voters approve the second, the winning committees are exactly those with one member from the first party. The rule need not be anonymous or neutral. Unless P = NP, this gives a negative answer to Lackner and Skowron's question about a polynomial-time consistent extension of D'Hondt when the winning committees must be exactly those with permitted seat allocations. The same conclusion holds for Sainte-Laguë and Hamilton. The reduction decides Exact Cover by 3-Sets with at most one call for a winner. A Lean proof checks that any returned winner encodes an exact cover precisely when one exists. The paper proves the polynomial running time.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Lean installed through elan and Python 3, run the following from the result directory. Allow several minutes for the initial library download. The finite checks take seconds.

```sh
(cd lean && lake exe cache get && lake build)
python3 checks/check.py
```

The Lean checks cover the ballot construction, the exact-cover test on a winner, and the D’Hondt seat inequalities. The paper gives the running-time and complexity arguments. [Formal statements and kernel replay](lean/README.md)

## Credits

Lackner and Skowron posed the question about fast consistent extensions of D’Hondt and specified the full winner correspondence in the journal formulation. Brill, Laslier and Skowron related committee elections to apportionment by recording party seat counts. The distinction matters when several committees realize the same allocation. Aziz, Gaspers, Gudmundsson, Mackenzie, Mattei and Walsh proved hardness for Proportional Approval Voting. [Source question](https://doi.org/10.1007/978-3-031-09016-5_7) · [Journal definition](https://doi.org/10.1016/j.jet.2020.105173)

Karp’s completeness theorem for three-dimensional matching supplies the computational starting point. The proof assigns each coordinate a separate voter block and uses consistency to combine the blocks. Dong used exact cover to answer a different part of the same question concerning justified representation and Pareto optimality. [Karp’s theorem](https://doi.org/10.1007/978-1-4684-2001-2_9) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamConsistentApprovalWinnerHardness2026,
  author       = {Graham, Peter},
  title        = {{Finding a winning approval committee is NP-hard under consistency and two-party agreement}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/consistent-approval-winner-hardness-v1/results/consistent-approval-winner-hardness}},
  doi          = {10.5281/zenodo.24810764}
}
```
