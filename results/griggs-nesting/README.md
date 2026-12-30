# Griggs's nesting conjecture: additive peak bounds and coupled flows

[![Checks](https://github.com/6/clank-lab/actions/workflows/griggs-nesting.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/griggs-nesting.yml)

A finite [graded poset](https://en.wikipedia.org/wiki/Graded_poset) arranges its elements into levels of sizes $`r_0, r_1, \dots, r_h`$. It is rank-unimodal if these sizes rise to a single peak and then fall, and it has the normalized matching property if every subset of a level expands at least proportionally into every other level (a strengthening of the [Sperner property](https://en.wikipedia.org/wiki/Sperner_property)). In 1977, Jerrold R. Griggs conjectured that every finite graded, rank-unimodal poset with the normalized matching property can be partitioned into nested chains, meaning that whenever one chain is no longer than another, the ranks it occupies are among the other's (so chains of equal length occupy the same ranks). Ian Anderson and Griggs proved this for rank-symmetric posets in all ranks, Yi Wang proved all of rank 2, and Tim Hsu, Mark J. Logan, Shahriar Shahriari, Elinor G. Escamilla, Andreea C. Nicolae, Paul R. Salerno, Jordan O. Tirrell, Yu-Lun Chang, and Wei-Tian Li proved sufficient conditions in rank 3, where the conjecture reduces to profiles $`NM(r_0, r_1, r_2, r_0)`$ with $`r_0 < r_1 < r_2`$ and earlier criteria included $`r_1 = r_0 + 1`$, divisibility tests, and multiplicative peak thresholds ($`r_2 > r_0 r_1`$, improved to $`r_2 > r_0 r_1 - r_0 \gcd(r_1, r_2)`$). We prove that every such poset is nested whenever an integer multiple $`q r_0`$ falls in $`[r_1, r_2]`$. This improves those multiplicative peak thresholds to the additive gap bound $`r_2 \ge r_1 + r_0 - 1`$, settles every case with $`r_0 \mid r_2`$, and, together with earlier criteria, confines the remaining open reduced rank-3 profiles for each fixed $`r_0`$ to at most $`\max(0, r_0 - 3)`$ narrow windows, $`O(r_0^3)`$ profiles in all. A coupled three-layer star-partition theorem settles the upper boundary strip $`r_2 \ge (k+1)(r_0 - 1)`$ (where $`k = \lfloor r_1 / r_0 \rfloor`$) and, via Corollary 2 together with Theorem 1, Theorem 4, earlier criteria, and a residual check on eight profiles, resolves all rank-3 profiles with outer levels at most $8$ or peak at most $14$; the coupled flow framework also extends to higher ranks under divisibility conditions. Griggs's conjecture remains open even in rank 3; an exhaustive C++ check of the combined criteria finds that the smallest remaining unresolved reduced profiles lie at peak 15: $(9,11,15,9)$, $(9,12,15,9)$, and $(10,12,15,10)$.

Written proof, with all statements, sharpness, and Section 1 inequalities checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25803342](https://doi.org/10.5281/zenodo.25803342)

## Abstract

In 1977, Jerrold R. Griggs conjectured that every finite graded, rank-unimodal poset with the normalized matching property admits a nested chain decomposition. Building on Anderson and Griggs for rank-symmetric posets, Wang for rank two, and Hsu, Logan, and Shahriari, Escamilla, Nicolae, Salerno, Shahriari, and Tirrell, and Chang and Li for rank three, we prove that every rank-three normalized matching poset with level sizes $`(r_0, r_1, r_2, r_0)`$ satisfying $`r_0 < r_1 < r_2`$ is nested whenever an integer multiple $`q r_0`$ lies in $`[r_1, r_2]`$. This improves multiplicative peak thresholds such as $`r_2 > r_0 r_1`$ (and its $\gcd$ refinement $`r_2 > r_0 r_1 - r_0 \gcd(r_1, r_2)`$) to the additive gap threshold $`r_2 \ge r_1 + r_0 - 1`$, settles all cases with $`r_0 \mid r_2`$, and, together with earlier criteria, confines the open reduced rank-three profiles for each fixed $`r_0`$ to at most $`\max(0, r_0 - 3)`$ narrow windows, $`O(r_0^3)`$ profiles in all. A coupled three-layer star-partition theorem settles the upper strip $`r_2 \ge (k+1)(r_0 - 1)`$ (where $`k = \lfloor r_1 / r_0 \rfloor`$) and, via Corollary 2 combined with our other criteria, earlier criteria, and a residual check on eight profiles, settles all rank-three profiles with outer levels at most $8$ or peak at most $14$; the coupled flow construction also extends to higher ranks under divisibility conditions. Griggs's conjecture remains open even in rank three; an exhaustive C++ check of the combined criteria finds that the smallest remaining unresolved reduced profiles lie at peak $15$. All eleven formal statements in the paper (six theorems, two corollaries, two lemmas, and one proposition), together with the sharpness construction in Remark 1 and the Section 1 prior-open and window bounds, are formalized in pure Lean 4 with no external dependencies and no added axioms beyond Lean's standard axioms (citing prior theorems as explicit hypotheses); C++ programs validate the flow constructions on 9,000 posets and compute and verify the paper's tables and peak-15 list.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install a C++20 compiler (`g++`) and [elan](https://github.com/leanprover/elan). From this folder run:

```sh
sh checks/check.sh
cd lean && lake build
```

Both commands finish in under a minute on one core (the Lean project has no external packages to download). See the [finite checks](checks/README.md) and [Lean guide](lean/README.md) for details. All eleven formal statements in the paper (Lemma 1, Theorems 1–6, Corollaries 1–2, Proposition 1, and Lemma 2), together with Remark 1 (sharpness) and the Section 1 prior-open and window bounds, are formalized in pure Lean 4 with no added axioms beyond `propext`, `Classical.choice`, and `Quot.sound` (with cited prior theorems passed as explicit named hypotheses — for Lemma 2, only part (c) uses Edmonds, while parts (a)–(b) use zero external hypotheses; finite bipartite Mendelsohn–Dulmage is proved directly in Lean). The counts in Table 1 and Table 2 and the peak-15 list are computed by `checks/count_tuples.cpp` (comparing every printed cell and frontier quadruple verbatim against `paper/paper.tex`), and `checks/verify_stage_b.cpp` independently validates every constructed chain partition on 9,000 posets via `validate_nesting`, with nine isolated mutation controls.

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements. 6 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: Challenge.cor_Fq, Challenge.cor_N012_finite, Challenge.prop_unpadded, Challenge.lem_matroid_a, Challenge.lem_matroid_b and Challenge.lem_matroid_c. The Lean files state each with the definitions by name.

## Credits

Jerrold R. Griggs posed the nesting conjecture in 1977 ([SIAM Journal on Applied Mathematics](https://doi.org/10.1137/0132068)), generalizing the symmetric chain theorem proved by Ian Anderson ([Journal of the London Mathematical Society](https://doi.org/10.1112/jlms/s1-43.1.410)) and Griggs. Yi Wang proved the rank-2 case ([Discrete Applied Mathematics](https://doi.org/10.1016/j.dam.2004.07.002)).

For rank 3, this paper builds directly on the reduction and sufficient conditions of Tim Hsu, Mark J. Logan, and Shahriar Shahriari ([Discrete Mathematics](https://doi.org/10.1016/j.disc.2008.07.013)), the criteria and erratum of Elinor G. Escamilla, Andreea C. Nicolae, Paul R. Salerno, Shahriar Shahriari, and Jordan O. Tirrell ([Order](https://doi.org/10.1007/s11083-010-9164-2), [erratum](https://doi.org/10.1007/s11083-010-9173-1)), and the single-end cloning theorems of Yu-Lun Chang and Wei-Tian Li ([Order](https://doi.org/10.1007/s11083-018-9479-y); [arXiv:1709.01768](https://arxiv.org/abs/1709.01768)). We used Lean 4 for the formal proofs of all eleven statements and C++20 for the constructive tests and table verification. See [further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamGriggsNesting2026,
  author = {Graham, Peter},
  title = {{Griggs's nesting conjecture: additive peak bounds and coupled flows}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/griggs-nesting-v1/results/griggs-nesting}},
  doi          = {10.5281/zenodo.25803342}
}
```
