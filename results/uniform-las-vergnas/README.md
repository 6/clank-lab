# A uniform counterexample to Las Vergnas's simplex conjecture: an answer to a question of Gu and Knauer

[![Checks](https://github.com/6/clank-lab/actions/workflows/uniform-las-vergnas.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uniform-las-vergnas.yml)

When great spheres with no point common to all of them cut a sphere into regions, Shannon proved in 1979 that some region is always a [simplex](https://en.wikipedia.org/wiki/Simplex), bounded by as few walls as the dimension allows (equivalently, every simple realizable [oriented matroid](https://en.wikipedia.org/wiki/Oriented_matroid) of rank $r$ has a tope with exactly $r$ facets). In 1980, Michel Las Vergnas conjectured that the same holds for every simple oriented matroid, the combinatorial model of arrangements of curved pseudospheres. In September 2026, Qiyuan Gu and Kolja Knauer disproved Las Vergnas's conjecture with a nonuniform rank-7 oriented matroid on 24 elements, and asked in [Question 1.4](https://arxiv.org/abs/2609.15850) whether uniform (general-position) counterexamples exist. We answer yes by constructing an explicit uniform oriented matroid of rank 53 on 96 elements with no mutation, and therefore no simplicial tope. Starting from an explicit 12-element uniform flag whose normalized replacement matrix is never constant on 3-subsets, we apply three weighted self-joins that keep every rank uniform while propagating sign obstructions on the normalized replacement matrix. We make no claim of minimality for the parameters rank 53 and 96 elements.

Checked in Lean from the definitions, for the chirotope and mutations; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792824](https://doi.org/10.5281/zenodo.25792824)

The passage headed "Connecting step" in the paper is a short linking argument. It was checked by a separate AI session that had no part in writing it, not by machine proof. Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main result's wording with its Lean statement; one supporting lemma's wording was not separately compared. 5 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: Challenge.uniform_no_mutation, Challenge.four_blocks, Challenge.prop_grid_F, Challenge.prop_grid_G and Challenge.prop_rows_G. The Lean files state each with the definitions by name.

Lean proves from the definitions that our explicit rank-53 sign assignment on 96 elements satisfies all uniform three-term Grassmann–Plücker relations and has no mutation. Three items remain outside Lean: identifying that alternating sign condition on increasing subsets with a uniform chirotope, the cited standard equivalence between mutations and simplicial topes in uniform oriented matroids (which yields the absence of simplicial topes), and the Python check (`replay.py`) verifying that Lean's literal seed and weight tables match the table completed from `data/H.txt` and the recursive weight definitions in the paper (Theorem 1 as an existence statement does not depend on this third check).

## Abstract

In 1980, Las Vergnas conjectured that every simple oriented matroid has a simplicial tope, a conjecture that Gu and Knauer recently disproved with a nonuniform rank-7 example on 24 elements while asking whether uniform counterexamples exist. We construct a uniform oriented matroid of rank 53 on 96 elements with no mutation, answering Gu and Knauer's question in the affirmative. Starting from an explicit 12-element uniform flag whose normalized replacement matrix is never constant on 3-subsets, we apply three weighted self-joins and propagate sign-constancy bounds on the normalized replacement matrix to exclude rank-1 factorizations on all 53-subsets. In Lean 4, we formalize the sign assignment on all 53-subsets of a 96-element set and prove from the definitions that it satisfies all uniform three-term Grassmann–Plücker relations and that reversing the sign of any single basis violates at least one of them (that is, it has no mutation). By the standard equivalence between mutations and simplicial topes in uniform oriented matroids, the example has no simplicial tope.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The [Lean statements](lean/Challenge.lean) define the uniform three-term Grassmann–Plücker condition on subsets of a 96-element set and prove that our rank-53 sign assignment satisfies it and that reversing the sign of any single basis violates at least one of them (that is, it has no mutation). The package has no external dependencies. With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake build
```

A clean build takes about one minute on a single core. The [Lean notes](lean/README.md) list the modules and independent kernel replay.

Two standalone Python checkers independently verify the 13-element seed table in [data/H.txt](data/H.txt), cross-check every Lean literal against the recursive construction, and confirm rejection of corrupted inputs. With Python 3.10 or later, run from this folder:

```sh
cd checks
sh verify.sh
```

The Python checks finish in a few seconds. See [checks/README.md](checks/README.md) for details and how to evaluate the rank-53 sign oracle directly.

## Credits

Michel Las Vergnas posed the simplex conjecture in [Convexity in oriented matroids](https://doi.org/10.1016/0095-8956(80)90082-9). Qiyuan Gu and Kolja Knauer disproved it for nonuniform oriented matroids and posed Question 1.4 for the uniform case in [Neither simpliciality nor mutation connectivity: conjectures of Las Vergnas and Cordovil–Las Vergnas fail](https://arxiv.org/abs/2609.15850). Earlier positive results cover realizable oriented matroids ([R. W. Shannon](https://doi.org/10.1007/BF00181482)), rank 3 ([Komei Fukuda and Keiichi Handa](https://doi.org/10.1016/0012-365X(93)90160-U)), uniform rank 4 on fewer than 13 elements ([Jürgen Bokowski and H. Rohlfs](https://doi.org/10.1006/eujc.2000.0472)), uniform rank-4 matroid polytopes ([Hiroyuki Miyata](https://doi.org/10.1016/j.ejc.2019.103065)), and uniform oriented matroids on at most 9 elements ([Kolja Knauer and Tilen Marc](https://doi.org/10.1016/j.ejc.2023.103714)).

Mutation-free elements in uniform oriented matroids were constructed by [Jürgen Richter-Gebert](https://doi.org/10.1007/BF02573979), Bokowski and Rohlfs, and H. Tracy Hall (13 elements in rank 4); our 12-element seed flag was completed from a 13-element rank-4 chirotope table found by computer search inspired by Hall's construction (its isomorphism relation to Hall's example was not determined). The mutation-to-simplicial-tope equivalence and rank-1 replacement criterion are due to [Jean-Pierre Roudneff and Bernd Sturmfels](https://doi.org/10.1007/BF00151346) and [Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler](https://doi.org/10.1017/CBO9780511586507). The formal proof uses [Lean](https://lean-lang.org).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUniformLasVergnas2026,
  author = {Graham, Peter},
  title = {{A uniform counterexample to Las Vergnas's simplex conjecture: an answer to a question of Gu and Knauer}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uniform-las-vergnas-v1/results/uniform-las-vergnas}},
  doi          = {10.5281/zenodo.25792824}
}
```
