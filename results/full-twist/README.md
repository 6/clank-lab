# Proof of Williams's full-twist conjecture for the linear Coxeter element in type A

[![Checks](https://github.com/6/clank-lab/actions/workflows/full-twist.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/full-twist.yml)

Imagine a [braid](https://en.wikipedia.org/wiki/Braid_group) made by twisting each pair of strands once. When does the result equal a single full turn of the whole bundle? Draw a [complete graph](https://en.wikipedia.org/wiki/Complete_graph) on a circle with one vertex per strand. Number the vertices counterclockwise from 1 to n, then number the edges in the order of the twists. Nathan Williams conjectured at Oberwolfach in 2026 that it suffices for the numbers on each triangle to increase counterclockwise from some starting edge. We prove this for every number of strands using the pair twists of Defant and Williams for the linear Coxeter element in type A. We also give a direct proof that the triangle test is necessary.

Checked in Lean from the definitions, for the triangle test in the Artin presentation; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25782078](https://doi.org/10.5281/zenodo.25782078)

## Abstract

We prove Nathan Williams's full-twist conjecture in type A for the linear Coxeter element c = (1 2 ⋯ n) and all n ≥ 1. Place the vertices of the complete graph Kₙ counterclockwise from 1 to n on a circle; to each edge ij attach a full twist of strands i and j in the n-strand braid group Bₙ, namely the square of Bessis's dual lift of the transposition (ij). Multiplying these twists once per edge gives the full twist of all n strands if and only if every triangle's edges occur in counterclockwise order up to rotation. Necessity was known; we prove sufficiency for all n and give a direct proof of necessity. Inducting on n, we collect the last strand's twists in a free group and use a Fox pairing to delete one vertex at a time. Lean checks both directions of this triangle test in the Artin presentation.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem of our own, and every statement of ours headed "Observation", is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main result's wording with its Lean statement; one supporting result's wording was not separately compared.

That supporting result is Observation 1 (the dual-lift identification in Observations.lean), whose hypotheses are 1 ≤ i < j ≤ n.

For the separate six-vertex count, run the following command from this folder with Python 3.8 or later. It uses only the standard library. Allow a few seconds.

```sh
python3 checks/count_k6.py
```

The script counts 281,232 orders beginning with edge 12 and 4,218,480 in all. It checks that the total is 15 times the first count, since exactly one rotation starts with 12.

For the proof, install [elan](https://github.com/leanprover/elan) and Git. From this folder run

```sh
cd lean
lake exe cache get Mathlib.GroupTheory.FreeGroup.Basic Mathlib.Tactic.Group Mathlib.Tactic.Abel Mathlib.Algebra.Group.End
lake build
```

If a download is interrupted, rerun the cache command before building. Allow about five minutes after downloads on a machine with two cores. [Challenge.lean](lean/Challenge.lean) states both equivalences, tests the three-strand conventions and checks the axioms.

The [detailed proof](lean/README.md) explains why reversing the product changes the pair twist formula. [Observations.lean](lean/Observations.lean) identifies the dual lifts, proves minimality using exponent sums and linking numbers, and shows that allowing cancellation at any index gives ordinary braid equality on words in range. [ObservationAxioms.lean](lean/ObservationAxioms.lean) states minimality directly in the braid group and checks the axioms of all these proofs. The paper cites the EL-shelling criterion.

## Credits

Nathan Williams proposed an order criterion in [2018](https://personal.utdallas.edu/~nxw170830/docs/Grants/NSF_2018.pdf) and stated the [Oberwolfach conjecture, item 3(iii)](https://ems.press/content/serial-article-files/53596#page=64). We use [David Bessis's dual lifts](https://doi.org/10.1016/j.ansens.2003.01.001) and the inverse cycle in [Colin Defant and Williams, Conjecture 5.3](https://arxiv.org/abs/2608.06225). Theorem 5.2 there and [Jiayu Liu and Williams, Theorem 4.2](https://math.mit.edu/research/highschool/primes/materials/2025/Liu-Williams.pdf) (recording Williams's 2025 proof and a pure braid presentation in Theorem 6.4) establish necessity. [Defant, Melissa Sherman-Bennett and Williams, Conjecture 7.7](https://arxiv.org/abs/2509.11497) use the opposite cycle. [Eugenio Cainelli, Giovanni Paolini and Riccardo Zaccaria](https://arxiv.org/abs/2610.11728) complete Hugh Thomas's argument for EL-shelling.

Williams's [2026 proposal](https://personal.utdallas.edu/~nxw170830/docs/Grants/NSF_2026.pdf) reports 4,218,480 orders in Section 1, states the revised conjecture in Section 2.2 (Conjecture 2.2) and proves the linear type A case for n ≤ 6. On December 4, Zixuan He reported the same count, the subset recurrence used here and a type-B₃ counterexample to the general EL criterion (Zenodo 24807904 and 24807416, both removed). [Williams, Appendix A.6](https://arxiv.org/abs/2612.32697) explains why the two tests agree in type A without claiming a proof; revised Conjecture 9.1 remains open in general. Our proof uses a Fox pairing ([Gwénaël Massuyeau and Vladimir Turaev](https://doi.org/10.5802/aif.2834)), Lean and Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamFullTwist2026,
  author = {Graham, Peter},
  title = {{Proof of Williams's full-twist conjecture for the linear Coxeter element in type A}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/full-twist-v1/results/full-twist}},
  doi          = {10.5281/zenodo.25782078}
}
```
