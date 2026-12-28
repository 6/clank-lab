# Disks cannot always cut a prescribed fraction from two planar sets, answering Stone and Tukey

[![Checks](https://github.com/6/clank-lab/actions/workflows/common-disk.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/common-disk.yml)

The [ham sandwich theorem](https://en.wikipedia.org/wiki/Ham_sandwich_theorem) says that one straight cut can halve two flat shapes at once. What if we want a third of each, and may cut with a circle as well as a line? Arthur Stone and John Tukey considered this in 1942 and thought it plausible that the answer is yes for a third, a quarter, a fifth and so on, but could not prove it. In a commentary on Problem 123 of the [Scottish Book](https://en.wikipedia.org/wiki/Scottish_Book), a famous collection of problems kept by mathematicians in Lwów, Stone wrote that these cases were unsettled. We show that the answer is no for each of them, and for every other fraction strictly between 0 and a half: there are two flat shapes, made of thin rings, such that no circle has exactly that fraction of both inside, and no line has it on one side. For each fraction $1/k$ with $k$ an integer at least 3, and every large enough $n$, there are also two sets of $kn$ points each such that no circle has exactly $n$ points of each inside. We also give explicit sets, such as 60 red points and 30 blue points for which no circle has exactly 20 red and 10 blue points inside.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25728596](https://doi.org/10.5281/zenodo.25728596)

Theorem 1, on areas for every fraction $0 < \alpha < 1/2$, and Corollary 2, on finite sets for every integer $k \ge 3$, are proved in Lean. The explicit sets in Table 1 are not: a separate C++ program checks them in exact integer arithmetic. That the cases it runs through are enough is proved in Lean, as `CommonDisk.disk_cut` in [Cover.lean](lean/CommonDisk/Cover.lean).

## Abstract

In 1942 Stone and Tukey considered which fractions can always be cut from each of two plane sets of finite area by one disk or half-plane; they stated that only the fractions $1/k$, for integers $k\ge2$, could always be cut in this way, and thought it plausible that all of them could. For every real $\alpha\in(0,1/2)$ we construct two bounded open sets in the plane such that no disk or half-plane contains exactly the fraction $\alpha$ of the area of both. One set is a thin annulus, and the other consists of two thin annuli concentric with it, one slightly smaller and one slightly larger. Our examples rule out every $k\ge3$ and leave just $1/2$, which a half-plane always achieves by the ham sandwich theorem. For each integer $k\ge3$ and all sufficiently large $n$, we also construct two sets of $kn$ points each such that no disk contains exactly $n$ points of each. Both results are proved in Lean, and a separate C++ program checks, in exact integer arithmetic, examples for $k=3,4,5$ with sets of unequal sizes $kn_1$ and $kn_2$, where no disk contains exactly $n_1$ points of the first and $n_2$ of the second.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; the supporting lemmas' wording was not separately compared.

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The second command downloads a prebuilt Mathlib, several gigabytes on disk. The build then takes about a minute. [Challenge.lean](lean/Challenge.lean) states the results.

The finite sets need a C++ compiler with OpenMP and take about a minute on two cores:

```sh
sh checks/run.sh
```

It stops with an error unless, in each of the three examples, no three points are on a line, no four are on a circle, and every cut with $n_1$ points of the first set has more than $n_2$ points of the second. As a control, it must also find such circles for a fourth pair of sets, where they exist.

## Credits

Hugo Steinhaus posed Problem 123, on halving. Stone and Tukey in 1942 and [Steinhaus](https://matwbn.icm.edu.pl/ksiazki/fm/fm33/fm33126.pdf) in 1945 proved that a circle or a straight line can always halve three plane sets of finite area. Steinhaus also proved that no other fraction strictly between 0 and 1 always works for three, but that a circle or a line can take any prescribed fractions of three bounded sets when each can be separated from the other two by a line. Arthur Stone and John Tukey [left open the question answered here](https://doi.org/10.1215/S0012-7094-42-00925-6) in 1942. Stone described it again, with its version for finite sets, in a commentary in [The Scottish Book](https://doi.org/10.1007/978-3-319-22897-6), edited by R. Daniel Mauldin. Pavle Blagojević and Aleksandra Dimitrijević Blagojević [proved](https://doi.org/10.1016/j.topol.2007.04.007) a theorem from which Arseniy Akopyan and Roman Karasev [deduced](https://doi.org/10.1007/s00454-012-9450-4) that convex sets, unlike disks, can always take the same fraction up to a half from two plane sets of finite area. Oswin Aichholzer, Nieves Atienza, José M. Díaz-Báñez, Ruy Fabila-Monroy, David Flores-Peñaloza, Pablo Pérez-Lantero, Birgit Vogtenhuber and Jorge Urrutia [used](https://doi.org/10.1016/j.ipl.2018.02.008) the same theorem to prove this for two finite sets of points in general position (no three on a line), with both counts rounded up. Imre Bárány, Alfredo Hubard and Jesús Jerónimo [proved](https://doi.org/10.1007/s00454-007-9021-2) an analogue of Steinhaus's result on separated sets for convex bodies in every dimension, with a unique sphere touching or crossing them all. For cuts by a line alone, Stone and Tukey ruled out every fraction but a half, and Felix Breuer [noted](https://doi.org/10.1007/s00454-009-9161-7) that any two concentric disks of different sizes rule out all fractions strictly between 0 and a half.

The example was found with a linear programming search. The formal proof uses [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCommonDisk2026,
  author = {Graham, Peter},
  title = {{Disks cannot always cut a prescribed fraction from two planar sets, answering Stone and Tukey}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/common-disk-v3/results/common-disk}},
  doi          = {10.5281/zenodo.25728596}
}
```
