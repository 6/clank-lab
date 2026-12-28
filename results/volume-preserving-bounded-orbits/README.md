# A volume-preserving flow on 3-space with no rest points and uniformly bounded orbits, answering Kuperberg

[![Checks](https://github.com/6/clank-lab/actions/workflows/volume-preserving-bounded-orbits.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/volume-preserving-bounded-orbits.yml)

Imagine a fluid that fills all of space and moves steadily. It is [incompressible](https://en.wikipedia.org/wiki/Incompressible_flow), so it preserves volume, and it is nowhere at rest. Can every particle nevertheless stay for all time within a fixed distance of where it is now, with the same distance for all particles? Greg Kuperberg asked this question, which Marcin Kulczycki [reported in 2003](http://topology.nipissingu.ca/tp/reprints/v27/tp27116.pdf). Without the condition on volume, such a flow was [constructed in 1981](https://doi.org/10.4064/fm-114-3-229-234) by Krystyna Kuperberg and Coke Reed, who used it to solve Stanisław Ulam's Problem 110 in the [Scottish Book](https://en.wikipedia.org/wiki/Scottish_Book). Jeffrey Ford [found in 2017](https://etd.auburn.edu/handle/10415/5971) a volume-preserving flow in which every particle stays in a bounded region, but with no common bound. We construct a flow with all the properties in the question. We place thin boxes at the points of a lattice. A particle that enters the central part of a box is either trapped in the box or sent back toward the last central part that its incoming line crossed. The question allows particles to move in closed loops, and our theorem does not exclude this.

Checked in Lean from the definitions, for the vector field; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25728638](https://doi.org/10.5281/zenodo.25728638)

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

Lean checks that there is a smooth vector field on 3-space with no zeros and zero divergence, that it has an orbit through every point for all time, and that all its orbits have diameter bounded by a single constant. Two statements are outside the Lean proof. That such a field generates a smooth flow is a standard theorem on differential equations, and that this flow preserves volume is Liouville's theorem. The paper cites both.

## Abstract

Answering a question of Greg Kuperberg, reported by Marcin Kulczycki in 2003, we construct a smooth volume-preserving flow on Euclidean 3-space that has no fixed points and whose orbits all have diameter bounded by a single constant. Krystyna Kuperberg and Coke Reed achieved a uniform bound without requiring preservation of volume, and Jeffrey Ford preserved volume with bounds that depend on the orbit. We adapt Greg Kuperberg's volume-preserving plugs, which change a flow only inside a box, and place them at lattice points in a flow along straight lines. An orbit that enters the central part of a box is either trapped in the box or sent back toward the last central part that its incoming line crossed. So from then on the orbit stays within a fixed distance of two boxes. The question allows closed orbits, and our theorem does not exclude them. In Lean we prove the existence of a smooth, nowhere-vanishing, divergence-free vector field on Euclidean 3-space, with an integral curve defined for all time through every point, and of a single constant that bounds the diameters of all such curves.

This work has not yet been reviewed by experts. The proofs, Lean formalization, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The second command downloads a prebuilt Mathlib, several gigabytes on disk. The build then takes a few minutes. [Challenge.lean](lean/Challenge.lean) states the results, and [lean/README.md](lean/README.md) matches them with the paper.

## Credits

Greg Kuperberg posed the question. Krystyna Kuperberg and Coke Reed solved it without preservation of volume, in [A rest point free dynamical system on R³ with uniformly bounded trajectories](https://doi.org/10.4064/fm-114-3-229-234), and Jeffrey Ford's [dissertation](https://etd.auburn.edu/handle/10415/5971) constructed volume-preserving flows whose orbits are bounded, but not uniformly. Krystyna Kuperberg [announced in 2020](https://campus.murraystate.edu/stdc2020/stdc2020book.pdf) such flows on every 3-manifold without boundary.

Our boxes are volume-preserving plugs. Greg Kuperberg constructed such plugs in [A volume-preserving counterexample to the Seifert conjecture](https://doi.org/10.1007/BF02566410), and the vector field in our boxes starts from the one in the proof of Kuperberg's Lemma 5. We also use a variant of the mirror-image construction of F. Wesley Wilson, [On the minimal sets of non-singular vector fields](https://doi.org/10.2307/1970458). The formal proof uses [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamVolumePreservingBoundedOrbits2026,
  author = {Graham, Peter},
  title = {{A volume-preserving flow on 3-space with no rest points and uniformly bounded orbits, answering Kuperberg}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/volume-preserving-bounded-orbits-v3/results/volume-preserving-bounded-orbits}},
  doi          = {10.5281/zenodo.25728638}
}
```
