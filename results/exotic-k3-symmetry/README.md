# Exotic K3 surfaces with elementary abelian symplectic symmetry of order 16: an answer to Chen and Kwasik

[![Checks](https://github.com/6/clank-lab/actions/workflows/exotic-k3-symmetry.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/exotic-k3-symmetry.yml)

A [K3 surface](https://en.wikipedia.org/wiki/K3_surface) is a famous space of four real dimensions. Some other spaces have the same overall shape (they are [homeomorphic](https://mathworld.wolfram.com/Homeomorphic.html) to it) but a different notion of smoothness, and we call them exotic when the [Seiberg–Witten invariants](https://en.wikipedia.org/wiki/Seiberg%E2%80%93Witten_invariants) show the difference. How symmetric can an exotic one be? Weimin Chen and Slawomir Kwasik [studied symmetries](https://arxiv.org/abs/0709.2448) that preserve a [symplectic form](https://en.wikipedia.org/wiki/Symplectic_manifold), a structure from classical mechanics. They found infinitely many exotic examples with a certain group of 8 symmetries, showed why their method stops there, and asked whether the group of 16 symmetries found on ordinary K3 surfaces of Kummer type can also occur. We show that it can, on infinitely many different exotic K3 surfaces. The examples are as far from the ordinary K3 surface as possible in one sense: a number between 0 and 3 that measures the spread of their Seiberg–Witten invariants has its largest value.

![Two strands, one blue and one red, wind once around a dashed line between them and cross twice. The ends of the strip are joined, and a shift by half its length exchanges the two strands.](winding-tori.svg)

Written proof, with three lemmas checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25871653](https://doi.org/10.5281/zenodo.25871653)

## Abstract

We construct, for every odd $q\ge3$, a closed symplectic four-manifold $X_q$ that is homeomorphic to the K3 surface and carries an effective symplectic action of $(\mathbb{Z}/2)^4$. Its Seiberg–Witten basic classes span a group of rank three, the largest rank possible, and no two of the manifolds $X_q$ are diffeomorphic. Chen and Kwasik found such actions of $(\mathbb{Z}/2)^3$ by equivariant knot surgery on a Kummer surface and explained why their construction does not extend to $(\mathbb{Z}/2)^4$. Our examples answer two of their questions: whether $(\mathbb{Z}/2)^4$ can act symplectically on an exotic K3 surface, and whether a group other than $(\mathbb{Z}/2)^3$ and its subgroups can act symplectically when the rank is three. We replace each torus in their construction by two tori that wind around it, and glue in products of a circle with the exterior of the torus knot $T(2,q)$ in a way that mixes the circle direction with the meridian of the knot. The paper gives a written proof from published theorems. Lean checks three of its lemmas, on the local fundamental group, on distances between tori for integer coordinates, and on the coefficients of a basic class.

This work has not yet been reviewed by experts. The proofs, Lean formalization, checks and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The main theorem is proved by hand in the paper, from published theorems. It is not checked in Lean. These steps are proved by hand only: the construction and its group action, simple connectivity (apart from the group calculation below), the canonical classes, the homeomorphism with K3, the rank, the distinction between the manifolds, and the distances between tori for real coordinates.

Lean checks three lemmas:

- Lemma 7, the group calculation near the new pieces, for every odd q and all signs: once the two loops of the old torus fiber are trivial, all the other loops are trivial too. That those two loops become trivial is proved in writing in Proposition 9.
- Lemma 8 (i) and (ii), the distances between tori, for integer coordinates.
- Lemma 14, the bound on the coefficients of a basic class.

Steps thm:main, prop:action, lem:clear(iii), prop:sc, lem:fibers, lem:sections, lem:same, prop:canonical are proved by hand in the paper and are not machine-checked. Apart from those steps, every lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. Some supporting lemmas' wording was not separately compared.

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake build
```

After Lean is downloaded this takes a few seconds. [Challenge.lean](lean/Challenge.lean) states the lemmas, and the [Lean notes](lean/README.md) match them to the paper.

## Credits

The question, the Kummer surface with its three families of tori, the symplectic form and the idea of equivariant surgery are due to Weimin Chen and Slawomir Kwasik, in [Symmetric symplectic homotopy K3 surfaces](https://doi.org/10.1112/jtopol/jtr006). Their theorem gives the same conclusion for the group of order 8, and they proved that the rank is at most three. Knot surgery is due to Ronald Fintushel and Ronald Stern.

The proof rests on the symplectic sum of Robert Gompf and of John McCarthy and Jon Wolfson, with the formula of Eleny Ionel and Thomas Parker for its canonical class, on two theorems of Clifford Taubes about Seiberg–Witten invariants of symplectic manifolds, and on Michael Freedman's classification of simply connected four-manifolds. The formal proofs use [Lean](https://lean-lang.org/).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamExoticK3Symmetry2027,
  author = {Graham, Peter},
  title = {{Exotic K3 surfaces with elementary abelian symplectic symmetry of order 16: an answer to Chen and Kwasik}},
  year = {2027},
  howpublished = {\url{https://github.com/6/clank-lab/tree/exotic-k3-symmetry-v1/results/exotic-k3-symmetry}},
  doi          = {10.5281/zenodo.25871653}
}
```
