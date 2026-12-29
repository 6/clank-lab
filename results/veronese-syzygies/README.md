# The Ottaviani–Paoletti conjecture for Veronese embeddings of degrees 6 to 13

[![Checks](https://github.com/6/clank-lab/actions/workflows/veronese-syzygies.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/veronese-syzygies.yml)

The [Veronese map](https://en.wikipedia.org/wiki/Veronese_surface) replaces a point in [projective space](https://en.wikipedia.org/wiki/Projective_space) by the values of all monomials of a fixed degree $d$ in its coordinates. Its image is cut out by quadratic equations. Those equations satisfy relations, which in turn satisfy further relations. How long do these successive steps stay linear? In 2001 Giorgio Ottaviani and Raffaella Paoletti predicted that the last linear step is $3d-3$ for $d\ge3$ in dimension at least two. The plane case is classical. We prove the prediction in degrees six through thirteen for complex projective space of every dimension at least two. For larger degrees we prove linearity through step $\lfloor(5d+7)/2\rfloor$. In degree fourteen, Theorem 1 gives 38 of the predicted 39 steps.

Written proof, with twenty integer lemmas checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25756191](https://doi.org/10.5281/zenodo.25756191)

## Abstract

In 2001 Ottaviani and Paoletti conjectured that the $d$-th Veronese embedding of $\mathbf P^n$ satisfies property $N_{3d-3}$ for $d\ge3$.
For $p\ge1$, $N_p$ means that quadrics generate the ideal and the resolution stays linear through step $p$.
We prove the conjecture over the complex numbers in every dimension for $6\le d\le13$, with the best possible bound for $n\ge2$.
For $d\ge14$ we prove $N_{\lfloor(5d+7)/2\rfloor}$, which falls short of the conjectured bound.
The plane case is classical by work of Green and Birkenhake. Vu treated degrees three and four and Joha's preprint gives degree five.
Using Joha's reduction, we restrict relations to planes and show how to lift the solutions back to projective space.

This work has not yet been reviewed by experts. The proofs, text, Lean formalization of the integer estimates, literature searches and reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Theorem 1 and Lemmas 2–6 have written proofs only. These six statements and the supporting geometric arguments, including the weight bound for cycles, are outside Lean. The waiver below covers those six statements. Lean checks only the twenty integer lemmas in Appendix G.

6 steps were waived by the owner and are not machine-checked. Apart from those steps, every lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. The supporting lemmas' wording was not separately compared.

To verify the twenty integer lemmas in Appendix G using Lean 4.34.0, run the following commands from this directory with elan installed. [Challenge.lean](lean/Challenge.lean) restates each integer lemma in Lean, applies the corresponding proof and checks its axioms. These tests use the standard library without custom axioms or native evaluation. They do not compare the Lean statements with the printed text.

```sh
(cd lean && lake build)
python3 checks/bounds.py
```

The second command runs a separate [finite check](checks/README.md) with Python 3.9 or later through degree 100. The [scope of the checks](checks/README.md#scope-of-the-proof-audit) describes which written arguments received a separate sign audit.

## Credits

Giorgio Ottaviani and Raffaella Paoletti [posed the conjecture](https://arxiv.org/abs/math/9811131) and proved failure at the next step. The plane case goes back to Mark Green and Christina Birkenhake. Ottaviani and Paoletti credit Ciro Ciliberto with deducing it from Green's work. Anton Joha's [preprint on quintics](https://doi.org/10.6084/m9.figshare.35209585.v1) reports $N_{12}$ for quintics in all dimensions and gives the reduction by partition length in Proposition 4. That reduction lets us limit the dimensions we have to consider for each step.

We use the [equivariant resolutions](https://arxiv.org/abs/0709.1529) of David Eisenbud, Gunnar Fløystad and Jerzy Weyman to eliminate terms on lines and to shorten the plane complexes. The rest of the argument uses interpolation on plane curves and cohomology on Grassmannians. See [Further credits](checks/README.md#further-credits) for related work and other inputs.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamVeroneseSyzygies2026,
  author = {Graham, Peter},
  title = {{The Ottaviani--Paoletti conjecture for Veronese embeddings of degrees 6 to 13}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/veronese-syzygies-v1/results/veronese-syzygies}},
  doi          = {10.5281/zenodo.25756191}
}
```
