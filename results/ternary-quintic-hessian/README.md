# Hessian reconstruction of a general plane quintic

[![Checks](https://github.com/6/clank-lab/actions/workflows/ternary-quintic-hessian.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/ternary-quintic-hessian.yml)

A plane quintic is a curve given by an equation of degree five. Its second derivatives give another equation, of degree nine, called its Hessian. In 2020 Ciro Ciliberto and Giorgio Ottaviani asked when one can recover the original equation from its Hessian. They proved this for plane curves of degree four and every degree at least six. We settle degree five. For a general quintic, the Hessian determines the original equation in the same coordinates, up to multiplication by a nonzero constant. [Plane curves](https://mathworld.wolfram.com/AlgebraicCurve.html) · [The conjecture](https://arxiv.org/abs/2006.07213) · [The other plane degrees](https://doi.org/10.4171/DM/1076)

![The real curves cut out by the example quintic and its Hessian, shown in the same coordinates with the third coordinate set to one.](data/curves.svg)

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24780912](https://doi.org/10.5281/zenodo.24780912)

## Abstract

A general plane quintic is determined up to scalar, in fixed coordinates, by the determinant of its matrix of second derivatives. We prove that the Hessian map from ternary quintics to ternary forms of degree nine is birational onto its image over every algebraically closed field of characteristic zero. Ciro Ciliberto and Giorgio Ottaviani conjectured this birationality and proved it for plane curves of degree four and of every degree at least six, with an arithmetic appendix by Jerson Caro and Juanita Duque-Rosero. The quintic result completes the ternary case of their conjecture. The differential of the Hessian map puts linear conditions on the adjugate of the Hessian matrix. A computation modulo 101 at one quintic with integer coefficients shows that, for a general quintic, these conditions determine the adjugate up to scalar. Every quintic with the same Hessian therefore has the same adjugate up to scalar, and taking the adjugate again recovers the quintic.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Run the following command from this folder with Python 3.8 or later, a POSIX shell, `mktemp` and `cmp`. It takes about a second and needs no additional Python packages.

```sh
sh checks/check.sh
```

The [checker](checks/verify_rank.py) constructs the two matrices and computes the selected determinants modulo 101. The command compares its complete output, including the coefficients, ranks and minor indices, with the [witness](data/witness-101.txt). A [second program](checks/exact_minors.py) then recomputes the first minor exactly over the integers (a 407-bit integer) and the second from normals computed over the rationals. The paper proves how their nonzero residues imply birationality in characteristic zero.

## Credits

Ciro Ciliberto and Giorgio Ottaviani posed the conjecture for hypersurfaces and proved generic finiteness. Their theorem on plane curves covers degree four and all degrees at least six. Jerson Caro and Juanita Duque-Rosero determined the integral points on two elliptic curves needed in that proof. The present paper fills the quintic gap using the tangent space to the image. [Original conjecture](https://arxiv.org/abs/2006.07213) · [Plane theorem and arithmetic appendix](https://doi.org/10.4171/DM/1076)

Alexandru Dimca and Gabriel Sticlaru studied quartics. Valentina Beorchia studied recovery from a smooth Hessian using polar linear systems. Davide Bricalli proved a reconstruction theorem for cubic threefolds of Waring rank six. The paper gives the exact statements and distinguishes the two versions of Beorchia’s argument. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTernaryQuinticHessian2026,
  author = {Graham, Peter},
  title = {{Hessian reconstruction of a general plane quintic}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/ternary-quintic-hessian-v1/results/ternary-quintic-hessian}},
  doi          = {10.5281/zenodo.24780912}
}
```
