# A proof of the [Shareshian&ndash;Wachs exponent conjecture](https://arxiv.org/abs/math/0409054v1) for the chessboard complex

[![Checks](https://github.com/6/clank-lab/actions/workflows/chessboard-exponent.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/chessboard-exponent.yml)

Place rooks on a rectangular board so no two share a row or a column. Their placements fit together into a shape called the chessboard complex. In the first dimension with holes, adding several copies of a hole can make it the boundary of a filling. In 2001, Shareshian and Wachs asked whether three copies always suffice for two infinite families of boards. They proved that one nine-by-nine board decides the question. The filling given here proves that three suffice in both families. [Rook placements](https://en.wikipedia.org/wiki/Rook_polynomial) · [Shareshian and Wachs, FPSAC 2001, p. 4](https://www.math.miami.edu/~wachs/papers/mc.pdf)

<img src="data/generator.svg" width="650" alt="Six numbered pairs on a nine-by-nine board. Choose one square from each pair for six nonattacking rooks. In pair order, the product of the six signs gives the coefficient of that placement.">

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24748610](https://doi.org/10.5281/zenodo.24748610)

## Abstract

The faces of the chessboard complex $M_{m,n}$ are the placements of nonattacking rooks on an $m\times n$ board. We prove the Shareshian–Wachs conjecture on the exponent of its lowest nonzero reduced integral homology group. For $m\le n$, this group is a nonzero elementary abelian $3$-group when $m+n\equiv0\pmod{3}$ and $n\le2m-9$, or when $m+n\equiv2\pmod{3}$ and $n\le2m-13$. Shareshian and Wachs announced the conjecture in 2001. They bounded the exponent by nine and reduced the problem to $M_{9,9}$. Our contribution is an explicit integral $6$-chain $w$ on that board. A computation verifies that $\partial w=3z+9v$ for $5$-cycles $z,v$. Their bound gives $9[v]=0$, so $3[z]=0$. By their description of the generators, the row and column relabelings of $[z]$ generate $`\widetilde{H}_5(M_{9,9})`$.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Run the command from this directory with a POSIX shell, Python 3 and a C++17 compiler. Two programs verify the signed boundaries and reject a changed coefficient. The optional Lean check and the SHA-256 of the certificate appear in the checker guide. [Certificate](data/filling.txt) · [Checker guide](checks/README.md)

```sh
sh checks/verify.sh
```

## Credits

John Shareshian and Michelle Wachs announced the exponent conjecture and its reduction to the nine-by-nine board at FPSAC 2001. Wachs's survey records both in Section 6. In their full paper, Theorem 1.7 gives the bound nine and nonvanishing, Lemma 5.6 gives generators, and Theorem 5.13 proves the reduction. The new contribution here is the integral filling on the nine-by-nine board. [FPSAC abstract, p. 4](https://www.math.miami.edu/~wachs/papers/mc.pdf) · [Wachs, Theorem 6.4](https://www.math.miami.edu/~wachs/papers/tmc.pdf) · [Shareshian and Wachs](https://arxiv.org/abs/math/0409054v1)

Jakob Jonsson tabulates the earlier exponent bounds in Table 1. In concurrent work, Ivan Limonchenko and Seonghyeon Yu settle the Shareshian–Wachs conjecture about torsion-free degrees. Their proof uses their own construction, Jonsson's theorem on 3-torsion and Anton Joha's theorem on torsion-freeness. [Jonsson](https://arxiv.org/abs/1203.5644) · [Limonchenko and Yu, Corollary 5.10](https://arxiv.org/abs/2610.37827v1) · [Further credits](checks/README.md)

Claudiu Raicu also obtained the character that Shareshian and Wachs conjectured for the top rational homology of a family of hypergraph matching complexes. [Shareshian and Wachs, Conjectures 5.1 and 5.5](https://arxiv.org/abs/0808.3114) · [Raicu, Theorems 2.1 and 6.4](https://doi.org/10.4171/JEMS/611)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamChessboardExponent2026,
  author       = {Graham, Peter},
  title        = {{A proof of the Shareshian–Wachs exponent conjecture for the chessboard complex}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/chessboard-exponent-v1/results/chessboard-exponent}},
  doi          = {10.5281/zenodo.24748610}
}
```
