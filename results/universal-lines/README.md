# Continuous universal families of oriented lines in four dimensions have trivial type

[![Checks](https://github.com/6/clank-lab/actions/workflows/universal-lines.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/universal-lines.yml)

Points on the [moment curve](https://en.wikipedia.org/wiki/Moment_curve) are the standard example of a sequence of points in which all small groups look alike. Imre Bárány, Gil Kalai and Attila Pór [studied](https://arxiv.org/abs/2110.12474) the same idea for oriented lines, that is, lines with a chosen direction. In four-dimensional space, the directions of three oriented lines in general position, taken in order, determine a hyperplane together with one of its two normal directions, just as the [cross product](https://en.wikipedia.org/wiki/Cross_product) of two vectors does in three dimensions. Sliding the hyperplane along this normal, one meets the three lines in some order, which is a permutation of 1, 2, 3. A family of oriented lines $L(t)$, where $t$ ranges over an open interval, is called universal if this permutation is the same for all $t_1<t_2<t_3$. In 2021 the three authors wrote that they believe that for a continuous universal family of oriented lines the common permutation must be 123 or 321. They had proved the corresponding statement in every dimension from five on. We prove it in dimension four.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25687439](https://doi.org/10.5281/zenodo.25687439)

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one.

Theorem 1 is proved in Lean for families given by a point $a(t)$ and a direction $v(t)$ that depend continuously on $t$. The paper explains in words why this covers continuous families of lines. Its proof section is an outline of the Lean proof.

## Abstract

A continuous one-parameter family of oriented lines in $\mathbb{R}^d$ is universal if any $d-1$ of its lines, taken in the order of the parameter, are arranged according to the same permutation, called the type of the family. Imre Bárány, Gil Kalai and Attila Pór proved that for $d\ge5$ the type is always the identity or its reverse, and wrote that they believe the same holds for $d=4$, where their method does not work. We prove the case $d=4$, with the theorem checked in Lean. For any other type, reverse the parameter if necessary and take any two lines at parameters $s<t$. Their affine span is parallel to a linear hyperplane that the direction curve touches at $s$ and crosses at $t$. A dimension count in an exterior power forces tangency at a crossing, where a small tilt would put four directions in one hyperplane, contradicting their independence.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the text and the draft reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan), then run the following from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes after the download, and about 8 GB of memory. The build checks the proof, the statement and the axioms it uses. [lean/README.md](lean/README.md) matches the files to the paper.

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

## Credits

Imre Bárány, Gil Kalai and Attila Pór introduced universal sequences and continuous universal families of lines in a [paper](https://doi.org/10.1007/s11856-023-2504-x) in the Israel Journal of Mathematics, published in 2023. They proved that a continuous universal family has trivial type in every dimension $d\ge5$, noted that this is automatic for $d=3$, and stated their belief that it holds for $d=4$.

Assuming a nontrivial common type, we first show that any four directions are linearly independent. Like Bárány, Kalai and Pór, we study one-sided limits of directions. The formal proof is written in Lean and uses the Mathlib library. [Further credits](checks/README.md) list related work.

Anthropic models produced the proof, the Lean formalization and the first draft. OpenAI models revised the exposition. Google models reviewed the preceding draft.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUniversalLines2026,
  author = {Graham, Peter},
  title = {{Continuous universal families of oriented lines in four dimensions have trivial type}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/universal-lines-v1/results/universal-lines}},
  doi          = {10.5281/zenodo.25687439}
}
```
