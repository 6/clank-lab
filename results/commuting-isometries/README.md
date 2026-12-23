# Commuting isometric embeddings without common approximate fixed points

[![Checks](https://github.com/6/clank-lab/actions/workflows/commuting-isometries.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/commuting-isometries.yml)

A map is [nonexpansive](https://en.wikipedia.org/wiki/Metric_map) if it never increases the distance between two points. William A. Kirk [recalls](https://www.math.ubbcluj.ro/~nodeacj/download.php?f=092kirk-final.pdf) that on a nonempty bounded closed convex subset of a [Banach space](https://en.wikipedia.org/wiki/Banach_space), for any positive distance, however small, such a map from the set to itself moves some point by no more than that distance. Jean-Bernard Baillon asked whether two such maps that commute, so that the order of applying them doesn't matter, must have points that both of them barely move. The question has been in print since at least 1998, and Kazimierz Goebel and Kirk listed it among their open problems in 2008. The answer is no. We construct a bounded closed convex set of diameter 1 and two commuting maps that preserve all distances, and yet send every point to two points at distance 1 from each other. So at every point, at least one of the maps moves it by at least 1/2.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25574144](https://doi.org/10.5281/zenodo.25574144)

FULL: Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements.

## Abstract

We construct a nonempty bounded closed convex subset $K$ of a real Banach space and two commuting isometric embeddings $S,T\colon K\to K$ such that $\lVert Sx-Tx\rVert=\mathrm{diam}(K)=1$ for every $x\in K$. Hence every point of $K$ is moved a distance of at least $1/2$ by $S$ or by $T$. This answers in the negative a question raised by Baillon and recorded by Goebel and Kirk. The question asks whether two commuting nonexpansive (distance-nonincreasing) self-maps of such a set must have common approximate fixed points, that is, for every $\varepsilon>0$ a point that both maps move by at most $\varepsilon$. The set is built from formal expressions, made from a single symbol by convex combinations and by two operations that become $S$ and $T$, with distances defined in stages. The theorem is proved in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan), then run the following from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes after the download, and about 4 GB of memory. The build checks the theorem, the negative answer to Kirk's Question 1 for real Banach spaces, and the axioms used. [Lean details](lean/README.md) match the files to the paper.

## Credits

Jean-Bernard Baillon raised the question. It asks for an approximate version of a 1974 [theorem](https://doi.org/10.2140/pjm.1974.53.59) of Ronald E. Bruck, Jr. on common fixed points. W. A. Kirk, C. Martinez Yañez and S. S. Shin [credited](https://doi.org/10.1016/S0362-546X(97)00541-5) it to Baillon in 1998. Kazimierz Goebel and Kirk listed it as [Problem (V)](https://doi.org/10.1007/s11784-008-0076-3) in 2008, and the paper states it as in Question 1 of Kirk's [2009 article](https://www.math.ubbcluj.ro/~nodeacj/download.php?f=092kirk-final.pdf). Goebel's [2012 notes](https://www.cs.ubbcluj.ro/~fptac/images/Workshop/Goebel.pdf) state it again, and a [2019 survey](https://doi.org/10.1142/S1664360719500218) by Kirk and N. Shahzad asks it for bounded $W$-hyperbolic spaces. Gideon Schechtman [constructed](https://doi.org/10.1090/S0002-9939-1982-0640234-3) commuting isometric embeddings without a common fixed point in 1982.

M. A. Khamsi, M. Lin and R. Sine [proved](https://doi.org/10.1016/0022-247X(92)90165-A) in 1992 that finite commuting families of nonexpansive maps with bounded orbits on hyperconvex spaces do have common approximate fixed points, and that infinite families need not. Kirk and B. Sims proved a [positive theorem](https://doi.org/10.1006/jmaa.1996.0253) for isometric embeddings in superreflexive spaces, and Andrzej Wiśnicki gave a [partial answer](https://doi.org/10.1016/S0362-546X(02)00276-6) in 2003 and later [studied](https://doi.org/10.1016/j.na.2006.04.002) fixed point sets in nonstandard hulls and ultrapowers. The formal proof uses Lean and the Mathlib library.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCommutingIsometries2026,
  author = {Graham, Peter},
  title = {{Commuting isometric embeddings without common approximate fixed points}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/commuting-isometries-v1/results/commuting-isometries}},
  doi          = {10.5281/zenodo.25574144}
}
```
