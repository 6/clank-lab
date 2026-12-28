# Proof of the conjecture stated by Drmota on counting unlabeled graphs of bounded tree-width

[![Checks](https://github.com/6/clank-lab/actions/workflows/bounded-treewidth.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/bounded-treewidth.yml)

The [tree-width](https://en.wikipedia.org/wiki/Treewidth) of a graph measures how far it is from being a tree: forests have tree-width at most 1, and networks built by series and parallel connections have tree-width at most 2. Fix a whole number $t\ge1$. How many graphs with $n$ vertices have tree-width at most $t$, if two graphs count as the same when one can be redrawn as the other? Michael Drmota, reporting in 2026 on joint work with Jordi Castellví, Marc Noy and Clément Requilé, conjectured that the number grows like $cn^{-5/2}\gamma^n$ for constants $c$ and $\gamma$ that depend on $t$. Here this is proved for every $t\ge1$, for all graphs and for connected graphs. For graphs whose vertices carry labels, the class is shown to be subcritical, a case that Noy singled out in 2014 in a more general conjecture. It follows, by a theorem of Konstantinos Panagiotou, Benedikt Stufler and Kerstin Weller, that a large random connected labeled graph of tree-width at most $t$ looks like a [Brownian tree](https://en.wikipedia.org/wiki/Brownian_tree) after rescaling. The values of the constants are not determined.

Written proof, with every numbered statement of our own checked in Lean, given published theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25671752](https://doi.org/10.5281/zenodo.25671752)

Three published theorems are used without a Lean proof, two for the counts and one for the random graphs. Each is written out in Lean as an assumption of the results that use it.

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting results' wording was not separately compared.

Not every step inside the printed proofs is formalized as written.

## Abstract

For every fixed $t\ge1$ we prove that the number of unlabeled graphs on $n$ vertices with tree-width at most $t$ is asymptotic to $c_tn^{-5/2}\gamma_t^n$ for some constants $c_t>0$ and $\gamma_t>1$ depending on $t$, confirming a conjecture stated by Drmota. The number of such labeled graphs is asymptotic to $c_t'n^{-5/2}(\gamma_t')^nn!$ for some constants $c_t'>0$ and $\gamma_t'>1$. We show that both classes are subcritical, which Noy had conjectured for labeled graphs and which roughly means that large blocks (maximal connected parts with at least two vertices and no cut vertex) contribute exponentially little to the generating functions. The formulas then follow from theorems of Drmota, Fusy, Kang, Kraus and Rué. The main step is to cut a large block into two smaller ones; in the unlabeled case, blocks with few orbits of vertices under automorphisms are treated separately, by describing repeated parts only once. Lean checks our theorems, corollary, proposition and lemmas, assuming three published theorems where used.

This work has not yet been reviewed by experts. The proofs, Lean formalization, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build then takes about four minutes on two cores with 8 GB of memory. [Challenge.lean](lean/Challenge.lean) states the main results and the three published theorems, and the [Lean notes](lean/README.md) match them to the paper.

## Credits

Michael Drmota stated the conjecture on page 104 of [Asymptotic counting of some special unlabelled graph families](https://doi.org/10.4171/OWR/2026/2), on joint work with Jordi Castellví, Marc Noy and Clément Requilé: "It could be therefore conjectured that the number of unlabelled graphs or [sic] tree-width $\le t$ (for any given $t\ge1$) are asymptotically given by as [sic] $c_tn^{-5/2}\rho_t^n$ for some $c_t>0$ and some $\rho_t>1$."

Richard Otter [counted unlabeled trees](https://doi.org/10.2307/1969046) in 1948, the connected case of tree-width 1, and Edgar Palmer and Allen Schwenk [extended this to forests](https://doi.org/10.1016/0095-8956(79)90073-X) in 1979. Drmota, Éric Fusy, Mihyun Kang, Veronika Kraus and Juanjo Rué settled tree-width 2 in [Asymptotic study of subcritical graph classes](https://doi.org/10.1137/100790161) ([preprint](https://arxiv.org/abs/1003.4699)), and the asymptotic formulas here rest on two of their theorems. The random graphs are covered by a theorem of Konstantinos Panagiotou, Benedikt Stufler and Kerstin Weller, [Scaling limits of random graphs from subcritical classes](https://arxiv.org/abs/1411.1865). What is new here is the proof that graphs of bounded tree-width satisfy the assumptions of these theorems.

For larger tree-width, the earlier asymptotic results that we know of concern subclasses. Andrew Gainer-Dewar [counted](https://doi.org/10.37236/2615) unlabeled $k$-trees, the maximal graphs of tree-width $k$, for $k\ge3$, and gave a [simpler count](https://arxiv.org/abs/1309.1429) with Ira Gessel. Drmota and Emma Yu Jin found [their asymptotic number](https://doi.org/10.1007/s00453-015-0039-1). Castellví, Drmota, Noy and Requilé treated [labeled chordal graphs](https://arxiv.org/abs/2301.00194). Castellví and Requilé gave [equations for the connected unlabeled ones](https://hdl.handle.net/2117/439404), and an asymptotic formula for these, by Castellví, Drmota and Requilé, is announced in Drmota's report. The theorems here do not cover chordal graphs. They do settle the labeled case for every $t\ge1$, up to the values of the constants. For $t=1$, [Alfréd Rényi](https://static.renyi.hu/renyi_cikkek/1959_some_remarks_on_the_theory_of_trees.pdf#page=7) obtained the leading asymptotic and [Lajos Takács](https://doi.org/10.1137/0403050) gave an asymptotic expansion. The case $t=2$ was known from [Manuel Bodirsky, Omer Giménez, Mihyun Kang and Marc Noy](https://doi.org/10.1016/j.ejc.2007.04.011). Kuncheng Zou, Yuanhong Wang, Yi Chang, Yuyi Wang and Ondřej Kuželka, who [count labeled graphs of bounded tree-width exactly](https://arxiv.org/abs/2612.00871), describe it as open for tree-width at least 3.

Marc Noy's conjecture on subcritical classes is in the 2014 survey Random planar graphs and beyond. Agelos Georgakopoulos and Stephan Wagner [disproved one direction](https://arxiv.org/abs/1701.00973), and we know of no general proof of the other direction. Julien Baste, Marc Noy and Ignasi Sau [bounded the number of labeled graphs](https://arxiv.org/abs/1604.07273), and Andrew Staggs [announced a lower bound with a better dependence on the tree-width](https://doi.org/10.5281/zenodo.25400168) on December 18, 2026. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamBoundedTreewidth2026,
  author = {Graham, Peter},
  title = {{Proof of the conjecture stated by Drmota on counting unlabeled graphs of bounded tree-width}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/bounded-treewidth-v2/results/bounded-treewidth}},
  doi          = {10.5281/zenodo.25671752}
}
```
