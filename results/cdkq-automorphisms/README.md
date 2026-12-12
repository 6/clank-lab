# Erskine's order conjecture for the automorphism group of CD(k,q) holds for odd prime powers q > 3

[![Checks](https://github.com/6/clank-lab/actions/workflows/cdkq-automorphisms.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cdkq-automorphisms.yml)

The [bipartite graphs](https://en.wikipedia.org/wiki/Bipartite_graph) $D(k, q)$ introduced by Felix Lazebnik and Vasiliy A. Ustimenko in 1995, and their connected components $CD(k, q)$ described with Andrew J. Woldar in 1995 and 1996, are standard algebraic examples of dense graphs of large [girth](https://en.wikipedia.org/wiki/Girth_(graph_theory)). For an integer $k \ge 3$ and an odd prime power $q = p^e$, each component $CD(k, q)$ is $q$-regular with $q^m$ points and $q^m$ lines, where $m = k - \lfloor (k-2)/4 \rfloor$. In a 2017 PhD thesis, Grahame Erskine constructed a group of [automorphisms](https://en.wikipedia.org/wiki/Graph_automorphism) of order $e q^{m+1}(q-1)^2$ preserving points and lines, together with an automorphism exchanging them when $k \not\equiv 3 \pmod 4$, computed $|\mathrm{Aut}(CD(k, q))|$ for small cases, and conjectured that for odd $q > 3$ there are no other automorphisms. The thesis and [Lazebnik and Wang's 2025 survey](https://arxiv.org/abs/2503.07915) print the case condition on $q$ instead of $k$; Erskine's table shows the condition on $k$ was meant. For $k = 3$ the group was already known (Viglione 2002; Cara, Rottey and Van de Voorde 2014). We prove the order conjecture for all $k \ge 3$ and odd $q > 3$. This answers Lazebnik and Wang's broader question (Problem 44 of the [published survey](https://doi.org/10.37236/14054)) only for odd $q > 3$, and Erskine's further claim that the group is regular on 3-arcs fails over extension fields; for example, $CD(4,9)$ has 3-arc stabilizers of order 2. A general determination remains open for $q = 3$ and for even $q \ge 4$, and computations confirm that the formula fails for some $k$ when $q = 3$ or $q = 4$. For $q = 2$ every $CD(k,2)$ is a cycle, whose length Cheng, Chen and Tang determined in 2014.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123005](https://doi.org/10.5281/zenodo.25123005)

## Abstract

We prove Erskine's 2017 conjecture on the automorphism groups of the Lazebnik–Ustimenko graphs for odd $q > 3$, with its congruence condition on $k$ (the printed conjecture puts it on $q$). Erskine constructed a group $K$ of automorphisms of the connected component $CD(k,q)$ preserving points and lines, and an automorphism exchanging points and lines when $k \not\equiv 3 \pmod 4$. We prove that for every $k \ge 4$ and odd $q > 3$ there are no others: every automorphism preserving points and lines lies in $K$, and none exchanges them when $k \equiv 3 \pmod 4$. The case $k = 3$ was known. So $|\mathrm{Aut}(CD(k,q))|$ is $|K| = e q^{m+1}(q-1)^2$ if $k \equiv 3 \pmod 4$ and $2|K|$ otherwise, where $q = p^e$ and $m = k - \lfloor (k-2)/4 \rfloor$. Here $D(k,q)$ is an explicit $q$-regular bipartite graph of large girth, and $CD(k,q)$ has $q^m$ points and $q^m$ lines. This answers Lazebnik and Wang's question on $\mathrm{Aut}(CD(k,q))$ only for odd $q > 3$. Erskine's further claim that the group is regular on 3-arcs fails over extension fields: in $CD(4,9)$ a nonidentity automorphism fixes an oriented path of three edges vertex by vertex. The proof uses coordinate automorphisms of Cheng, Tang and Wang, the component theory of Lazebnik, Ustimenko, Woldar and Viglione, the O'Nan–Scott theorem and Guralnick's classification of subgroups of prime-power index. Lean states the theorem and checks side lemmas only; programs check finite cases.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

From this folder, the finite checks need Python 3.10 or newer (standard library only) and a C++17 compiler (`g++`), taking about five seconds. The Lean package uses Elan and builds from pure Lean 4 core (no Mathlib download) in about ten seconds:

```sh
python3 -I checks/check.py
cd lean
lake build
```

Lean states the three parts of the main theorem (`ErskineGraph.SidePreservingOrder`, `ErskineGraph.BasePathRigidity`, `ErskineGraph.KGeneratorsAct`, `ErskineGraph.SidePreservingGeneration`, `ErskineGraph.SideSwapCriterion` and `ErskineGraph.ErskineConjecture`, restated in `lean/Challenge.lean`) without proving them, and checks the graph definition, neighbor uniqueness, $C_4$-freeness, and the arithmetic, combinatorial and Wenger-graph distance-6 side lemmas. The group-theoretic and graph-action arguments are written proofs in the paper. The C++ check computes $|\mathrm{Aut}(CD(k,q))|$ exactly for 17 cases with odd $q > 3$ and for the small-field counterexamples $CD(3,3)$, $CD(7,3)$, $CD(3,4)$ and $CD(4,4)$; the 20 of these 21 cases that are rows of Erskine's Table 7.1 agree with the printed orders ($CD(7,5)$ is not in the table). See the [checking notes](checks/README.md) and [Lean statements](lean/README.md).

## Credits

Felix Lazebnik and Vasiliy A. Ustimenko introduced the graphs $D(k, q)$ in 1995 and proved them edge-transitive, and with Andrew J. Woldar described the connected components $CD(k, q)$ and their invariants in 1995 and 1996; Felix Lazebnik and Raymond Viglione proved the component criterion for $q > 4$ and counted the components for every $q$ (2004). Vasiliy A. Ustimenko constructed an edge-regular group and described $CD(k, q)$ as a coset graph (2005, translated 2007). Felix Lazebnik, Shuying Sun and Ye Wang gave the polarity of $D(k, q)$ for even $k$ that our proof uses to exchange points and lines (2017). Felix Lazebnik and Raymond Viglione proved $D(3, q)$ semisymmetric for odd $q$ and identified $D(3,3)$ as the Gray graph (2002), using a uniqueness theorem of Malnič, Marušič and Wang. As recorded in Lazebnik and Wang's survey, Raymond Viglione described $\mathrm{Aut}(D(3, q))$ in a 2002 thesis, and Philippe Cara, Sara Rottey and Geertrui Van de Voorde determined the automorphism groups of the Wenger graphs, including $D(3,q)$ for odd $q \ge 5$, in 2014, so the case $k = 3$ of the theorem was known. Grahame Erskine constructed the group $K$ and the point–line exchange, proved transitivity on 3-paths starting at a point (also stated, as recorded in Lazebnik and Wang's survey, by Terlep and Williford, and by Sun), computed the small-case table and formulated the conjecture in a 2017 Open University PhD thesis. Felix Lazebnik and Ye Wang listed the conjecture and the automorphism-group problem as open in their 2025 survey.

Our commutator calculations build on the binary-string coordinates and the multiplicative and additive automorphisms $\theta_{x, \alpha}$ of Xiaoyan Cheng, Yuansheng Tang and Huaxiong Wang (2017), which extend automorphisms of $D(k, q)$ found by Lazebnik, Ustimenko and Woldar with Zoltán Füredi and Ákos Seress (multiplicative) and by Lazebnik and Ustimenko (additive), restated by Chen Zhang, Xiaoyan Cheng, Yuansheng Tang and Ming Xu (2026); Xiaoyan Cheng, Chen Zhang, Yuansheng Tang and Ming Xu (2026) combine known automorphisms to lift cycles. The elimination of non-affine primitive quotients uses the O'Nan–Scott theorem (Liebeck, Praeger and Saxl) and Robert M. Guralnick's 1983 classification of prime-power-index subgroups of finite simple groups. [Further credits](checks/README.md#further-credits) give full bibliographic references.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamCdkqAutomorphisms2026,
  author       = {Graham, Peter},
  title        = {{Erskine's order conjecture for the automorphism group of CD(k,q) holds for odd prime powers q > 3}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cdkq-automorphisms-v1/results/cdkq-automorphisms}},
  doi          = {10.5281/zenodo.25123005}
}
```
