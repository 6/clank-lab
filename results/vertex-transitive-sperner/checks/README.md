# Checking the counterexample

The single entry point is `python3 -I checks/check.py` from the result folder. Python 3.10 or newer and its standard library suffice; `requirements.txt` records that no packages are needed. The entry point runs each checker in a separate interpreter. Neither checker imports the other, and neither imports a search program.

## The certificate

`data/certificate.json` describes the graph $G=Q_3[K_2]$ of the paper. Vertex $v=2x+b$, for $x\in\lbrace 0,\dots,7\rbrace$ read as a three-bit cube vertex and $b\in\lbrace 0,1\rbrace$, is the twin $b$ over cube vertex $x$. The paper uses the same numbering. The file holds:

* `edges`: the 56 edges, as sorted pairs;
* `independent_layers`: for each size $r$ from 0 to 16, the sorted list of every independent set of that size, each as a 16-bit mask (bit $v$ set when vertex $v$ is in the set);
* `antichain`: the 80 sets of the antichain, as masks;
* `translations`: for each $a\in\lbrace 0,\dots,7\rbrace$ and $t\in\lbrace 0,1\rbrace$, the permutation $2x+b\mapsto 2(x\oplus a)+(b\oplus t)$ of the vertices, where $\oplus$ is bitwise exclusive or.

## The two checkers

* `checker_a.py` recomputes adjacency from the coordinates, compares the edge list, and enumerates the subsets of each size $r$ with `itertools.combinations`, $65{,}536$ subsets in all. Each layer it computes must equal the certificate's list exactly. It checks that the antichain members are independent and pairwise incomparable, and that they are exactly the independent triples and the pairs over antipodal cube vertices. It checks the layer counts 1, 16, 64, 64, 32 and that 80 exceeds every layer. Last, it checks each translation for adjacency and non-adjacency on all 256 ordered vertex pairs, compares it with its formula, and checks that the translations map every vertex to every vertex.
* `checker_b.py` was written separately, from the statement and the certificate format, without reading `checker_a.py`. It visits every integer from 0 to 65,535 once as the mask of a subset, tests independence from the definition, and compares the resulting layers with the certificate's lists. It then makes the same antichain, layer-gap and symmetry checks in its own code. It checks adjacency preservation for all 16 permutations before it reads their labels.

Neither checker uses the lifting lemma of the paper or any symmetry to reduce the enumeration. All arithmetic is exact. Correctness rests on the two Python programs and the Python runtime, and on reading the certificate as described above. There is no Lean formalization.

## Altered certificates

Each checker must reject each file in `data/corruptions/` for a stated reason:

| File | Alteration | Checker A reason | Checker B reason |
|---|---|---|---|
| `missing-independent-set.json` | the empty set is removed from layer 0 | `independent_layer_cover` | `INDEPENDENT_LAYER_COVER` |
| `invalid-antichain-member.json` | the twin pair $\lbrace 0,1\rbrace$ (mask 3) is added to the antichain | `antichain_member_not_independent` | `ANTICHAIN_MEMBER_NOT_INDEPENDENT` |
| `nonautomorphism-permutation.json` | the images of vertices 0 and 2 are swapped in the first translation | `automorphism_adjacency` | `ADJACENCY_PRESERVATION` |
| `duplicate-antichain-member.json` | an antichain member is listed twice | `mask_order_or_duplicate` | `SCHEMA_SORTED_UNIQUE` |

## Building the paper

The paper needs a standard TeX Live installation with `amsmath`, `amsthm`, `geometry`, `tikz` and `hyperref`. Build it with `latexmk -pdf paper.tex` in `paper/`.

## Further credits

The conjecture is Conjecture 9 of [Victor Falgas-Ravry, *Sperner's problem for G-independent families*](https://doi.org/10.1017/S0963548314000558), Combinatorics, Probability and Computing 24 (2015), 528–550; the paper's statement and section numbers refer to [arXiv:1302.6039v2](https://arxiv.org/abs/1302.6039v2), Section 1.2, which also asks for the largest antichain in general as Problem 6. The same section gives Conjecture 10, for paths, and Example 7, a family of complete multipartite graphs whose largest antichain is much larger than every layer. Theorem 11 there bounds the path case up to a constant factor. Section 4 settles the paths $P_n$ with $n<11$.

[Gérard Cohen, Emanuela Fachini and János Körner, *Skewincidence*](https://doi.org/10.1109/TIT.2011.2161753), IEEE Transactions on Information Theory 57 (2011), 7313–7316, bounded the largest antichain for paths and, in Section 4 of [arXiv:1003.3986v1](https://arxiv.org/abs/1003.3986v1), asked for its exact value.

[Adam Zsolt Wagner, *Refuting conjectures in extremal combinatorics via linear programming*](https://doi.org/10.1016/j.jcta.2019.105130), Journal of Combinatorial Theory, Series A 169 (2020), 105130, Section 2.2 of [arXiv:1903.05495v1](https://arxiv.org/abs/1903.05495v1), verified the path conjecture for $n\le 24$ and restated the vertex-transitive conjecture. Wagner also observed that the same integer-programming formulation can be set up to test any given graph; the rank restriction displayed there is for paths.

Falgas-Ravry's section of the [problem collection from the 2014 Mittag-Leffler program *Graphs, Hypergraphs, and Computing*](https://arxiv.org/abs/1511.00270v1), compiled by Klas Markström, Section 4.4, asks for conditions sufficient for equality or near equality between the largest antichain and the largest layer (Question 4.7) and conjectures equality for cycles and paths (Conjecture 4.8). The graph here is neither a cycle nor a path.

[Jason I. Brown, Carl A. Hickman and Richard J. Nowakowski, *The independence fractal of a graph*](https://doi.org/10.1016/S0095-8956(02)00014-X), Journal of Combinatorial Theory, Series B 87 (2003), 209–230, Theorem 1.1, prove $I(G[H],x)=I(G,I(H,x)-1)$ for independence polynomials; with $`H=K_2`$ this gives the doubling of layer counts in Lemma 4 of the paper. [Jason Brown and Richard Hoshino, *Independence polynomials of circulants with an application to music*](https://doi.org/10.1016/j.disc.2008.05.003), Discrete Mathematics 309 (2009), 2292–2304, use the clique case $`I(G[K_m],x)=I(G,mx)`$ in the proof of their Theorem 2.3.
