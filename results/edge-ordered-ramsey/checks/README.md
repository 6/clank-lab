# Constants and further reading

The proof gives the constant $C=30000\cdot71500000\cdot(2\cdot10^7+2)$, about
$4.3\cdot10^{19}$. No attempt was made to make it small. It appears in the proof of
`FoxLi.universal_host` in `lean/FoxLi/Main.lean`.

Theorem 2(c) has the smaller exponent $85800000000n$ for $n\ge12500000$, because less padding is
needed when $d=n-1$.

Choongbum Lee, *Ramsey numbers of degenerate graphs*,
[doi:10.4007/annals.2017.185.3.2](https://doi.org/10.4007/annals.2017.185.3.2), proves the
conjecture of Burr and Erdős that Ramsey numbers of $d$-degenerate graphs without an
order grow linearly in the number of vertices for each fixed $d$.

Martin Balko and Jelena Glišić, *On edge-ordered Ramsey numbers of hypergraphs*,
[arXiv:2610.39653](https://arxiv.org/abs/2610.39653), bound the edge-ordered Ramsey numbers
of hypergraphs by a power of the ordinary ones.

Yanyan Song and Yaping Mao, *On the size edge-ordered Ramsey numbers of graphs*,
[arXiv:2512.21647](https://arxiv.org/abs/2512.21647), study the least number of edges, in
place of vertices, of a graph with the same property.
