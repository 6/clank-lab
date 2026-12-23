# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

| Paper | Lean | File |
|---|---|---|
| Theorem 1(a) | `EdgeRamsey.conjecture82` | `Challenge.lean` |
| Theorem 1(b) | `EdgeRamsey.one_host` | `Challenge.lean` |
| Theorem 2(a) | `EdgeRamsey.universalNumber_le` | `Challenge.lean` |
| Theorem 2(b) | `EdgeRamsey.le_universalNumber` | `Challenge.lean` |
| Theorem 2(c) | `EdgeRamsey.universalNumber_le_large` | `Challenge.lean` |
| The bound of Theorem 2(a) for a single graph | `EdgeRamsey.edgeRamsey_le` | `Challenge.lean` |
| Theorem 1 with orders given by numbers | `FoxLi.fox_li`, `FoxLi.universal_host` | `FoxLi/Main.lean` |

A graph on `n` vertices is Mathlib's `SimpleGraph (Fin n)`, and `H.edgeSet` is its set
of edges. An order on the edges is a `LinearOrder` on this set. `Degenerate H d` says
that every nonempty induced subgraph of `H` has a vertex of degree at most `d`.
`H.Copy G` is Mathlib's type of injective maps from the vertices of `H` to those of `G`
that send edges to edges, and `f.toHom.mapEdgeSet e` is the image of the edge `e`.

`Arrows G oG H oH` says that for every coloring of the edges of `G` with two colors some
copy of `H` has all its edges in one color and in the order `oH`. `hosts H oH` is the set
of the numbers of vertices of all such `(G, oG)`, and `edgeRamsey H oH` is its infimum.
Lean gives an empty set the infimum 0, so `conjecture82` also states that `hosts H oH` is
not empty.

`Universal G oG n` says that for every coloring of the edges of `G` with two colors there is
one color in which `G` contains a copy of every graph on `n` vertices with every order of its
edges. This is Fox and Li's Definition 8.1 for the family of all edge-ordered graphs on `n`
vertices. `universalHosts n` is the set of the numbers of vertices of all such `(G, oG)`, and
`universalNumber n`, the paper's $u(n)$, is its infimum. `universalNumber_le` also states that
the set is not empty. Part (b), $u(n)\ge n^{n/5}$, is stated as `n ^ n ≤ universalNumber n ^ 5`.
It comes from `factorial_le`, which is Fox and Li's count: a graph on `N` vertices in
`universalHosts n` satisfies $\binom n2!\le N^n$.

Three small theorems test the definitions: `le_of_mem_hosts` (a host has at least as many
vertices as the graph), `degenerate_of_le` (every graph on at most `d + 1` vertices is
`d`-degenerate) and `not_degenerate_top` (the complete graph on `d + 2` vertices is not).

## Axioms

The build checks that the eight theorems in the table use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

All files are in `FoxLi`.

| Step | Files |
|---|---|
| Rectangles, cut decomposition, inheritance | `Cut`, `Inherit`, `Inherit2` |
| Transport kernels | `Kernel` |
| Many factors moved by one choice | `Swap` |
| The embedding, its potential and one step | `Arena`, `Average`, `Average2`, `Embed` |
| Trees of cuts and the walk | `Tree`, `Refine`, `Walk` |
| One color and its parts | `Parts` |
| The ordered complete graph | `Rand`, `Labels`, `Sets`, `Levels`, `Host` |
| Weights inside a part, assembly | `Rows`, `Build`, `Assemble` |
| Constants | `Depth`, `Params`, `NumsProof`, `Nums2`, `HostNums` |
| Conclusion | `Core`, `Main` |
