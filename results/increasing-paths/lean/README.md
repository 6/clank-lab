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
| Theorem 1(a) | `Challenge.increasing_path_le` | `Challenge.lean` |
| Theorem 1(b) | `Challenge.no_linear_bound` | `Challenge.lean` |
| Lemma 2 | `Lemmas.expected_paths_le` | `Lemmas.lean` |
| Lemma 3 | `Lemmas.bipartite_labeling` | `Lemmas.lean` |

The statements of Theorem 1 use Mathlib's definitions only. The vertices of the complete graph are
the elements of `Fin n`, and `Sym2 (Fin n)` is the set of unordered pairs. An ordering of
the edges is a function `f` from these pairs to the natural numbers that takes each value
at most once. The elements of `Sym2 (Fin n)` include the pair of each vertex with itself, which is not an edge
and plays no role, since no path uses it.

A path is a `Walk` with `IsPath`, so it repeats no vertex. `(p.edges.map f).Pairwise (· < ·)`
says that the values of `f` increase strictly along the path, and `p.length` is the number of
edges. `Real.log` is the natural logarithm.

The first statement gives an ordering in which every increasing path has length at most
$128n\log\log n/\log n$. This is the bound on $f(K_n)$, the largest length that every ordering
allows. The second says that no $c>0$ works for all $n\ge2$ and all orderings.

The lemmas are stated with a few definitions of our own, which `Lemmas.lean` explains. The random
labeling of Lemma 2 is uniform on a finite nonempty set, and both sides of its bound are multiplied by
the size of this set.

Three small theorems test the definitions: `length_lt` (a path in $K_n$ has fewer than $n$ edges),
`exists_length_one` (for $n\ge2$ every ordering has an increasing path with one edge) and
`two_edges` (a path with two edges is increasing exactly when its second edge comes later).

## Axioms

The build checks that all four statements use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. No cited theorem is assumed.

## Where the steps are

All files are in `IncreasingPaths`.

| Step | File | Lean |
|---|---|---|
| Labels, increasing paths, the bound `psi` on the exponent | `Defs.lean` | `Inc`, `paths`, `psi`, `Family` |
| Random permutations that keep two sets apart (Lemma 2) | `Step.lean` | `goodPerms_card` |
| The induction step of Lemma 2 | `Step.lean` | `familyStep` |
| From a small expected number to a labeling of $K_{m,m}$ (Lemma 3) | `Rest.lean` | `firstMoment` |
| From $K_m$ and $K_{m,m}$ to $K_{2m}$ | `Rest.lean` | `glue` |
| From labels with ties to orderings, and to Mathlib's walks | `Rest.lean` | `transfer` |
| No linear bound | `Main.lean` | `no_linear_increasing_path` |
| The bound with the constant 128 | `Rate.lean` | `exists_ordering_increasing_path_le` |

`Inputs` in `Defs.lean` lists the steps as named statements, and `inputs` in `Main.lean` proves
all of them, so nothing is assumed.

The proof is the one in the paper. The vertices of $K_{m,m}$ are pairs of a side and an element of `X k`,
a set with $2^k$ elements. Part (b) is proved in `Main.lean` without the constant.
