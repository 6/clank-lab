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
| Theorem 1 | `ExactChords.chi_bounded` | `Challenge.lean` |
| The same bound for every induced subgraph | `ExactChords.chi_bounded_induced` | `Challenge.lean` |

```lean
theorem chi_bounded (k : ℕ) (hk : 4 ≤ k) :
    ∃ F : ℕ → ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (∀ (v : V) (p : G.Walk v v), p.IsCycle →
        {e | e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ p.support) ∧ e ∉ p.edges}.ncard ≠ k) →
      G.chromaticNumber ≤ F G.cliqueNum
```

Every notion in the statement is Mathlib's. A chord of the cycle `p` is an edge of
`G` with both ends on `p` that `p` does not use, and the set of chords is written out
in the theorem. `F` depends on `k` only: it is chosen before the vertex type `V` and
the graph `G`. Two examples in `Challenge.lean` test the definition of a chord. The
4-cycle through all vertices of the complete graph on four vertices has exactly two
chords, and a triangle has none.

## Axioms

The build checks that both theorems use no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

Inside the proof, a path or a cycle is a list of vertices. `Ind G l` says that `l` is
an induced path, `Pth G l` that it is a path, `HasCyc G k` that some cycle has exactly
`k` chords, and `Colb G S c` that the subgraph induced on `S` can be colored with `c`
colors. `Kd` is the type of the two kinds of blocks, with constructors `t1` and `t2`.

| Step | Lean | File |
|---|---|---|
| Edge counts and induced paths | `E_append`, `ind_join` | `Basic` |
| Leading a path into a set of large chromatic number | `bridge` | `Sets` |
| Distance levels and parents | `levels`, `link_path` | `Sets` |
| Entering a path at the last neighbor but one | `pr_rule` | `PathLemma` |
| Adjacent and nonadjacent parents at two stages | `pc0`, `pc1`, `pc2` | `PathLemma` |
| There is always a block | `path_lemma` | `Extract` |
| The chain of blocks | `chain_exists` | `Chain` |
| Paths across a block and their chords | `t1_full`, `t2_two`, `t2_three` | `Routes` |
| Paths that start or end inside a detour | `le_t1`, `re_t1`, `le_t2`, `re_t2` | `Close` |
| Closing through one parent | `cyc_via`, `through` | `Close`, `Window` |
| Closing through the levels above | `close_top` | `Close` |
| Blocks with no neighbor of the parent outside the detours | `offpath`, `clean_window` | `Close`, `Window` |
| Blocks of type 1 with exactly one neighbor in each detour | `good_window` | `Window` |
| Two parents, for odd `k` | `two_parents` | `Bound` |
| A long chain gives the cycle | `cycle_of_chain` | `Bound` |
| Bound when all neighborhoods have bounded chromatic number | `bound_nbhd` | `Bound` |
| Induction on the clique number | `colb_bnd` | `Bound` |
| Lists of vertices and Mathlib's closed walks | `walk_of_hasCyc`, `colorable_of_colb` | `Translate` |
