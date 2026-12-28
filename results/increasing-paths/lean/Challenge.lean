import Mathlib
import IncreasingPaths

/-!
The two statements of the paper's theorem, written with Mathlib's definitions alone.

An ordering of the edges of the complete graph on `n` vertices is given by a function
`f : Sym2 (Fin n) → ℕ` that takes different values on different unordered pairs. A path is a
Mathlib walk `p` with `p.IsPath`, which means that no vertex is repeated. It is increasing if the
values of `f` along its edges, in the order of travel, are strictly increasing. Its length is its
number of edges.
-/

namespace Challenge

/-- **Theorem 1, the bound.** For every `n ≥ 16` some ordering of the edges of `K_n` has only
increasing paths of length at most `128 n log log n / log n`. -/
theorem increasing_path_le (n : ℕ) (hn : 16 ≤ n) :
    ∃ f : Sym2 (Fin n) → ℕ, Function.Injective f ∧
      ∀ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath → (p.edges.map f).Pairwise (· < ·) →
        (p.length : ℝ) ≤ 128 * n * Real.log (Real.log n) / Real.log n :=
  exists_ordering_increasing_path_le n hn

/-- **Theorem 1, no linear bound.** No `c > 0` is such that, for every `n ≥ 2`, every ordering of
the edges of `K_n` has an increasing path of length at least `c n`. -/
theorem no_linear_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : Sym2 (Fin n) → ℕ, Function.Injective f →
      ∃ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath ∧ (p.edges.map f).Pairwise (· < ·) ∧ c * n ≤ p.length :=
  no_linear_increasing_path

/-! Checks of the definitions. -/

/-- A path in `K_n` has fewer than `n` edges. -/
theorem length_lt {n : ℕ} {u v : Fin n} (p : (SimpleGraph.completeGraph (Fin n)).Walk u v)
    (hp : p.IsPath) : p.length < n := by
  simpa using hp.length_lt

/-- For `n ≥ 2` every ordering has an increasing path with one edge. -/
theorem exists_length_one {n : ℕ} (hn : 2 ≤ n) (f : Sym2 (Fin n) → ℕ) :
    ∃ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
      p.IsPath ∧ (p.edges.map f).Pairwise (· < ·) ∧ p.length = 1 := by
  have h : (SimpleGraph.completeGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp
  exact ⟨_, _, h.toWalk, SimpleGraph.Walk.IsPath.of_adj h, by simp, by simp⟩

/-- A path with two edges is increasing exactly when its second edge comes later. -/
theorem two_edges {n : ℕ} (f : Sym2 (Fin n) → ℕ) {u v w : Fin n}
    (h : (SimpleGraph.completeGraph (Fin n)).Adj u v)
    (h' : (SimpleGraph.completeGraph (Fin n)).Adj v w) :
    ((SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h' .nil)).edges.map f).Pairwise (· < ·) ↔
      f s(u, v) < f s(v, w) := by
  simp

end Challenge

/-- info: 'Challenge.increasing_path_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.increasing_path_le

/-- info: 'Challenge.no_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.no_linear_bound
