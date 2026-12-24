import HypercubeGonality

/-!
The main statements of the paper, using the definitions in `HypercubeGonality.lean`
(standalone Lean 4.34.0, with no external dependencies and no Mathlib).
-/

namespace Challenge

open HypercubeGonality

/-- Theorem 1 (Divisorial gonality of the hypercube): for every `n ≥ 1`,
there is an effective divisor of degree `2^(n - 1)` and positive rank on `Q_n`,
and every divisor of positive rank on `Q_n` has degree at least `2^(n - 1)`. -/
theorem hypercube_gonality (n : Nat) (hn : n ≥ 1) :
    (∃ D : Divisor n, Effective D ∧ deg D = 2 ^ (n - 1) ∧ HasPositiveRank D) ∧
    (∀ D : Divisor n, HasPositiveRank D → deg D ≥ 2 ^ (n - 1)) :=
  van_dobben_de_bruyn_gijswijt_hypercube_gonality n hn

/-- Lemma 2 (Edge isoperimetry and cut dichotomy): for every `n ≥ 1` and
subset `S ⊆ V(Q_n)`, `|∂S| ≥ min(2|S|, 2^(n-1), 2(2^n - |S|))`, and if
`|∂S| < 2^(n-1)` then `4|S| < 2^n` or `4|S| > 3 * 2^n`. -/
theorem edge_isoperimetry_and_dichotomy (n : Nat) (hn : n ≥ 1) (S : Vertex n → Bool) :
    bdy S ≥ isoBound n (cardCube S) ∧
    (bdy S < 2 ^ (n - 1) → 4 * cardCube S < 2 ^ n ∨ 4 * cardCube S > 3 * 2 ^ n) :=
  ⟨edge_isoperimetric n hn S, fun hb => cut_dichotomy hn hb⟩

/-- Lemma 3 (Weighted burning closure): for every `n ≥ 1` and nonnegative chip
configuration `c : V(Q_n) → Nat` with total chips `< 2^(n-1)`, there is an empty
vertex `q` (`c q = 0`) whose Dhar burning closure satisfies `4 |B(c, q)| > 3 * 2^n`. -/
theorem weighted_burning_closure_lemma (n : Nat) (hn : n ≥ 1) (c : Vertex n → Nat)
    (hdeg : sumCubeNat n c < 2 ^ (n - 1)) :
    ∃ q : Vertex n, c q = 0 ∧ 4 * cardCube (burnClosure c q) > 3 * 2 ^ n :=
  weighted_burning_closure n hn c hdeg

/-! Small sanity checks on the definitions. -/

example : (allVerts 3).length = 8 := by decide
example : cardCube (n := 3) (fun _ => true) = 8 := by decide
example : bdy (n := 2) (fun v => v 0 && v 1) = 2 := by decide
example : deg (n := 2) (fun v => if v 0 == v 1 then 1 else 0) = 2 := by decide

end Challenge

/-- info: 'Challenge.hypercube_gonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.hypercube_gonality

/-- info: 'Challenge.edge_isoperimetry_and_dichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Challenge.edge_isoperimetry_and_dichotomy

/-- info: 'Challenge.weighted_burning_closure_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.weighted_burning_closure_lemma
