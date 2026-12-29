import PlainGame
import LemmaTwo

/-!
# The winning strategy: the statement, and the regular partition

Definitions only.
-/

namespace StarGame

open Finset
open scoped Classical

/-- Breaker wins the triangle game on `n` vertices with bias `q`: he has a strategy that keeps the rules, and after every
legal play against it Maker's graph has no triangle. -/
def BreakerWins (n q : ℕ) : Prop := ∃ σ : PlainGame.Strategy (Fin n), PlainGame.Obeys q σ ∧
  ∀ h, PlainGame.Legal σ h → (PlainGame.after σ h).maker.CliqueFree 3

/-- **The regular partition,** for graphs without dense spots. No game here. `G i` are `K` directed graphs on `n` vertices,
given by the out-neighbours; each has at most `d i (|S| |C| + ε₀ n²)` edges from `S` to `C`, for any two sets. `W` and `F`
are any two sets. One cut of the vertices into `V_0, …, V_m` serves for all: each class `k ≥ 1` is empty or has at least
`b' n` vertices; it lies inside `W`, or outside `W` and then inside `F` or outside `F`; `V_0` has at most `δ n` vertices;
and for each `i` all pairs of classes `k ≥ 1`, outside pairs of area at most `δ n²`, are `δ`-regular with error `δ · d i`.
Here `m`, `b' > 0`, `ε₀ > 0` and `n₀` depend on `K` and `δ` only. Proved in `StarDone.lean` (`regular_partition`). -/
def RegularPartition : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∃ (m : ℕ) (b' ε₀ : ℝ), 0 < b' ∧ 0 < ε₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : Fin K → Fin n → Finset (Fin n)) (d : Fin K → ℝ),
      (∀ i, 0 < d i ∧ Chance.Sparse (G i) (d i) (ε₀ * (n : ℝ) ^ 2)) → ∀ W F : Finset (Fin n),
        ∃ cut : Fin n → Fin (m + 1),
          (∀ k ≠ 0, ChanceTest.cls cut k = ∅ ∨ b' * n ≤ ((ChanceTest.cls cut k).card : ℝ)) ∧
          (∀ k ≠ 0, ChanceTest.cls cut k ⊆ W ∨ (Disjoint W (ChanceTest.cls cut k) ∧
            (ChanceTest.cls cut k ⊆ F ∨ Disjoint (ChanceTest.cls cut k) F))) ∧
          ((ChanceTest.cls cut 0).card : ℝ) ≤ δ * n ∧
          ∀ i, ChanceTest.RegularCut cut (G i) δ (δ * d i) (δ * (n : ℝ) ^ 2)

end StarGame
