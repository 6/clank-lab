import ThresholdAudit
import MakerWinsAudit
import StarDoneAudit

/-! Theorem 1. Maker moves first. The newest move comes first in a history.
`after` starts with no Maker edges and every edge free. On each turn it adds
Maker's edge, removes it from the free graph, then removes the reply.
`Legal` requires each Maker edge to have been free when played. -/
namespace TriangleGame
open PlainGame Filter Topology

def wins (n q : ℕ) : Prop :=
  ∃ σ : List (Fin n × Fin n) → Finset (Sym2 (Fin n)),
    (∀ m h, σ (m :: h) ⊆ freePairs (take (after σ h) m) ∧
      (σ (m :: h)).card = min q (freePairs (take (after σ h) m)).card) ∧
    ∀ h, Legal σ h → (after σ h).maker.CliqueFree 3

theorem upper {β : ℝ} (hβ : 2 < β) :
    ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → β * n ≤ (q : ℝ) ^ 2 → wins n q :=
  StarGame.breaker_wins_all hβ

theorem threshold {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ,
    ((√2 + ε) * √n ≤ q → wins n q) ∧ ((q : ℝ) ≤ (√2 - ε) * √n → ¬ wins n q) :=
  StarGame.threshold hε

theorem limit :
    Tendsto (fun n : ℕ => ((sInf {q : ℕ | wins n q} : ℕ) : ℝ) / √n) atTop (𝓝 √2) :=
  StarGame.bias_tendsto

theorem main :
    (∀ β : ℝ, 2 < β → ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → β * n ≤ (q : ℝ) ^ 2 → wins n q) ∧
    Tendsto (fun n : ℕ => ((sInf {q : ℕ | wins n q} : ℕ) : ℝ) / √n) atTop (𝓝 √2) :=
  ⟨fun _ h => upper h, limit⟩

/-- info: 'TriangleGame.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleGame.main

example (n q : ℕ) : wins n q ↔ StarGame.BreakerWins n q := Iff.rfl

example (n : ℕ) (σ : PlainGame.Strategy (Fin n)) : Legal σ [] := by
  simp [Legal]

end TriangleGame
