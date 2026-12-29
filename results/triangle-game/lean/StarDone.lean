import RegularCut
import StarWins

/-!
# Theorem C, without a hypothesis

`regular_cut` of `RegularCut.lean` gives `RegularPartition` with three parts at the start: `W`, `F \\ W` and the rest.
-/

namespace StarGame

open Finset
open scoped Classical

theorem regular_partition : RegularPartition := by
  intro K δ δ0
  obtain ⟨m, b', ε₀, n₀, b0, e0, key⟩ := RegCut.regular_cut.{0} K 3 (lt_min δ0 one_pos) (min_le_right δ 1)
  refine ⟨m, b', ε₀, b0, e0, n₀, fun n hn G d hG W F => ?_⟩
  set part : Fin n → Fin 3 := fun v => if v ∈ W then 0 else if v ∈ F then 1 else 2 with hp
  obtain ⟨cut, size, ins, rest, reg⟩ := key (Fin n) (fun i => if h : i < K then G ⟨i, h⟩ else fun _ => ∅)
    (fun i => if h : i < K then d ⟨i, h⟩ else 1) part (by rwa [Fintype.card_fin])
    (fun i hi => by simp only [hi, dite_true]; exact (hG _).1)
    (fun i hi => by simp only [hi, dite_true]; rw [Fintype.card_fin]; convert (hG ⟨i, hi⟩).2)
  rw [Fintype.card_fin] at rest size reg
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨cut, fun k hk => (size k hk).imp id And.left, fun k hk => ?_,
    rest.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0), fun i => ?_⟩
  · have mem : ∀ {v}, v ∈ ChanceTest.cls cut k ↔ cut v = k := fun {v} => by simp [ChanceTest.cls]
    have same : ∀ v w, v ∈ ChanceTest.cls cut k → w ∈ ChanceTest.cls cut k → part v = part w := fun v w hv hw =>
      ins v w (by rw [mem.1 hv]; exact hk) ((mem.1 hv).trans (mem.1 hw).symm)
    by_cases h1 : ∃ v ∈ ChanceTest.cls cut k, v ∈ W
    · obtain ⟨v, hv, vW⟩ := h1
      refine Or.inl fun w hw => ?_
      have := same v w hv hw
      by_contra wW
      by_cases wF : w ∈ F <;> simp [hp, vW, wW, wF] at this
    · push Not at h1
      refine Or.inr ⟨disjoint_right.2 h1, ?_⟩
      by_cases h2 : ∃ v ∈ ChanceTest.cls cut k, v ∈ F
      · obtain ⟨v, hv, vF⟩ := h2
        refine Or.inl fun w hw => ?_
        have := same v w hv hw
        by_contra wF
        simp [hp, h1 v hv, h1 w hw, vF, wF] at this
      · push Not at h2
        exact Or.inr (disjoint_left.2 h2)
  · have := reg i i.2
    simp only [i.2, dite_true] at this
    exact this.mono (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_left _ _) (hG i).1.le)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

/-- **Theorem C.** For every `β > 2` and `n` large, Breaker wins the triangle game on `n` vertices with every bias `q`
such that `q² ≥ β n`. No hypothesis is left. -/
theorem breaker_wins_all {β : ℝ} (hβ : 2 < β) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → β * n ≤ (q : ℝ) ^ 2 → BreakerWins n q :=
  breaker_wins regular_partition hβ

end StarGame
