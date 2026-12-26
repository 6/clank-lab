import CommonDisk.Main
import CommonDisk.Finite

/-!
The results of the paper, stated with Mathlib definitions only. The plane is `ℂ`, `volume` is
Lebesgue measure (area), `Metric.ball c ρ` is the open disk with center `c` and radius `ρ`, and
`{z | s < v.re * z.re + v.im * z.im}` with `v ≠ 0` is a general open half-plane. `Finset ℂ` is the
type of finite sets of points, and `Set.ncard` counts the points of a finite set.
-/

open MeasureTheory Real

/-- Theorem 1. -/
theorem Challenge.no_common_disk {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧
      Bornology.IsBounded A ∧ Bornology.IsBounded B ∧
      0 < volume A ∧ 0 < volume B ∧
      (∀ (c : ℂ) (ρ : ℝ),
        ¬ (volume (Metric.ball c ρ ∩ A) = ENNReal.ofReal α * volume A ∧
          volume (Metric.ball c ρ ∩ B) = ENNReal.ofReal α * volume B)) ∧
      (∀ (v : ℂ) (s : ℝ), v ≠ 0 →
        ¬ (volume ({z : ℂ | s < v.re * z.re + v.im * z.im} ∩ A) =
            ENNReal.ofReal α * volume A ∧
          volume ({z : ℂ | s < v.re * z.re + v.im * z.im} ∩ B) =
            ENNReal.ofReal α * volume B)) :=
  _root_.no_common_disk h0 h1

/-- info: 'Challenge.no_common_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.no_common_disk

/-- Corollary 2. -/
theorem Challenge.no_common_circle {k : ℕ} (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ B₁ B₂ : Finset ℂ, B₁.card = k*n ∧ B₂.card = k*n ∧
      ∀ (c : ℂ) (ρ : ℝ),
        ¬ ((Metric.ball c ρ ∩ B₁).ncard = n ∧ (Metric.ball c ρ ∩ B₂).ncard = n) :=
  _root_.no_common_circle hk

/-- info: 'Challenge.no_common_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.no_common_circle

/-- Lemma 3, with `T t = arccos t / π`. In Mathlib `arccos t` is `π` for `t < -1` and `0` for
`t > 1`. -/
theorem Challenge.three_circles {α a b : ℝ} (h0 : 0 < α) (h1 : α < 1/2)
    (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (haκ : cos (π*α) ≤ a)
    (hPQ : α * ((1 - a^2)/a) = (1-α) * ((b^2-1)/b))
    (h01 : (b - cos (π*α))/(b^2-1) < (a + cos (π*α))/(1-a^2))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < (a + cos (π*α))/(1-a^2)) :
    α * (arccos ((cos (π*α) - x*(1-a^2))/a) / π) +
      (1-α) * (arccos ((cos (π*α) + x*(b^2-1))/b) / π) < α := by
  have := circles_lt h0 h1 ha0 ha1 hb1 haκ hPQ h01 hx0 hx1
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ pi_pos]
  exact this

/-- info: 'Challenge.three_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.three_circles

/-- Lemma 4, with `T t = arccos t / π`. -/
theorem Challenge.stable_bound {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ a b δ ε β : ℝ, 0 < ε ∧ ε < a ∧ a + ε < 1 ∧ 1 < b - ε ∧ 0 < δ ∧ δ < α ∧
      α - δ ≤ β ∧ β < α ∧
      ∀ a' b' : ℝ, |a'-a| < ε → |b'-b| < ε → ∀ x y : ℝ, 0 ≤ x → cos (π*α) ≤ x + y →
        (α-δ) * (arccos ((x*a'^2+y)/a') / π) + (1-α+δ) * (arccos ((x*b'^2+y)/b') / π) ≤ β := by
  obtain ⟨a, b, δ, ε, m, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := core h0 h1
  refine ⟨a, b, δ, ε, m/π, h2, h3, h4, h5, h6, h7, (le_div_iff₀ pi_pos).2 h9,
    (div_lt_iff₀ pi_pos).2 h8, fun a' b' ha hb x y hx hxy => ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (h a' b' ha hb x y hx hxy) pi_pos.le

/-- info: 'Challenge.stable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.stable_bound
