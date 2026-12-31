import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The maximum principle for the truncated convolution inequality. -/

namespace Graham.Pollard

/-- A positive deficit would allow two competitors with weight shifted by the
same small amount in opposite directions and at least the same mean deficit.
The perturbation ε w² makes the improvement strict and uniform near the
supremum. In particular, the space of competitors need not be compact. -/
theorem nonpos_of_split {X : Type*} (w D : X → ℝ)
    (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ x, D x ≤ 1)
    (split : ∀ x s, 0 < s → s ≤ D x → ∃ y z,
      w y = w x - s ∧ w z = w x + s ∧ 2 * D x ≤ D y + D z)
    (x₀ : X) : D x₀ ≤ 0 := by
  by_contra! hp
  let ε := D x₀ / 4
  have hε : 0 < ε := by unfold ε; linarith
  let E := fun x => D x + ε * (w x) ^ 2
  have hE (x : X) : E x ≤ D x + ε := by
    have h := mul_nonneg (hw x).1 (sub_nonneg.mpr (hw x).2)
    exact add_le_add_right (mul_le_of_le_one_right hε.le (by nlinarith)) _
  have hb : BddAbove (Set.range E) :=
    ⟨1 + ε, by rintro _ ⟨x, rfl⟩; exact (hE x).trans (by linarith [hD x])⟩
  let M := sSup (Set.range E)
  have bound (x : X) : E x ≤ M := le_csSup hb (Set.mem_range_self x)
  have hM : 4 * ε ≤ M := by
    apply le_trans _ (bound x₀)
    change 4 * ε ≤ D x₀ + ε * (w x₀) ^ 2
    linarith [show 4 * ε = D x₀ by unfold ε; ring, mul_nonneg hε.le (sq_nonneg (w x₀))]
  have gap : 0 < min ε (ε ^ 3) := lt_min hε (pow_pos hε 3)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup
    (show (Set.range E).Nonempty from ⟨_, Set.mem_range_self x₀⟩)
    (show M - min ε (ε ^ 3) < M from sub_lt_self M gap)
  have big : ε ≤ D x := by linarith [hE x, min_le_left ε (ε ^ 3)]
  obtain ⟨y, z, hy, hz, hd⟩ := split x ε hε big
  have better : 2 * E x + 2 * ε ^ 3 ≤ E y + E z := by
    dsimp only [E]
    rw [hy, hz]
    linarith
  linarith [bound y, bound z, min_le_right ε (ε ^ 3)]

end Graham.Pollard
