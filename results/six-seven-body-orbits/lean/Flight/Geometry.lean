import Flight.Jacobi
import Flight.OuterBound

/-! # Uniform separation on the entire visit slab -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set
open scoped Topology

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma center_shift (M : PairMass) (x y a : Space) :
    M.center (x-a) (y-a) = M.center x y - a := by
  rw [← M.center_sub, show M.center a a = a by simp [PairMass.center]]

lemma centered_inertia (q : Config (Fin n)) :
    m d.i * ‖q d.i - d.cm hm q‖^2 + m d.j * ‖q d.j - d.cm hm q‖^2 +
      m d.k * ‖q d.k - d.cm hm q‖^2 = d.Ssq hm q := by
  have he := triple_inertia d hm (fun i => q i - d.cm hm q)
  simp only [Triple.Ssq, Triple.cm, Triple.g, Triple.x, Triple.y, center_shift,
    sub_sub_sub_cancel_right, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at he
  exact he

lemma center_dist {q : Config (Fin n)} {i : Fin n} (hi : ¬d.Outside i) :
    Real.sqrt (m i) * ‖q i - d.cm hm q‖ ≤ d.S hm q := by
  rw [Triple.S, ← Real.sqrt_sq (norm_nonneg (q i - d.cm hm q)), ← Real.sqrt_mul (hm i).le]
  apply Real.sqrt_le_sqrt
  rw [← centered_inertia]
  have h (j : Fin n) := mul_nonneg (hm j).le (sq_nonneg ‖q j - d.cm hm q‖)
  unfold Triple.Outside at hi
  have ht : i = d.i ∨ i = d.j ∨ i = d.k := by tauto
  rcases ht with rfl | rfl | rfl <;> linarith [h d.i, h d.j, h d.k]

omit [Setting] in
lemma gamma_lt_a (n : ℕ) : gamma n < a n := by
  unfold gamma a
  split <;> norm_num

omit [Setting] in
include hm in
lemma eventual_separation :
    ∀ᶠ v in atTop, ∀ i, 2 * s n v ≤ Real.sqrt (m i) * (qScale n v / 2) := by
  refine eventually_all.mpr fun i => ?_
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr (gamma_lt_a n))
  have hp := Real.sqrt_pos.mpr (hm i)
  filter_upwards [ht.eventually_lt_const (show 0 < Real.sqrt (m i) / 4 by positivity),
    eventually_gt_atTop 0] with v he hv
  have hs : s n v = v ^ (-(a n - gamma n)) * qScale n v := by
    rw [s, qScale, ← Real.rpow_add hv]
    ring_nf
  rw [hs]
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv _
  linarith [mul_lt_mul_of_pos_right he hq]

lemma half_separated {v Q : ℝ} {q : Config (Fin n)}
    (he : ∀ i, 2 * s n v ≤ Real.sqrt (m i) * (qScale n v / 2))
    (hs : d.S hm q ≤ 2 * s n v) (hQ : qScale n v ≤ Q) :
    ∀ i, ¬d.Outside i → ‖q i - d.cm hm q‖ ≤ Q/2 := by
  intro i hi
  exact ((le_of_mul_le_mul_left ((center_dist d hm hi).trans (hs.trans (he i)))
    (Real.sqrt_pos.mpr (hm i))).trans (by gcongr))

def variationCost (m : Fin n → ℝ) (C v Q : ℝ) : ℝ :=
  16 * (∑ i, m i)^2 * C / (v * Q^2)

lemma normalized_work (hα : α = 1) {v Q C : ℝ} (hv : 0 < v)
    (he : ∀ i, 2 * s n v ≤ Real.sqrt (m i) * (qScale n v / 2))
    {q u : ℝ → Config (Fin n)} {I : Set ℝ} {t : ℝ}
    (hr : Regular m q u I) (ht : t ∈ I)
    (hs : d.S hm (q t) ≤ 2 * s n v) (hQ : qScale n v ≤ Q)
    (hd : d.Qge hm (q t) Q) (hu : d.OuterBound hm (u t) (C*v)) :
    ∃ D, HasDerivAt (fun τ => d.Hstar hm (q τ) (u τ) / v^2) D t ∧
      ‖D‖ ≤ variationCost m C v Q := by
  have h₀ : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hv _) hQ
  refine ⟨_, (Hstar_deriv d hm hr ht h₀ hd).div_const _, ?_⟩
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg v), Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (outerWork_bound d hm hα h₀ hd hu
    (half_separated d hm he hs hQ)) (sq_nonneg v)).trans_eq ?_
  unfold variationCost
  field_simp

end SixSeven.Flight
