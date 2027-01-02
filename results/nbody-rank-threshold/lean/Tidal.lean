import RankThreshold
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
noncomputable section
namespace RankThreshold

variable {n d : ℕ}

/-- Acceleration per unit source mass, with displacement pointing to the source. -/
def tidalKernel (u : Vec d) : Vec d := (1 / ‖u‖ ^ 3 : ℝ) • u

private theorem radial_coeff_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (1 / b ^ 3 - 1 / a ^ 3) * b ≤ 3 * (a - b) / b ^ 3 := by
  have ha := hb.trans_le hba
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (a - b))
    (show 0 ≤ 3 * a ^ 2 + 2 * a * b + b ^ 2 by positivity)]

private theorem tidalKernel_le_ordered {u v : Vec d} {R : ℝ}
    (hR : 0 < R) (hv : R ≤ ‖v‖) (hvu : ‖v‖ ≤ ‖u‖) :
    ‖tidalKernel u - tidalKernel v‖ ≤ 4 * ‖u - v‖ / R ^ 3 := by
  have hv' := hR.trans_le hv
  have hcoeff : 1 / ‖u‖ ^ 3 ≤ (1 / ‖v‖ ^ 3 : ℝ) := by gcongr
  have hdiff : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
  rw [show tidalKernel u - tidalKernel v =
      (1 / ‖u‖ ^ 3 : ℝ) • (u - v) - (1 / ‖v‖ ^ 3 - 1 / ‖u‖ ^ 3 : ℝ) • v by
    unfold tidalKernel
    rw [smul_sub, sub_smul, sub_sub_sub_cancel_right]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hcoeff)]
  calc
    _ ≤ 1 / ‖v‖ ^ 3 * ‖u - v‖ + 3 * (‖u‖ - ‖v‖) / ‖v‖ ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) (radial_coeff_le hv' hvu)
    _ ≤ 1 / ‖v‖ ^ 3 * ‖u - v‖ + 3 * ‖u - v‖ / ‖v‖ ^ 3 := by gcongr
    _ = 4 * ‖u - v‖ / ‖v‖ ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- Both endpoints need to be separated from the source. No segment condition is needed. -/
theorem tidalKernel_sub_le {u v : Vec d} {R : ℝ}
    (hR : 0 < R) (hu : R ≤ ‖u‖) (hv : R ≤ ‖v‖) :
    ‖tidalKernel u - tidalKernel v‖ ≤ 4 * ‖u - v‖ / R ^ 3 := by
  rcases le_total ‖v‖ ‖u‖ with h | h
  · exact tidalKernel_le_ordered hR hv h
  · rw [norm_sub_rev, norm_sub_rev u]
    exact tidalKernel_le_ordered hR hu h

/-- Difference of the accelerations due to all bodies outside the pair. -/
def tidalAccel (m : Fin n → ℝ) (z : State n d) (i j : Fin n) : Vec d :=
  ∑ k, if k = i ∨ k = j then 0 else
    m k • (tidalKernel (z.1 k - z.1 i) - tidalKernel (z.1 k - z.1 j))

theorem force_sub_eq_tidal (m : Fin n → ℝ) (z : State n d) {i j : Fin n} (hij : i ≠ j) :
    force m z i - force m z j =
      tidalAccel m z i j - (m i + m j) • tidalKernel (z.1 i - z.1 j) := by
  have flip : tidalKernel (z.1 j - z.1 i) = -tidalKernel (z.1 i - z.1 j) := by
    unfold tidalKernel
    rw [norm_sub_rev, ← neg_sub (z.1 i) (z.1 j), smul_neg]
  have scale (a : ℝ) (u : Vec d) : (a / ‖u‖ ^ 3) • u = a • tidalKernel u := by
    rw [tidalKernel, smul_smul, ← mul_div_assoc, mul_one]
  unfold force tidalAccel
  rw [← Finset.sum_sub_distrib, add_smul]
  generalize hK : tidalKernel (z.1 i - z.1 j) = K at *
  have single (l : Fin n) : m l • K = ∑ k : Fin n, if k = l then m l • K else 0 := by
    simp
  rw [single i, single j, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k
    simp [hij, hij.symm, scale, hK]
  by_cases hj : k = j
  · subst k
    simp [hij, hij.symm, scale, flip]
  simp [hi, hj, Ne.symm hi, Ne.symm hj, scale, smul_sub]

theorem tidalAccel_le {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {z : State n d} {i j : Fin n} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ k, k ≠ i → k ≠ j → R ≤ ‖z.1 k - z.1 i‖ ∧ R ≤ ‖z.1 k - z.1 j‖) :
    ‖tidalAccel m z i j‖ ≤ 4 * (∑ k, m k) * ‖z.1 i - z.1 j‖ / R ^ 3 := by
  unfold tidalAccel
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, m k * (4 * ‖z.1 i - z.1 j‖ / R ^ 3) := by
      apply Finset.sum_le_sum
      intro k _
      have hk := hm k
      split
      · rw [norm_zero]
        positivity
      · next h =>
          obtain ⟨hi, hj⟩ := hsep k (fun he => h (.inl he)) (fun he => h (.inr he))
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
          apply mul_le_mul_of_nonneg_left _ hk.le
          simpa only [sub_sub_sub_cancel_left, norm_sub_rev (z.1 j) (z.1 i)] using
            tidalKernel_sub_le hR hi hj
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem binding_derivative_aux {q v : ℝ → Vec d} {t a b : ℝ} {A : Vec d}
    (ha : 0 < a) (hb : 0 < b) (hne : q t ≠ 0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (A - (a + b) • tidalKernel (q t)) t) :
    HasDerivAt (fun s => a * b / ‖q s‖ - (a * b / (2 * (a + b))) * ‖v s‖ ^ 2)
      (-(a * b / (a + b)) * ⟪v t, A⟫) t := by
  have hr := norm_pos_iff.mpr hne
  have hs := hq.norm_sq.sqrt (pow_ne_zero 2 hr.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hp := (hasDerivAt_const t (a * b)).fun_div hs hr.ne'
  have hk := hv.norm_sq.const_mul (a * b / (2 * (a + b)))
  convert hp.sub hk using 1
  rw [inner_sub_right, real_inner_smul_right, tidalKernel, real_inner_smul_right,
    real_inner_comm (v t) (q t)]
  have hab : 0 < a + b := add_pos ha hb
  field_simp
  ring

/-- The mutual acceleration cancels the derivative of the potential energy. -/
theorem hasDerivAt_binding {m : Fin n → ℝ} {x : ℝ → State n d} {t : ℝ} {i j : Fin n}
    (hm : ∀ k, 0 < m k) (hx : Solves m x t) (hij : i ≠ j) :
    HasDerivAt (fun s => binding m (x s) i j)
      (-(m i * m j / (m i + m j)) * ⟪(x t).2 i - (x t).2 j, tidalAccel m (x t) i j⟫) t := by
  have hq : HasDerivAt (fun s => (x s).1) (x t).2 t :=
    by simpa using hx.2.hasFDerivAt.fst.hasDerivAt
  have hv : HasDerivAt (fun s => (x s).2) (force m (x t)) t :=
    by simpa using hx.2.hasFDerivAt.snd.hasDerivAt
  have hdq := (hasDerivAt_pi.mp hq i).sub (hasDerivAt_pi.mp hq j)
  have hdv := (hasDerivAt_pi.mp hv i).sub (hasDerivAt_pi.mp hv j)
  rw [force_sub_eq_tidal m (x t) hij] at hdv
  exact binding_derivative_aux (q := fun s => (x s).1 i - (x s).1 j)
    (v := fun s => (x s).2 i - (x s).2 j) (hm i) (hm j)
    (sub_ne_zero.mpr (hx.1.ne hij)) hdq hdv

private theorem four_mul_reduced_mass_le {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {i j : Fin n} (hij : i ≠ j) :
    4 * (m i * m j / (m i + m j)) ≤ ∑ k, m k := by
  calc
    _ ≤ m i + m j := by
      rw [← mul_div_assoc, div_le_iff₀ (add_pos (hm i) (hm j))]
      nlinarith only [sq_nonneg (m i - m j)]
    _ = ∑ k ∈ ({i, j} : Finset (Fin n)), m k := by simp [hij]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => (hm k).le)

/-- Uniform in the distinct pair. Only the distances from i and j to third bodies
are constrained, and only at the time at which the derivative is taken. -/
theorem abs_deriv_binding_le {m : Fin n → ℝ} {x : ℝ → State n d} {t : ℝ} {i j : Fin n}
    (hm : ∀ k, 0 < m k) (hx : Solves m x t) (hij : i ≠ j) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ k, k ≠ i → k ≠ j →
      R ≤ ‖(x t).1 k - (x t).1 i‖ ∧ R ≤ ‖(x t).1 k - (x t).1 j‖) :
    |deriv (fun s => binding m (x s) i j) t| ≤
      (∑ k, m k) ^ 2 * ‖(x t).2 i - (x t).2 j‖ * ‖(x t).1 i - (x t).1 j‖ / R ^ 3 := by
  have hμ := div_pos (mul_pos (hm i) (hm j)) (add_pos (hm i) (hm j))
  have hM : 0 ≤ ∑ k, m k := Finset.sum_nonneg fun k _ => (hm k).le
  rw [(hasDerivAt_binding hm hx hij).deriv, abs_mul, abs_neg, abs_of_pos hμ]
  have hA := tidalAccel_le (z := x t) (i := i) (j := j) hm hR hsep
  calc
    _ ≤ (m i * m j / (m i + m j)) *
        (‖(x t).2 i - (x t).2 j‖ *
          (4 * (∑ k, m k) * ‖(x t).1 i - (x t).1 j‖ / R ^ 3)) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hA (norm_nonneg _))) hμ.le
    _ = (4 * (m i * m j / (m i + m j))) * (∑ k, m k) *
        ‖(x t).2 i - (x t).2 j‖ * ‖(x t).1 i - (x t).1 j‖ / R ^ 3 := by ring
    _ ≤ _ := by
      rw [sq]
      gcongr
      exact four_mul_reduced_mass_le hm hij

#print axioms tidalKernel_sub_le
#print axioms force_sub_eq_tidal
#print axioms hasDerivAt_binding
#print axioms abs_deriv_binding_le

end RankThreshold
