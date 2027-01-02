import Common.Ending
import NBody.Conserved
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A virial estimate based at time zero. Using the full inertia includes
translation and gives a direct bound on the uncentered positions. -/
noncomputable section
namespace SixSeven
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {q u : ℝ → Config (Fin n)}
    {I : Set ℝ} {t E : ℝ}

lemma grav_radial (hα : α = 1) (x : Space) : ⟪grav x,x⟫ = -newton x := by
  by_cases hx : x = 0
  · simp [hx,newton_zero,grav_zero]
  rw [grav,real_inner_smul_left,real_inner_self_eq_norm_sq,hα,one_mul,
    show (1:ℝ)+2 = 1 + ↑(2:ℕ) by norm_num,rpow_shift (norm_pos_iff.mpr hx),
    newton,hα,neg_neg]

lemma potential_virial (hα : α = 1) (x : Config (Fin n)) :
    mixed m (force m x) x = potential m x := by
  have h := internal_work m x x
  simp only [grav_radial hα,mul_neg,Finset.sum_neg_distrib] at h
  unfold potential
  linarith

lemma inertia_deriv (hr : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => inertia m (q s)) (2*mixed m (q t) (u t)) t := by
  rw [mixed, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (hr.position t ht) i).norm_sq.const_mul (m i) using 1
  ring

lemma mixed_deriv (hα : α = 1) (hr : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => mixed m (q s) (u s))
      (kinetic m (u t) + totalEnergy m (q t) (u t)) t := by
  rw [totalEnergy,← potential_virial hα, kinetic,mixed,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h₁ := hasDerivAt_pi.mp (hr.position t ht) i
  have h₂ := hasDerivAt_pi.mp (hr.velocity t ht) i
  refine ((h₁.inner ℝ h₂).const_mul (m i)).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq,real_inner_comm (q t i)]
  ring

theorem virial (hα : α = 1) (hm : ∀ i, 0 < m i) (ht : 0 ≤ t)
    (hr : Regular m q u (Icc 0 t)) (he : -E ≤ totalEnergy m (q 0) (u 0)) :
    inertia m (q t) ≤ inertia m (q 0) + 2*t*mixed m (q t) (u t) + E*t^2 := by
  let f := fun s => 2*s*mixed m (q s) (u s) + E*s^2 - inertia m (q s)
  let g := fun s => 2*s*(kinetic m (u s) + totalEnergy m (q s) (u s) + E)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt f (g s) s := by
    have h := hasDerivAt_id' s
    refine ((((h.const_mul 2).fun_mul (mixed_deriv hα hr hs)).fun_add
      ((h.pow 2).const_mul E)).fun_sub (inertia_deriv hr hs)).congr_deriv ?_
    unfold g
    ring
  have hmon : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have hst := interior_subset hs
    refine mul_nonneg (mul_nonneg zero_le_two hst.1) ?_
    rw [hr.conserve_energy hst]
    linarith [kinetic_nonneg hm (u s)]
  have h := hmon (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [f] at h
  linarith

end SixSeven
