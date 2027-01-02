import Flight.Cone
import NBody.Lifetime

/-!
# Radial growth of the two-body comparison

Use relative velocity here. Energy and the derivative of the radial
product give a direct convexity proof on each compact prefix. In particular
the growth estimate does not presume global existence.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

lemma nondecreasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ D, HasDerivAt f D t ∧ 0 ≤ D) : f a ≤ f b := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (deriv f t) t ∧ 0 ≤ deriv f t := by
    obtain ⟨D,hD,h₀⟩ := h t ht
    rw [hD.deriv]
    exact ⟨hD,h₀⟩
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

variable [Setting]

structure Reference (M : ℝ) (Y U : ℝ → Space) (I : Set ℝ) : Prop where
  pos : ∀ t ∈ I, HasDerivAt Y (U t) t
  vel : ∀ t ∈ I, HasDerivAt U ((-M) • grav (Y t)) t
  free : ∀ t ∈ I, Y t ≠ 0

namespace Reference
variable {M T t : ℝ} {Y U : ℝ → Space} {I : Set ℝ}

lemma mono (h : Reference M Y U I) {J : Set ℝ} (hj : J ⊆ I) : Reference M Y U J :=
  ⟨fun s hs => h.pos s (hj hs), fun s hs => h.vel s (hj hs), fun s hs => h.free s (hj hs)⟩

lemma conserved (h : Reference M Y U (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖U t‖^2 + 2*M*newton (Y t) = ‖U 0‖^2 + 2*M*newton (Y 0) := by
  apply stationary (f := fun s => ‖U s‖^2 + 2*M*newton (Y s)) ht.1
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  refine ((h.vel s hs').norm_sq.fun_add
    ((newton_deriv (h.pos s hs') (h.free s hs')).const_mul (2*M))).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_comm]
  ring

lemma growth_deriv (h : Reference M Y U (Icc 0 T)) (hα : α = 1) (hM : 0 < M)
    (he : 4*M ≤ ‖Y 0‖ * ‖U 0‖^2) (ht : t ∈ Icc 0 T) :
    ∃ D, HasDerivAt (fun s => ⟪Y s,U s⟫) D t ∧ ‖U 0‖^2/2 ≤ D := by
  have h₀ := norm_pos_iff.mpr (h.free 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
  have ht' := norm_pos_iff.mpr (h.free t ht)
  have hE := h.conserved ht
  simp only [newton, hα, Real.rpow_neg_one] at hE
  refine ⟨_, (h.pos t ht).inner ℝ (h.vel t ht), ?_⟩
  have hg : ⟪Y t, grav (Y t)⟫ = ‖Y t‖⁻¹ := by
    rw [grav, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hα, one_mul, show (1:ℝ)+2 = 1+(2:ℕ) by norm_num, rpow_shift ht', Real.rpow_neg_one]
  rw [real_inner_smul_right, hg, real_inner_self_eq_norm_sq]
  have hB : 4*M * ‖Y 0‖⁻¹ ≤ ‖U 0‖^2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h₀, mul_comm (‖U 0‖^2)]
    exact he
  linarith [mul_pos hM (inv_pos.mpr ht')]

theorem growth (h : Reference M Y U (Icc 0 T)) (hα : α = 1) (hM : 0 < M)
    (he : 4*M ≤ ‖Y 0‖ * ‖U 0‖^2) (hc : ‖Y 0‖ * ‖U 0‖ / 2 ≤ ⟪Y 0,U 0⟫)
    (ht : 0 ≤ T) : (‖Y 0‖ + T * ‖U 0‖)/2 ≤ ‖Y T‖ := by
  have hd (t : ℝ) (h' : t ∈ Icc 0 T) : ‖Y 0‖ * ‖U 0‖ / 2 + t * (‖U 0‖^2/2) ≤ ⟪Y t,U t⟫ := by
    have hh := nondecreasing (f := fun s => ⟪Y s,U s⟫ - s * (‖U 0‖^2/2)) h'.1 (by
      intro s hs
      obtain ⟨D,hD,hb⟩ := h.growth_deriv hα hM he (Icc_subset_Icc_right h'.2 hs)
      exact ⟨_, hD.fun_sub ((hasDerivAt_id' s).mul_const _), by linarith⟩)
    linarith
  let f := fun s => ‖Y s‖^2 - ((‖Y 0‖ + s * ‖U 0‖)/2)^2
  have hh := nondecreasing (f := f) ht (by
    intro s hs
    have hD := ((((hasDerivAt_id' s).mul_const ‖U 0‖).const_add ‖Y 0‖).div_const 2).pow 2
    refine ⟨_, (h.pos s hs).norm_sq.fun_sub hD, ?_⟩
    norm_num
    nlinarith [hd s hs, mul_nonneg hs.1 (sq_nonneg ‖U 0‖),
      mul_nonneg (norm_nonneg (Y 0)) (norm_nonneg (U 0))]
    )
  unfold f at hh
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖Y 0‖]) (norm_nonneg _)

end Reference
end SixSeven.Flight
