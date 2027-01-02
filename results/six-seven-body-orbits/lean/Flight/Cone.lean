import Flight.Departure
import Flight.Scales

/-! # From total spin and a hard pair to the outgoing cone -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter
open scoped RealInnerProductSpace

variable [Setting]

def minor (x y : Space) (i j : Fin Setting.d) := x i * y j - y i * x j

lemma minor_bound (x y : Space) (i j : Fin Setting.d) :
    |minor x y i j| ≤ 2 * (‖x‖ * ‖y‖) := by
  have ha (z : Space) (k : Fin Setting.d) : |z k| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add (mul_le_mul (ha x i) (ha y j) (abs_nonneg _) (norm_nonneg _))
    ((mul_le_mul (ha y i) (ha x j) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

lemma gram (y p : Space) :
    ∑ i, ∑ j, (minor y p i j)^2 = 2 * ((‖y‖ * ‖p‖)^2 - ⟪y,p⟫^2) := by
  have he (x z : Space) :
      ∑ i, ∑ j, x i ^ 2 * z j ^ 2 = ‖x‖^2 * ‖z‖^2 := by
    rw [← Finset.sum_mul_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hc : ∑ i, ∑ j, y i * p i * (y j * p j) = ⟪y,p⟫^2 := by
    rw [← Finset.sum_mul_sum, PiLp.inner_apply, sq]
    simp only [Real.inner_apply]
  have hi (i j : Fin Setting.d) : (minor y p i j)^2 =
      y i ^ 2 * p j ^ 2 + p i ^ 2 * y j ^ 2 - 2 * (y i * p i * (y j * p j)) := by
    unfold minor
    ring
  simp only [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), he, hc]
  ring

lemma projection {x px y p : Space} {B L : ℝ}
    (hspin : ∀ i j, |minor x px i j + minor y p i j| ≤ L)
    (hx : ‖x‖ * ‖px‖ ≤ B)
    (hr : 0 < ⟪x,px⟫ + ⟪y,p⟫)
    (hb : B ≤ ‖y‖ * ‖p‖ / 2)
    (hl : (Setting.d : ℝ) * (L + 2 * B) ≤ ‖y‖ * ‖p‖ / 2) :
    ‖y‖ * ‖p‖ / 2 ≤ ⟪y,p⟫ := by
  have he (i j : Fin Setting.d) : |minor y p i j| ≤ L + 2 * B := by
    have ht := abs_sub (minor x px i j + minor y p i j) (minor x px i j)
    rw [add_sub_cancel_left] at ht
    linarith [minor_bound x px i j, hspin i j]
  have hs : (∑ i, ∑ j, (minor y p i j)^2) ≤
      ∑ _i : Fin Setting.d, ∑ _j : Fin Setting.d, (L + 2 * B)^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he i j) _
  rw [gram] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hB := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hx
  have hL : 0 ≤ L := by
    have : Nonempty (Fin Setting.d) := ⟨⟨0, by have := Setting.two_le; omega⟩⟩
    obtain ⟨i⟩ := this
    exact (abs_nonneg _).trans (hspin i i)
  have h2 := pow_le_pow_left₀ (by positivity) hl 2
  have hlower : -(‖y‖ * ‖p‖ / 2) < ⟪y,p⟫ := by
    linarith [abs_real_inner_le_norm x px, le_abs_self ⟪x,px⟫]
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hlower), sq_nonneg (‖y‖ * ‖p‖)]

variable {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma S_le (q : Config (Fin n)) : d.S hm q ≤
    Real.sqrt (d.mx hm).μ * ‖d.x q‖ + Real.sqrt (d.my hm).μ * ‖d.y hm q‖ := by
  rw [Triple.S, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Triple.Ssq, add_sq, mul_pow, mul_pow, Real.sq_sqrt (d.mx hm).μ_pos.le,
    Real.sq_sqrt (d.my hm).μ_pos.le]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

/-- The cone, uniformly over the outgoing window. The scale at which it
holds may depend on the fixed triple, masses and constants. -/
theorem eventual_projection (hα : α = 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ z : FullPhase (Fin n), Function.Injective z.1 → outgoing hm c C v d z →
      s n v ≤ 2 * Real.sqrt (d.my hm).μ * ‖d.y hm z.1‖ ∧
      ‖d.y hm z.1‖ * ‖d.p hm z.2‖ / 2 ≤ ⟪d.y hm z.1, d.p hm z.2⟫ := by
  let A := Real.sqrt (d.mx hm).μ
  let D := Real.sqrt (d.my hm).μ
  let K := Real.sqrt (2 * (d.mx hm).μ * (m d.i * m d.j)^2 / c)
  have hA : 0 < A := Real.sqrt_pos.mpr (d.mx hm).μ_pos
  have hD : 0 < D := Real.sqrt_pos.mpr (d.my hm).μ_pos
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let L := K + (Setting.d : ℝ) * (C + 2*K)
  filter_upwards [binary_small n (2*A*(m d.i*m d.j)/c),
    lam_small n (4*D*L/c), eventually_ge_atTop 1] with v hx hl hv z hf ho
  have hv' : 0 < v := zero_lt_one.trans_le hv
  obtain ⟨_,hr,hs,_,_,hspin,_,he,hp,_⟩ := ho
  obtain ⟨hb,hu⟩ := hard_pair d hm hα hf hv' hc he
  have he' : 2*A*‖d.x z.1‖ ≤ s n v := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*A)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) hx
  have hy : s n v ≤ 2*D*‖d.y hm z.1‖ := by
    have h := hs.trans (S_le d hm z.1)
    change s n v ≤ A*_ + D*_ at h
    linarith
  have ht : L * lam n v ≤ ‖d.y hm z.1‖ * ‖d.p hm z.2‖ / 2 := by
    have hc' : 4*D*L * lam n v ≤ s n v * speedCut v * c := by
      rw [div_mul_eq_mul_div] at hl
      exact (div_le_iff₀ hc).mp hl
    have hsp : 0 < speedCut v := Real.rpow_pos_of_pos hv' _
    have h := mul_le_mul hy hp (mul_pos hc hsp).le (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*D)
    linarith
  have hk : K/v ≤ K * lam n v := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inverse_le_lam n hv) hK
  have hm' : 0 ≤ lam n v := (inv_nonneg.mpr hv'.le).trans (inverse_le_lam n hv)
  have hn : 0 ≤ (Setting.d : ℝ) := by positivity
  refine ⟨hy, projection hspin hu hr (hk.trans (le_trans ?_ ht)) (le_trans ?_ ht)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm'
  unfold L
  linarith [mul_le_mul_of_nonneg_left hk hn, mul_nonneg hK hm']

end SixSeven.Flight
