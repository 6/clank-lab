import Hurwitz.Cover

/-! Growth of a primitive near a point and at infinity; an entire function of linear growth. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Mean value inequality along a segment of the real parameter, with a comparison function. -/
lemma norm_le_of_deriv_le {g g' : ℝ → V} {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (h0 : ‖g a‖ ≤ B a) (h : ∀ t ∈ Icc a b, ‖g' t‖ ≤ B' t) : ‖g b‖ ≤ B b := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g) (f' := g') (B := B) (B' := B')
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => h t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hab)

/-- The derivative along a vertical or horizontal line. -/
lemma hasDerivAt_line {F : ℂ → V} {y : V} {z w : ℂ} {t : ℝ} (h : HasDerivAt F y (z + t * w)) :
    HasDerivAt (fun t : ℝ => F (z + t * w)) (w • y) t := by
  have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * w) w t := by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const w).const_add z
  exact h.scomp t h1

/-- Growth near a point: `(log)`, in the form `‖F‖ ^ k * ‖z - p‖ → 0`. -/
lemma growth_near {F y : ℂ → V} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hF : ∀ z : ℂ, 0 < σ * z.im → HasDerivAt F (y z) z) {p : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ z : ℂ, z ≠ p → ‖z - p‖ < ρ → ‖y z‖ * ‖z - p‖ ≤ 1) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ ∀ z : ℂ, 0 < σ * z.im → ‖z - p‖ < r → ‖F z‖ ^ k * ‖z - p‖ ≤ ε := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖(σ : ℂ) * I‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  set T := ρ / 4 with hT
  have hT0 : 0 < T := by positivity
  -- a bound at the top of the paths
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall ((p : ℂ) + T * (σ * I)) (T / 2), ‖F z‖ ≤ M := by
    refine (isCompact_closedBall _ _).exists_bound_of_continuousOn fun z hz => ?_
    refine (hF z ?_).continuousAt.continuousWithinAt
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := (abs_im_le_norm _).trans hz
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im] at h1
    have h2 := abs_le.1 h1
    rcases hσ with rfl | rfl <;> simp at h2 ⊢ <;> linarith
  -- the logarithmic bound
  have hlog : ∀ z : ℂ, 0 < σ * z.im → ‖z - p‖ < T / 2 →
      ‖F z‖ ≤ M + 2 * (Real.log (2 * T) + Real.log ‖z - p‖⁻¹) := by
    intro z hz hzr
    have hzp : z ≠ p := by rintro rfl; simp at hz
    set r := ‖z - p‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hzp)
    have hdist : ∀ t : ℝ, 0 ≤ t → (r + t) / 2 ≤ ‖z + t * (σ * I) - p‖ := by
      intro t ht
      have h1 : r ^ 2 + t ^ 2 ≤ ‖z + t * (σ * I) - p‖ ^ 2 := by
        rw [hr, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, sub_re, add_re, mul_re]
        have : 0 ≤ t * (σ * z.im) := by positivity
        have h2 : (t * σ) ^ 2 = t ^ 2 := by rw [mul_pow, sq σ, hσ2, mul_one]
        nlinarith
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      nlinarith [sq_nonneg (r - t)]
    have key := norm_le_of_deriv_le (V := V) (a := 0) (b := T)
      (g := fun t => F (z + t * (σ * I)) - F z) (g' := fun t => ((σ : ℂ) * I) • y (z + t * (σ * I)))
      (B := fun t => 2 * (Real.log (r + t) - Real.log r)) (B' := fun t => 2 * (1 / (r + t))) hT0.le
      (fun t ht => (hasDerivAt_line (hF _ (by
        have := ht.1
        have h3 : σ * (z + t * (σ * I)).im = σ * z.im + t := by
          rcases hσ with rfl | rfl <;> simp; ring
        rw [h3]; linarith))).sub_const _)
      (fun t ht => by
        have h1 : HasDerivAt (fun t => r + t) 1 t := by simpa using (hasDerivAt_id t).const_add r
        exact ((h1.log (by linarith [ht.1])).sub_const _).const_mul 2)
      (by simp)
      (fun t ht => by
        have h1 := hdist t ht.1
        have h2 : 0 < (r + t) / 2 := by linarith [ht.1]
        have h3 : ‖z + t * (σ * I) - p‖ < ρ := by
          calc ‖z + t * (σ * I) - p‖ = ‖(z - p) + t * (σ * I)‖ := by ring_nf
            _ ≤ r + t := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
            _ < ρ := by linarith [ht.2]
        have h4 := hy _ (fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith) h3
        rw [norm_smul, hσn, one_mul]
        calc ‖y (z + t * (σ * I))‖ ≤ 1 / ‖z + t * (σ * I) - p‖ := by
              rwa [le_div_iff₀ (h2.trans_le h1)]
          _ ≤ 1 / ((r + t) / 2) := one_div_le_one_div_of_le h2 h1
          _ = _ := by field_simp)
    have h1 : ‖F (z + T * (σ * I))‖ ≤ M := by
      refine hM _ ?_
      rw [mem_closedBall, dist_eq_norm]
      have : z + T * (σ * I) - (p + T * (σ * I)) = z - p := by ring
      rw [this]; exact hzr.le
    have h2 : Real.log (r + T) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    calc ‖F z‖ = ‖F (z + T * (σ * I)) - (F (z + T * (σ * I)) - F z)‖ := by rw [sub_sub_cancel]
      _ ≤ M + 2 * (Real.log (r + T) - Real.log r) := (norm_sub_le _ _).trans (add_le_add h1 key)
      _ ≤ _ := by rw [Real.log_inv]; linarith
  -- powers of logarithms
  have ho : (fun x : ℝ => (M + 2 * (Real.log (2 * T) + Real.log x)) ^ k) =o[atTop] fun x => x := by
    have h1 : (fun x : ℝ => M + 2 * (Real.log (2 * T) + Real.log x)) =O[atTop] Real.log := by
      have h2 : (fun _ : ℝ => M + 2 * Real.log (2 * T)) =O[atTop] Real.log :=
        (Asymptotics.isLittleO_const_left.2 (Or.inr
          (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).isBigO
      refine (h2.add ((Asymptotics.isBigO_refl Real.log atTop).const_mul_left 2)).congr_left ?_
      intro x; ring
    exact (h1.pow k).trans_isLittleO Real.isLittleO_pow_log_id_atTop
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((Asymptotics.isLittleO_iff.1 ho) hε)
  refine ⟨min (T / 2) (max X 1)⁻¹, by positivity, fun z hz hzr => ?_⟩
  have hzp : z ≠ p := by rintro rfl; simp at hz
  have hr0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzp)
  have h1 := hlog z hz (hzr.trans_le (min_le_left _ _))
  have h2 : X ≤ ‖z - p‖⁻¹ := by
    have := (lt_inv_comm₀ hr0 (by positivity)).1 (hzr.trans_le (min_le_right _ _))
    exact (le_max_left _ _).trans this.le
  have h3 := hX _ h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)] at h3
  calc ‖F z‖ ^ k * ‖z - p‖ ≤ (ε * ‖z - p‖⁻¹) * ‖z - p‖ := by
        gcongr
        refine le_trans ?_ ((le_abs_self _).trans h3)
        gcongr
    _ = ε := by field_simp

/-- Along a vertical ray `F` follows the model up to a logarithm. -/
lemma ray_bound {F y : ℂ → V} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hF : ∀ z : ℂ, 0 < σ * z.im → HasDerivAt F (y z) z) {s : ℝ} {v : V} {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) (hy : ∀ z : ℂ, R < ‖z‖ → ‖y z - powb (s - 1 : ℝ) z • (s : ℂ) • v‖ * ‖z‖ ≤ C) :
    ∃ A, 0 ≤ A ∧ ∀ t : ℝ, R + 1 ≤ t →
      ‖F (t * (σ * I)) - powb s (t * (σ * I)) • v‖ ≤ A + C * Real.log t := by
  have hσn : ‖(σ : ℂ) * I‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have him : ∀ t : ℝ, σ * ((t : ℂ) * (σ * I)).im = t := by
    intro t; rcases hσ with rfl | rfl <;> simp
  let g : ℝ → V := fun t => F (0 + t * (σ * I)) - powb s (0 + t * (σ * I)) • v
  refine ⟨‖g (R + 1)‖, norm_nonneg _, fun t ht => ?_⟩
  have key := norm_le_of_deriv_le (V := V) (a := R + 1) (b := t) (g := g)
    (g' := fun t => ((σ : ℂ) * I) • (y (0 + t * (σ * I)) -
      powb (s - 1 : ℝ) (0 + t * (σ * I)) • (s : ℂ) • v))
    (B := fun t => ‖g (R + 1)‖ + C * (Real.log t - Real.log (R + 1))) (B' := fun t => C * (1 / t)) ht
    (fun t ht => by
      have h0 : 0 < t := by linarith [ht.1]
      have h1 : 0 < σ * ((0 : ℂ) + t * (σ * I)).im := by rw [zero_add, him]; exact h0
      have h2 : ((0 : ℂ) + t * (σ * I)).im ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
      have h3 := (hF _ h1).sub ((powb_hasDerivAt s (Or.inl h2)).smul_const v)
      have h4 := hasDerivAt_line h3
      refine h4.congr_deriv ?_
      congr 2
      rw [smul_smul, mul_comm]; push_cast; rfl)
    (fun t ht => by
      have h0 : 0 < t := by linarith [ht.1]
      have := ((hasDerivAt_id t).log h0.ne').sub_const (Real.log (R + 1))
      exact (this.const_mul C).const_add _)
    (by simp)
    (fun t ht => by
      have h0 : 0 < t := by linarith [ht.1]
      have hn : ‖(0 : ℂ) + t * (σ * I)‖ = t := by
        rw [zero_add, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      have h1 := hy (0 + t * (σ * I)) (by rw [hn]; linarith [ht.1])
      rw [hn] at h1
      rw [norm_smul, hσn, one_mul, mul_one_div, le_div_iff₀ h0]
      exact h1)
  simp only [g, zero_add] at key ⊢
  refine key.trans ?_
  have : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  nlinarith [mul_nonneg hC this]

/-- Growth at infinity on a half-plane. -/
lemma growth_infty {F y : ℂ → V} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hF : ∀ z : ℂ, 0 < σ * z.im → HasDerivAt F (y z) z) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {v : V}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hy : ∀ z : ℂ, R < ‖z‖ → ‖y z - powb (s - 1 : ℝ) z • (s : ℂ) • v‖ * ‖z‖ ≤ C) :
    ∃ A R', 0 ≤ A ∧ 1 ≤ R' ∧ ∀ z : ℂ, 0 < σ * z.im → R' < ‖z‖ → ‖F z‖ ≤ A * ‖z‖ ^ s := by
  obtain ⟨A, hA, hray⟩ := ray_bound hσ hF hC hR hy
  have hσn : ‖(σ : ℂ) * I‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set L := (s * ‖v‖ + C) * (1 / 2) ^ (s - 1) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨A + C / s + ‖v‖ + L * 2, 2 * R + 2, by positivity, by linarith, fun z hz hzR => ?_⟩
  set r := ‖z‖ with hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrs : 1 ≤ r ^ s := Real.one_le_rpow hr1 hs.le
  set w : ℂ := r * (σ * I) with hw
  have hwn : ‖w‖ = r := by
    rw [hw, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hwi : σ * w.im = r := by rw [hw]; rcases hσ with rfl | rfl <;> simp
  have h1 : ‖F w‖ ≤ (A + C / s + ‖v‖) * r ^ s := by
    have h2 := hray r (by linarith)
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact hr0)
    have h3 : ‖powb s w • v‖ = r ^ s * ‖v‖ := by rw [norm_smul, norm_powb s hw0, hwn]
    have h4 : Real.log r ≤ r ^ s / s := Real.log_le_rpow_div hr0.le hs
    calc ‖F w‖ = ‖(F w - powb s w • v) + powb s w • v‖ := by rw [sub_add_cancel]
      _ ≤ (A + C * Real.log r) + r ^ s * ‖v‖ := (norm_add_le _ _).trans (add_le_add h2 h3.le)
      _ ≤ (A * r ^ s + C * (r ^ s / s)) + r ^ s * ‖v‖ := by
          gcongr; nlinarith
      _ = _ := by ring
  have hseg : ∀ u ∈ segment ℝ z w, 0 < σ * u.im ∧ r / 2 ≤ ‖u‖ := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have e1 : (a • z + b • w).im = a * z.im + b * w.im := by simp
    have e2 : (a • z + b • w).re = a * z.re := by
      have : w.re = 0 := by rw [hw]; simp
      simp [this]
    constructor
    · rw [e1, mul_add]
      have h5 : σ * (a * z.im) = a * (σ * z.im) := by ring
      have h6 : σ * (b * w.im) = b * r := by rw [← hwi]; ring
      rw [h5, h6]
      rcases ha.eq_or_lt with h | h
      · have : b = 1 := by linarith
        rw [← h, this]; linarith
      · have := mul_pos h hz; have := mul_nonneg hb hr0.le; linarith
    · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [← normSq_eq_norm_sq, normSq_apply, e1, e2]
      have hz2 : z.re * z.re + z.im * z.im = r ^ 2 := by
        rw [hr, ← normSq_eq_norm_sq, normSq_apply]
      have hw2 : w.im * w.im = r ^ 2 := by
        have : (σ * w.im) ^ 2 = r ^ 2 := by rw [hwi]
        nlinarith
      have hzw : 0 ≤ z.im * w.im := by
        have : 0 ≤ (σ * z.im) * (σ * w.im) := by rw [hwi]; positivity
        nlinarith
      have h7 : 0 ≤ a * b * (z.im * w.im) := by positivity
      have h8 : r ^ 2 / 4 ≤ (a ^ 2 + b ^ 2) * r ^ 2 := by
        have : 1 / 4 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        nlinarith [sq_nonneg r]
      have h9 : a * z.re * (a * z.re) + (a * z.im + b * w.im) * (a * z.im + b * w.im) =
          a ^ 2 * (z.re * z.re + z.im * z.im) + b ^ 2 * (w.im * w.im) +
            2 * (a * b * (z.im * w.im)) := by ring
      rw [h9, hz2, hw2]
      linarith
  have h2 : ‖F z - F w‖ ≤ (L * r ^ (s - 1)) * ‖z - w‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := y)
      (fun u hu => (hF u (hseg u hu).1).hasDerivWithinAt) (fun u hu => ?_) (convex_segment z w)
      (right_mem_segment ℝ z w) (left_mem_segment ℝ z w)
    have hu1 := (hseg u hu).2
    have hu0 : 0 < ‖u‖ := by linarith
    have hu2 : 1 ≤ ‖u‖ := by linarith
    have h3 := hy u (by linarith)
    have h4 : ‖powb (s - 1 : ℝ) u • (s : ℂ) • v‖ = ‖u‖ ^ (s - 1) * (s * ‖v‖) := by
      rw [norm_smul, norm_smul, norm_powb _ (norm_pos_iff.1 hu0), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
    have h5 : C / ‖u‖ ≤ C * ‖u‖ ^ (s - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      gcongr
      linarith
    calc ‖y u‖ = ‖(y u - powb (s - 1 : ℝ) u • (s : ℂ) • v) + powb (s - 1 : ℝ) u • (s : ℂ) • v‖ := by
          rw [sub_add_cancel]
      _ ≤ C * ‖u‖ ^ (s - 1) + ‖u‖ ^ (s - 1) * (s * ‖v‖) :=
          (norm_add_le _ _).trans (add_le_add (((le_div_iff₀ hu0).2 h3).trans h5) h4.le)
      _ = (s * ‖v‖ + C) * ‖u‖ ^ (s - 1) := by ring
      _ ≤ (s * ‖v‖ + C) * (r / 2) ^ (s - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (half_pos hr0) hu1 (by linarith)
      _ = L * r ^ (s - 1) := by
          rw [hL, div_eq_mul_one_div, Real.mul_rpow hr0.le (by norm_num)]; ring
  have h3 : ‖z - w‖ ≤ 2 * r := (norm_sub_le _ _).trans (by rw [hwn]; linarith)
  have h4 : r ^ (s - 1) * r = r ^ s := by
    rw [← Real.rpow_add_one hr0.ne']; ring_nf
  calc ‖F z‖ = ‖F w + (F z - F w)‖ := by rw [add_sub_cancel]
    _ ≤ (A + C / s + ‖v‖) * r ^ s + (L * r ^ (s - 1)) * (2 * r) :=
        (norm_add_le _ _).trans (add_le_add h1 (h2.trans (by gcongr)))
    _ = (A + C / s + ‖v‖ + L * 2) * r ^ s := by rw [← h4]; ring

/-- An entire function of linear growth is affine. -/
lemma affine_of_linear_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C R : ℝ}
    (h : ∀ z, R < ‖z‖ → ‖E z‖ ≤ C * ‖z‖) : ∃ β, ∀ z, E z = E 0 + z * β := by
  let k := dslope E 0
  have hk : Differentiable ℂ k := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact hE.differentiableOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).exists_bound_of_continuousOn
    hk.continuous.continuousOn
  have hb : Bornology.IsBounded (range k) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max M (|C| + ‖E 0‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ max R 1
    · exact (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · push Not at hz
      have h1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine le_trans ?_ (le_max_right _ _)
      simp only [k]
      rw [dslope_of_ne _ hz0, slope_def_field, norm_div, sub_zero, div_le_iff₀ (by linarith)]
      have h2 := h z ((le_max_left _ _).trans_lt hz)
      have h3 : C * ‖z‖ ≤ |C| * ‖z‖ := by gcongr; exact le_abs_self C
      have h4 : ‖E 0‖ ≤ ‖E 0‖ * ‖z‖ := le_mul_of_one_le_right (norm_nonneg _) h1.le
      calc ‖E z - E 0‖ ≤ ‖E z‖ + ‖E 0‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
  refine ⟨k 0, fun z => ?_⟩
  rw [hk.apply_eq_apply_of_bounded hb 0 z]
  have := sub_smul_dslope E 0 z
  simp only [k]
  rw [sub_zero, smul_eq_mul] at this
  rw [this]; ring

end CaseFree
