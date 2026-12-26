import CommonDisk.Arc
open Real Set MeasureTheory

noncomputable section

/-- The point with polar coordinates `r, θ`. -/
def pt (r θ : ℝ) : ℂ := r * (Real.cos θ + Real.sin θ * Complex.I)

lemma pt_re (r θ : ℝ) : (pt r θ).re = r * cos θ := by
  simp [pt, -Complex.ofReal_cos, -Complex.ofReal_sin]
lemma pt_im (r θ : ℝ) : (pt r θ).im = r * sin θ := by
  simp [pt, -Complex.ofReal_cos, -Complex.ofReal_sin]
lemma continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by unfold pt; fun_prop
lemma norm_pt {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖pt r θ‖ = r := by
  rw [← abs_of_pos hr, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, pt_re, pt_im, sq_abs, abs_of_pos hr]
  linear_combination r^2 * (sin_sq_add_cos_sq θ)

/-- Length of the set of angles at which the circle of radius `r` lies in `S`. -/
def ang (S : Set ℂ) (r : ℝ) : ENNReal := volume ({θ : ℝ | pt r θ ∈ S} ∩ Ioo (-π) π)

/-- The open ring `p < |z| < q`. -/
def ann (p q : ℝ) : Set ℂ := {z : ℂ | p < ‖z‖ ∧ ‖z‖ < q}

lemma isOpen_ann (p q : ℝ) : IsOpen (ann p q) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma measurable_ang {S : Set ℂ} (hS : MeasurableSet S) : Measurable (ang S) := by
  have h : MeasurableSet {p : ℝ × ℝ | pt p.1 p.2 ∈ S} := continuous_pt.measurable hS
  have : ang S = fun r => (volume.restrict (Ioo (-π) π)) (Prod.mk r ⁻¹' {p : ℝ×ℝ | pt p.1 p.2 ∈ S}) := by
    ext r
    rw [Measure.restrict_apply (measurable_prodMk_left h)]; rfl
  rw [this]; exact measurable_measure_prodMk_left h

/-- Area of a part of a ring, by circles. -/
lemma ring_apply {p q : ℝ} (hp0 : 0 < p) {S : Set ℂ} (hS : MeasurableSet S) :
    volume (S ∩ ann p q) = ∫⁻ r in Ioo p q, ENNReal.ofReal r * ang S r := by
  have hAm : MeasurableSet (S ∩ ann p q) := hS.inter (isOpen_ann p q).measurableSet
  have hm1 : Measurable ((S ∩ ann p q).indicator (1 : ℂ → ENNReal)) :=
    measurable_one.indicator hAm
  rw [← lintegral_indicator_one hAm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hm2 : Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal x.1 • (S ∩ ann p q).indicator (1 : ℂ → ENNReal) (pt x.1 x.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hm1.comp continuous_pt.measurable)
  have e0 : ∀ x : ℝ × ℝ, Complex.polarCoord.symm x = pt x.1 x.2 := fun x => by
    rw [Complex.polarCoord_symm_apply]; rfl
  simp_rw [e0]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm2.aemeasurable]
  have key : ∀ r ∈ Ioi (0:ℝ),
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r • (S ∩ ann p q).indicator (1 : ℂ → ENNReal) (pt r θ)
        = (Ioo p q).indicator (fun r => ENNReal.ofReal r * ang S r) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hT : MeasurableSet {θ : ℝ | pt r θ ∈ S} :=
      (continuous_pt.comp (by fun_prop : Continuous fun θ : ℝ => (r,θ))).measurable hS
    have hmem : ∀ θ, pt r θ ∈ ann p q ↔ r ∈ Ioo p q := fun θ => by
      simp only [ann, mem_ofPred_eq, norm_pt hr0, mem_Ioo]
    by_cases hrI : r ∈ Ioo p q
    · rw [indicator_of_mem hrI]
      have : ∀ θ, ENNReal.ofReal r • (S ∩ ann p q).indicator (1 : ℂ → ENNReal) (pt r θ)
          = {θ : ℝ | pt r θ ∈ S}.indicator (fun _ => ENNReal.ofReal r) θ := by
        intro θ
        by_cases hθ : pt r θ ∈ S
        · rw [indicator_of_mem (show pt r θ ∈ S ∩ ann p q from ⟨hθ, (hmem θ).2 hrI⟩),
            indicator_of_mem (show θ ∈ {θ : ℝ | pt r θ ∈ S} from hθ), Pi.one_apply, smul_eq_mul,
            mul_one]
        · rw [indicator_of_notMem (fun h => hθ h.1),
            indicator_of_notMem (show θ ∉ {θ : ℝ | pt r θ ∈ S} from hθ), smul_zero]
      simp_rw [this]
      rw [lintegral_indicator hT, setLIntegral_const, Measure.restrict_apply hT]; rfl
    · rw [indicator_of_notMem hrI]
      have : ∀ θ, ENNReal.ofReal r • (S ∩ ann p q).indicator (1 : ℂ → ENNReal) (pt r θ) = 0 := by
        intro θ
        rw [indicator_of_notMem (fun h => hrI ((hmem θ).1 h.2)), smul_zero]
      simp_rw [this]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi key, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  congr 2
  ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
  exact ⟨fun h => h.1, fun h => ⟨h, hp0.trans h.1⟩⟩

lemma ang_univ (r : ℝ) : ang univ r = ENNReal.ofReal (2*π) := by
  simp only [ang, mem_univ, ofPred_true, univ_inter, volume_Ioo]; congr 1; ring

lemma ang_le (S : Set ℂ) (r : ℝ) : ang S r ≤ ENNReal.ofReal (2*π) := by
  rw [← ang_univ r]; exact measure_mono fun θ h => ⟨by simp, h.2⟩

lemma weight {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) :
    ∫⁻ r in Ioo p q, ENNReal.ofReal r = ENNReal.ofReal ((q^2-p^2)/2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hpq.le, integral_id]
  · exact (continuous_id.integrableOn_Icc (a := p) (b := q)).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun t ht => (hp0.trans ht.1).le)

lemma area {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) :
    volume (ann p q) = ENNReal.ofReal (π*(q^2-p^2)) := by
  have h := ring_apply (q := q) hp0 MeasurableSet.univ
  simp_rw [ang_univ] at h
  rw [univ_inter, lintegral_mul_const _ (by fun_prop), weight hp0 hpq,
    ← ENNReal.ofReal_mul (by nlinarith)] at h
  rw [h]; congr 1; ring

/-- Some circle in the ring has at most the average share. -/
lemma exists_low {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) {S : Set ℂ} (hS : MeasurableSet S) :
    ∃ t ∈ Ioo p q, ENNReal.ofReal ((q^2-p^2)/2) * ang S t ≤ volume (S ∩ ann p q) := by
  by_contra hcon; push Not at hcon
  have hpos : volume (Ioo p q) ≠ 0 := by rw [volume_Ioo]; simp [hpq]
  set I := ENNReal.ofReal ((q^2-p^2)/2) with hI
  set W := volume (S ∩ ann p q) with hW
  have hWf : W ≠ ⊤ := ne_top_of_le_ne_top (by rw [area hp0 hpq]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)
  have hlt : ∫⁻ r in Ioo p q, ENNReal.ofReal r * W
      < ∫⁻ r in Ioo p q, ENNReal.ofReal r * (I * ang S r) := by
    refine setLIntegral_strict_mono measurableSet_Ioo hpos
      (by have := measurable_ang hS; fun_prop) ?_ ?_
    · rw [lintegral_mul_const _ (by fun_prop), weight hp0 hpq]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWf
    · refine Filter.Eventually.of_forall fun t ht => ?_
      exact (ENNReal.mul_lt_mul_iff_right (by simpa using hp0.trans ht.1)
        ENNReal.ofReal_ne_top).2 (hcon t ht)
  rw [lintegral_mul_const _ (by fun_prop), weight hp0 hpq] at hlt
  simp_rw [mul_left_comm _ I] at hlt
  rw [lintegral_const_mul _ (by have := measurable_ang hS; fun_prop), ← ring_apply hp0 hS] at hlt
  exact lt_irrefl _ hlt

/-- Some circle in the ring has at least the average share. -/
lemma exists_high {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) {S : Set ℂ} (hS : MeasurableSet S) :
    ∃ t ∈ Ioo p q, volume (S ∩ ann p q) ≤ ENNReal.ofReal ((q^2-p^2)/2) * ang S t := by
  by_contra hcon; push Not at hcon
  have hpos : volume (Ioo p q) ≠ 0 := by rw [volume_Ioo]; simp [hpq]
  set I := ENNReal.ofReal ((q^2-p^2)/2) with hI
  set W := volume (S ∩ ann p q) with hW
  have hWf : W ≠ ⊤ := ne_top_of_le_ne_top (by rw [area hp0 hpq]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)
  have e1 : ∫⁻ r in Ioo p q, ENNReal.ofReal r * (I * ang S r) = I * W := by
    simp_rw [mul_left_comm _ I]
    rw [lintegral_const_mul _ (by have := measurable_ang hS; fun_prop), ← ring_apply hp0 hS]
  have hlt : ∫⁻ r in Ioo p q, ENNReal.ofReal r * (I * ang S r)
      < ∫⁻ r in Ioo p q, ENNReal.ofReal r * W := by
    refine setLIntegral_strict_mono measurableSet_Ioo hpos (by fun_prop) ?_ ?_
    · rw [e1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWf
    · refine Filter.Eventually.of_forall fun t ht => ?_
      exact (ENNReal.mul_lt_mul_iff_right (by simpa using hp0.trans ht.1)
        ENNReal.ofReal_ne_top).2 (hcon t ht)
  rw [e1, lintegral_mul_const _ (by fun_prop), weight hp0 hpq] at hlt
  exact lt_irrefl _ hlt

/-- Disks not centred at `0`. -/
lemma ang_ball {c : ℂ} (hc : c ≠ 0) (ρ : ℝ) (hρ : 0 < ρ) {r : ℝ} (hr : 0 < r) :
    ang (Metric.ball c ρ) r = ENNReal.ofReal
      (2 * arccos ((1/(2*‖c‖) * r^2 + (‖c‖^2-ρ^2)/(2*‖c‖)) / r)) := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [← arc _ c.arg, ang]; congr 2; ext θ
  have h1 : c.re = ‖c‖ * cos c.arg := (Complex.norm_mul_cos_arg c).symm
  have h2 : c.im = ‖c‖ * sin c.arg := (Complex.norm_mul_sin_arg c).symm
  rw [mem_ofPred_eq, mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq,
    ← sq_lt_sq₀ (norm_nonneg _) hρ.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, pt_re, pt_im, h1, h2, cos_sub, div_lt_iff₀ hr]
  have e : 1/(2*‖c‖) * r^2 + (‖c‖^2-ρ^2)/(2*‖c‖) = (r^2 + ‖c‖^2 - ρ^2)/(2*‖c‖) := by ring
  rw [e, div_lt_iff₀ (by positivity)]
  have k1 := sin_sq_add_cos_sq θ
  have k2 := sin_sq_add_cos_sq c.arg
  have e2 : (r * cos θ - ‖c‖ * cos c.arg) * (r * cos θ - ‖c‖ * cos c.arg)
      + (r * sin θ - ‖c‖ * sin c.arg) * (r * sin θ - ‖c‖ * sin c.arg)
      = r^2 + ‖c‖^2 - (cos θ * cos c.arg + sin θ * sin c.arg) * r * (2*‖c‖) := by
    linear_combination r^2 * k1 + ‖c‖^2 * k2
  rw [e2]; constructor <;> intro h <;> linarith

lemma ang_ball_zero (ρ : ℝ) {r : ℝ} (hr : 0 < r) (h : ρ ≤ r) : ang (Metric.ball 0 ρ) r = 0 := by
  have : {θ : ℝ | pt r θ ∈ Metric.ball (0:ℂ) ρ} = ∅ := by
    ext θ; simp [norm_pt hr, h]
  rw [ang, this]; simp

lemma ang_ball_zero' (ρ : ℝ) {r : ℝ} (hr : 0 < r) (h : r < ρ) :
    ang (Metric.ball 0 ρ) r = ENNReal.ofReal (2*π) := by
  rw [← ang_univ r, ang, ang]; congr 2
  ext θ; simp [norm_pt hr, h]

/-- Half-planes. -/
lemma ang_half {v : ℂ} (hv : v ≠ 0) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ang {z : ℂ | s < v.re * z.re + v.im * z.im} r =
      ENNReal.ofReal (2 * arccos ((0 * r^2 + s/‖v‖) / r)) := by
  have hc0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← arc _ v.arg, ang]; congr 2; ext θ
  have h1 : v.re = ‖v‖ * cos v.arg := (Complex.norm_mul_cos_arg v).symm
  have h2 : v.im = ‖v‖ * sin v.arg := (Complex.norm_mul_sin_arg v).symm
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, pt_re, pt_im, h1, h2, cos_sub, zero_mul, zero_add,
    div_div, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end
