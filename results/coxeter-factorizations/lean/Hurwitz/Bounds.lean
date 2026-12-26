import Hurwitz.Holo

/-! A pointwise representative of the holomorphic section, and its size. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

/-- A fixed radial kernel. -/
lemma exists_kernel : ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → ∃ φ : ℝ → ℝ,
    (Continuous fun z : ℂ => φ ‖z‖) ∧ (∀ r, δ ≤ r → φ r = 0) ∧ (∫ z : ℂ, φ ‖z‖ = 1) ∧
      ∀ r, 0 ≤ r → |φ r| ≤ B / δ ^ 2 := by
  let k : ℝ := ∫ z : ℂ, max (1 - ‖z‖) 0
  have hc : Continuous fun z : ℂ => max (1 - ‖z‖) 0 := by fun_prop
  have hcs : HasCompactSupport fun z : ℂ => max (1 - ‖z‖) 0 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (max_eq_right (by linarith [not_le.1 h]))
  have hk : 0 < k := by
    refine (integral_pos_iff_support_of_nonneg (fun z => le_max_right _ _)
      (hc.integrable_of_hasCompactSupport hcs)).2 ?_
    refine (measure_ball_pos volume (0 : ℂ) one_pos).trans_le (measure_mono fun z hz => ?_)
    rw [mem_ball_zero_iff] at hz
    exact (lt_max_of_lt_left (by linarith)).ne'
  refine ⟨1 / k, by positivity, fun δ hδ => ⟨fun r => (k * δ ^ 2)⁻¹ * max (1 - r / δ) 0, ?_, ?_, ?_, ?_⟩⟩
  · fun_prop
  · intro r hr
    have : 1 ≤ r / δ := by rwa [one_le_div hδ]
    simp only; rw [max_eq_right (by linarith), mul_zero]
  · have h1 := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => max (1 - ‖z‖) 0) δ⁻¹
    rw [Complex.finrank_real_complex] at h1
    rw [integral_const_mul]
    have h2 : (fun z : ℂ => max (1 - ‖z‖ / δ) 0) = fun z : ℂ => max (1 - ‖δ⁻¹ • z‖) 0 := by
      funext z; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]; ring_nf
    rw [h2, h1]
    change (k * δ ^ 2)⁻¹ * (|((δ⁻¹) ^ 2)⁻¹| • k) = 1
    rw [abs_of_pos (by positivity), smul_eq_mul]
    field_simp
  · intro r hr
    have h0 : max (1 - r / δ) 0 ≤ 1 := max_le (by linarith [div_nonneg hr hδ.le]) zero_le_one
    have h1 : 0 ≤ max (1 - r / δ) 0 := le_max_right _ _
    simp only
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ (k * δ ^ 2)⁻¹ * 1 := by gcongr
      _ = _ := by field_simp

/-- Mean value estimate. -/
lemma exists_mv : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : ℂ → V) (z : ℂ) (r : ℝ), 0 < r →
    DifferentiableOn ℂ g (ball z r) →
    ‖g z‖ₑ * ENNReal.ofReal r ≤ K * eLpNorm g 2 (volume.restrict (ball z r)) := by
  obtain ⟨B, hB, hker⟩ := exists_kernel
  refine ⟨ENNReal.ofReal (4 * B) * (NNReal.pi : ℝ≥0∞) ^ (1 / 2 : ℝ), by finiteness, ?_⟩
  intro g z r hr hg
  obtain ⟨φ, h1, h2, h3, h4⟩ := hker (r / 2) (by positivity)
  have h5 := radial_conv h1 h2 h3 (by linarith) hg
  have hgm : AEStronglyMeasurable g (volume.restrict (ball z r)) :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  have h6 : ‖g z‖ₑ ≤ ENNReal.ofReal (4 * B / r ^ 2) * ∫⁻ x in ball z r, ‖g x‖ₑ := by
    rw [← h5, convolution_def]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h7 : ∀ t : ℂ, ‖(ContinuousLinearMap.lsmul ℝ ℝ (φ ‖t‖)) (g (z - t))‖ₑ ≤
        ENNReal.ofReal (4 * B / r ^ 2) * (ball z r).indicator (fun x => ‖g x‖ₑ) (z - t) := by
      intro t
      by_cases ht : ‖t‖ < r
      · have : z - t ∈ ball z r := by rw [mem_ball, dist_eq_norm]; simpa using ht
        rw [indicator_of_mem this]
        change ‖φ ‖t‖ • g (z - t)‖ₑ ≤ _
        rw [enorm_smul]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((h4 _ (norm_nonneg _)).trans (le_of_eq ?_))
        field_simp; ring
      · have : φ ‖t‖ = 0 := h2 _ (by linarith [not_lt.1 ht])
        simp [this]
    refine (lintegral_mono h7).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (le_of_eq ?_) _
    rw [lintegral_sub_left_eq_self (fun x => (ball z r).indicator (fun x => ‖g x‖ₑ) x) z,
      lintegral_indicator measurableSet_ball]
  have h8 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball z r))
    (p := 1) (q := 2) (f := g) (by norm_num) hgm
  rw [eLpNorm_one_eq_lintegral_enorm hgm, Measure.restrict_apply_univ, Complex.volume_ball] at h8
  have h9 : ((ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) =
      ENNReal.ofReal r * (NNReal.pi : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    have : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [this, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  rw [h9] at h8
  have h10 : ENNReal.ofReal (4 * B / r ^ 2) * (ENNReal.ofReal r * ENNReal.ofReal r) =
      ENNReal.ofReal (4 * B) := by
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  set E := eLpNorm g 2 (volume.restrict (ball z r))
  set q := (NNReal.pi : ℝ≥0∞) ^ (1 / 2 : ℝ)
  calc ‖g z‖ₑ * ENNReal.ofReal r
      ≤ (ENNReal.ofReal (4 * B / r ^ 2) * (E * (ENNReal.ofReal r * q))) * ENNReal.ofReal r := by
        gcongr; exact h6.trans (by gcongr)
    _ = (ENNReal.ofReal (4 * B / r ^ 2) * (ENNReal.ofReal r * ENNReal.ofReal r)) * q * E := by ring
    _ = _ := by rw [h10]

/-- `y` is holomorphic near `q` when seen from the upper side. -/
def HoloAt (D : JumpData V) (y : ℂ → V) (q : ℂ) : Prop :=
  ∃ r, 0 < r ∧ Good D q r ∧ DifferentiableOn ℂ (tw D q y) (ball q r)

lemma tw_sub (q : ℂ) (φ ψ : ℂ → V) : tw D q (φ - ψ) = tw D q φ - tw D q ψ := by
  funext z; simp only [tw, Pi.sub_apply]; split_ifs <;> simp

lemma Good.mono {q : ℂ} {r s : ℝ} (h : Good D q r) (hs : s ≤ r) : Good D q s :=
  fun x hx => h x (ball_subset_ball hs hx)

lemma HoloAt.sub {y y' : ℂ → V} {q : ℂ} (h : HoloAt D y q) (h' : HoloAt D y' q) :
    HoloAt D (y - y') q := by
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨r', hr', h1', h2'⟩ := h'
  refine ⟨min r r', lt_min hr hr', h1.mono (min_le_left _ _), ?_⟩
  rw [tw_sub]
  exact (h2.mono (ball_subset_ball (min_le_left _ _))).sub
    (h2'.mono (ball_subset_ball (min_le_right _ _)))

/-- On the side of `z`, `tw D q` is a fixed isometry. -/
lemma tw_eventually (q : ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ e : V ≃ₗᵢ[ℂ] V, (∀ f : ℂ → V, ∀ᶠ w in 𝓝 z, tw D q f w = e (f w)) ∧
      ∀ f : ℂ → V, tw D q f z = e (f z) := by
  by_cases h : q.im = 0 ∧ z.im < 0
  · refine ⟨(D.J q.re).symm, fun f => ?_, fun f => by simp [tw, h]⟩
    filter_upwards [im_neg_nhds h.2] with w hw; simp [tw, h.1, hw]
  · refine ⟨1, fun f => ?_, fun f => by simp [tw, h]⟩
    by_cases hq : q.im = 0
    · have : 0 < z.im := lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨hq, h2⟩) (Ne.symm hz)
      filter_upwards [im_pos_nhds this] with w hw; simp [tw, not_lt.2 hw.le]
    · exact Eventually.of_forall fun w => by simp [tw, hq]

/-- Differentiability on a disc around `q` whose real points are not in `P`. -/
lemma HoloAt.on_ball {y : ℂ → V} {q : ℂ} {r : ℝ} (hP : ∀ p ∈ D.P, (p : ℂ) ∉ ball q r)
    (h : ∀ w ∈ ball q r, HoloAt D y w) : DifferentiableOn ℂ (tw D q.re y) (ball q r) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ρ, hρ, hg, hd⟩ := h w hw
  have h0 : DifferentiableAt ℂ (tw D w y) w := (hd w (mem_ball_self hρ)).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hρ))
  by_cases hi : w.im = 0
  · -- the disc contains a real point, so the jump is constant on its real points
    have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hseg : ∀ x ∈ uIcc w.re q.re, (x : ℂ) ∈ ball q r := by
      intro x hx
      have h1 : |x - q.re| ≤ |w.re - q.re| := abs_sub_left_of_mem_uIcc (by rwa [uIcc_comm])
      rw [mem_ball, dist_eq_norm] at hw ⊢
      refine lt_of_le_of_lt ?_ hw
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, hi]
      nlinarith [sq_le_sq.2 h1]
    have hJ : D.J w.re = D.J q.re := by
      have hloc : ∀ x ∈ uIcc w.re q.re, ∀ᶠ y in 𝓝[uIcc w.re q.re] x, D.J y = D.J x :=
        fun x hx => (D.loc x fun hp => hP x hp (hseg x hx)).filter_mono nhdsWithin_le_nhds
      refine isPreconnected_uIcc.induction₂' (fun a b => D.J a = D.J b) (fun x hx => ?_)
        (fun a b c _ _ _ h1 h2 => h1.trans h2) left_mem_uIcc right_mem_uIcc
      filter_upwards [hloc x hx] with y hy using ⟨hy.symm, hy⟩
    have : tw D (q.re : ℂ) y = tw D w y := by funext z; simp [tw, hi, hJ]
    rw [this]; exact h0
  · obtain ⟨e, he, -⟩ := tw_eventually (D := D) (q.re : ℂ) hi
    rw [tw_nonreal D hi] at h0
    exact (e.toContinuousLinearEquiv.differentiableAt.comp w h0).congr_of_eventuallyEq (he y)

/-- A holomorphic pointwise representative. -/
theorem exists_rep {u : ℂ → V} (h : ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good D q r ∧
      ∃ h : ℂ → V, DifferentiableOn ℂ h (ball q r) ∧ ∀ᵐ z, z ∈ ball q r → tw D q u z = h z) :
    ∃ y : ℂ → V, (∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → HoloAt D y q) ∧ y =ᵐ[volume] u := by
  classical
  choose! r hr hg H hH hae using h
  let y : ℂ → V := fun q => H q q
  -- two local functions agree near a common point
  have key : ∀ q, (∀ p ∈ D.P, q ≠ (p : ℂ)) → ∀ z ∈ ball q (r q), tw D q y z = H q z := by
    intro q hq z hz
    have hz' : ∀ p ∈ D.P, z ≠ (p : ℂ) := fun p hp h0 => (hg q hq p (h0 ▸ hz)).1 hp
    have hcz : ContinuousAt (H z) z :=
      (hH z hz').continuousOn.continuousAt (ball_mem_nhds z (hr z hz'))
    have hcq : ContinuousAt (H q) z :=
      (hH q hq).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    -- a common point value from a.e. equality near the point
    have eqv : ∀ e : V ≃ₗᵢ[ℂ] V, (∀ᶠ w in 𝓝 z, tw D q u w = e (tw D z u w)) →
        H q z = e (H z z) := by
      intro e h0
      have hfreq : ∃ᶠ w in 𝓝 z, H q w = e (H z w) := by
        intro hcon
        have h1 : ∀ᶠ w in 𝓝 z, w ∈ ball z (r z) ∧ w ∈ ball q (r q) :=
          Filter.inter_mem (ball_mem_nhds z (hr z hz')) (isOpen_ball.mem_nhds hz)
        obtain ⟨T, hT, hTo, hzT⟩ := _root_.mem_nhds_iff.1 (hcon.and (h1.and h0))
        have hpos : 0 < volume T := hTo.measure_pos volume ⟨z, hzT⟩
        refine hpos.ne' (measure_mono_null (fun w hw => ?_)
          (ae_iff.1 ((hae z hz').and (hae q hq))))
        intro h2
        obtain ⟨h3, ⟨h4, h5⟩, h6⟩ := hT hw
        refine h3 ?_
        change H q w = e (H z w)
        rw [← h2.1 h4, ← h2.2 h5, h6]
      exact tendsto_nhds_unique_of_frequently_eq hcq (e.continuous.continuousAt.comp hcz) hfreq
    by_cases hi : z.im = 0
    · have hw' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
      obtain ⟨-, h1, h2⟩ := hg q hq z.re (by rw [← hw']; exact hz)
      have htw : tw D z u = tw D q u := by funext w; simp [tw, hi, h1, h2]
      rw [tw_up D (by rw [hi]), eqv 1 (Eventually.of_forall fun w => by rw [htw]; rfl)]
      rfl
    · obtain ⟨e, he, he2⟩ := tw_eventually (D := D) q hi
      rw [he2, eqv e]
      rw [tw_nonreal D hi]; exact he u
  refine ⟨y, fun q hq => ⟨r q, hr q hq, hg q hq, (hH q hq).congr (key q hq)⟩, ?_⟩
  have hfin : volume ((fun p : ℝ => (p : ℂ)) '' (D.P : Set ℝ)) = 0 :=
    (D.P.finite_toSet.image _).measure_zero _
  have hloc : volume {z | y z ≠ u z ∧ ∀ p ∈ D.P, z ≠ (p : ℂ)} = 0 := by
    refine measure_null_of_locally_null _ fun q hq => ?_
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds q (hr q hq.2)), ?_⟩
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (hae q hq.2))
    intro h0
    have h1 := (key q hq.2 z hz.2).trans (h0 hz.2).symm
    refine hz.1.1 ?_
    unfold tw at h1
    split_ifs at h1
    · exact (D.J q.re).symm.injective h1
    · exact h1
  refine measure_mono_null (fun z hz => ?_) (measure_union_null hloc hfin)
  by_cases h0 : ∀ p ∈ D.P, z ≠ (p : ℂ)
  · exact Or.inl ⟨hz, h0⟩
  · push Not at h0
    obtain ⟨p, hp, rfl⟩ := h0
    exact Or.inr ⟨p, hp, rfl⟩

/-- Mean value estimate for sections. -/
lemma exists_mv_sec : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (y : ℂ → V) (z : ℂ) (r : ℝ), 0 < r →
    (∀ p ∈ D.P, (p : ℂ) ∉ ball z r) → (∀ w ∈ ball z r, HoloAt D y w) →
    ‖y z‖ₑ * ENNReal.ofReal r ≤ K * eLpNorm y 2 (volume.restrict (ball z r)) := by
  obtain ⟨K, hK, h⟩ := exists_mv (V := V)
  refine ⟨K, hK, fun y z r hr hP hy => ?_⟩
  have h1 := h _ z r hr (HoloAt.on_ball hP hy)
  have h2 : ‖tw D (z.re : ℂ) y z‖ₑ = ‖y z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_tw]
  have h3 : AEStronglyMeasurable (tw D (z.re : ℂ) y) (volume.restrict (ball z r)) :=
    (HoloAt.on_ball hP hy).continuousOn.aestronglyMeasurable measurableSet_ball
  have h4 : eLpNorm (tw D (z.re : ℂ) y) 2 (volume.restrict (ball z r)) ≤
      eLpNorm y 2 (volume.restrict (ball z r)) :=
    eLpNorm_mono_enorm_ae h3 (Eventually.of_forall fun x => by
      rw [← ofReal_norm, ← ofReal_norm, norm_tw])
  rw [h2] at h1
  exact h1.trans (by gcongr)

lemma eLpNorm_restrict_le_of_ae {y w : ℂ → V} {S T : Set ℂ}
    (hS : MeasurableSet S) (hST : S ⊆ T) (h : ∀ᵐ z, z ∈ T → y z = w z) :
    eLpNorm y 2 (volume.restrict S) ≤ eLpNorm (S.indicator w) 2 := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  refine (eLpNorm_congr_ae ?_).le
  rw [Filter.EventuallyEq, ae_restrict_iff' hS]
  filter_upwards [h] with z hz hzS using hz (hST hzS)

theorem small_near {y w : ℂ → V} (hy : ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → HoloAt D y q)
    (hw : MemLp w 2) {p : ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hae : ∀ᵐ z : ℂ, z ∈ ball (p : ℂ) ρ₀ → y z = w z) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ∀ z : ℂ, z ≠ p → ‖z - p‖ < ρ → ‖y z‖ * ‖z - p‖ ≤ ε := by
  obtain ⟨K, hK, hmv⟩ := exists_mv_sec (D := D)
  -- separation from the other points
  have hsep : ∃ s, 0 < s ∧ ∀ p' ∈ D.P, p' ≠ p → 2 * s ≤ |p' - p| := by
    have h1 : ∀ᶠ x in 𝓝 p, x ∉ (D.P.erase p : Finset ℝ) :=
      (D.P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨s / 2, by positivity, fun p' hp' hne => ?_⟩
    by_contra hcon
    exact h2 (y := p') (by rw [Real.dist_eq]; linarith) (by simp [hp', hne])
  obtain ⟨s, hs, hsep⟩ := hsep
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε / (K + 1) :=
    ENNReal.div_pos (by simpa using hε) (by finiteness)
  obtain ⟨δ, hδ, hsmall⟩ := hw.eLpNorm_indicator_le (by norm_num) (by norm_num) hε'
  obtain ⟨t, ht, hvol⟩ : ∃ t : ℝ, 0 < t ∧ volume (ball (p : ℂ) t) ≤ δ := by
    have h1 : Tendsto (fun t : ℝ => volume (ball (p : ℂ) t)) (𝓝 0) (𝓝 0) := by
      simp_rw [Complex.volume_ball]
      have : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝 0)
          (𝓝 (ENNReal.ofReal 0 ^ 2 * (NNReal.pi : ℝ≥0∞))) := by
        refine ENNReal.Tendsto.mul_const ?_ (Or.inr (by finiteness))
        exact ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.continuous_ofReal.tendsto 0)
      simpa using this
    have h2 := (h1.eventually (Iic_mem_nhds hδ)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨t, h4, h3⟩
  refine ⟨min s (min (t / 2) (ρ₀ / 2)), by positivity, fun z hz hzr => ?_⟩
  have a1 : ‖z - p‖ < s := hzr.trans_le (min_le_left _ _)
  have a2 : ‖z - p‖ < t / 2 := hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : ‖z - p‖ < ρ₀ / 2 := hzr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpos : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hP : ∀ p' ∈ D.P, (p' : ℂ) ∉ ball z ‖z - p‖ := by
    intro p' hp' hmem
    rw [mem_ball, dist_eq_norm] at hmem
    by_cases h0 : p' = p
    · subst h0; rw [norm_sub_rev] at hmem; exact lt_irrefl _ hmem
    · have h1 := hsep p' hp' h0
      have h2 : |p' - p| ≤ ‖(p' : ℂ) - z‖ + ‖z - p‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        push_cast
        calc _ = ‖((p' : ℂ) - z) + (z - p)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
  have hball : ∀ {R}, 2 * ‖z - p‖ ≤ R → ball z ‖z - p‖ ⊆ ball (p : ℂ) R := by
    intro R hR w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - p‖ = ‖(w - z) + (z - p)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < R := by linarith
  have h1 := hmv y z _ hpos hP fun w hw => hy w fun p' hp' h0 => hP p' hp' (h0 ▸ hw)
  have h2 := (eLpNorm_restrict_le_of_ae measurableSet_ball (hball (by linarith)) hae).trans
    (hsmall (ball z ‖z - p‖) measurableSet_ball
      ((measure_mono (hball (by linarith))).trans hvol))
  have h3 : ‖y z‖ₑ * ENNReal.ofReal ‖z - p‖ ≤ ENNReal.ofReal ε := by
    refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
    calc K * (ENNReal.ofReal ε / (K + 1)) ≤ (K + 1) * (ENNReal.ofReal ε / (K + 1)) := by
          gcongr; exact le_self_add
      _ ≤ _ := ENNReal.mul_div_le
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h3

theorem decay {y w : ℂ → V} {b : ℝ} (hb : 0 < b) (hbM : D.M ≤ b)
    (hy : ∀ q : ℂ, b < ‖q‖ → HoloAt D y q) (hw : MemLp w 2)
    (hae : ∀ᵐ z : ℂ, b < ‖z‖ → y z = w z) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 2 * b < ‖z‖ → ‖y z‖ * ‖z‖ ≤ C := by
  obtain ⟨K, hK, hmv⟩ := exists_mv_sec (D := D)
  have hfin : K * eLpNorm w 2 ≠ ⊤ := ENNReal.mul_ne_top hK hw.ne
  refine ⟨2 * (K * eLpNorm w 2).toReal, by positivity, fun z hz => ?_⟩
  have hsub : ∀ w ∈ ball z (‖z‖ / 2), b < ‖w‖ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this; linarith
  have h1 := hmv y z (‖z‖ / 2) (by linarith) (fun p hp hmem => by
    have := hsub _ hmem
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [D.hP p hp]) fun w hw => hy w (hsub w hw)
  have h2 := (eLpNorm_restrict_le_of_ae measurableSet_ball
    (T := {z | b < ‖z‖}) hsub hae).trans (eLpNorm_indicator_le _ measurableSet_ball)
  have h3 : ‖y z‖ₑ * ENNReal.ofReal (‖z‖ / 2) ≤ K * eLpNorm w 2 := h1.trans (by gcongr)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] at h3
  have h4 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h3
  linarith

end CaseFree
