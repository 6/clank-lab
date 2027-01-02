import Flight.Impulse

/-! # Comparison of two escaping paths from the same position -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped Topology

variable [Setting]

lemma grav_diff (hα : α = 1) {x y : Space} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖grav x - grav y‖ ≤ 320 / r^3 * ‖x - y‖ := by
  by_cases hs : ‖x-y‖ ≤ ‖y‖/2
  · have hg := grav_variation (norm_pos_iff.mp (hr.trans_le hy)) hs
    rw [add_sub_cancel, hα, show (1:ℝ)+2 = 3 by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_ofNat, ← div_eq_mul_inv] at hg
    exact hg.trans (by gcongr)
  · have hu := grav_le hr hx
    have hv := grav_le hr hy
    rw [hα,one_mul,one_add_one_eq_two,Real.rpow_neg hr.le,Real.rpow_two] at hu hv
    refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
    field_simp
    linarith

variable {M w T : ℝ} {Y U X V : ℝ → Space}

lemma Escape.lower (H : Escape M Y U) (hα : α = 1) (hw : w ≤ ‖U 0‖) (hT : 0 ≤ T) :
    (‖Y 0‖ + T*w)/2 ≤ ‖Y T‖ := by
  have h := (H.toReference.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)).growth
    hα H.mass H.energy H.cone hT
  exact le_trans (by gcongr) h

lemma position_diff (H : Escape M Y U) (G : Escape M X V) (h₀ : X 0 = Y 0)
    {D : ℝ} (hT : 0 ≤ T) (hD : ∀ t ∈ Icc 0 T, ‖U t - V t‖ ≤ D) :
    ‖Y T - X T‖ ≤ T*D := by
  have h := change_le_const (f := fun t => Y t - X t) hT (C := D) fun t ht =>
    ⟨_, (H.pos t ht.1).fun_sub (G.pos t ht.1), hD t ht⟩
  simpa [h₀,mul_comm] using h

lemma finite_comparison (H : Escape M Y U) (G : Escape M X V) (hα : α = 1) (h₀ : X 0 = Y 0)
    (hw : 0 < w) (hu : w ≤ ‖U 0‖) (hv : w ≤ ‖V 0‖) {D : ℝ} (hT : 0 ≤ T)
    (hD : ∀ t ∈ Icc 0 T, ‖U t - V t‖ ≤ D) :
    ‖(U T - V T) - (U 0 - V 0)‖ ≤ 2560*M / (‖Y 0‖ * w^2) * D := by
  have hM := H.mass
  have hr := H.rpos
  have hd := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr hT))
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < ‖Y 0‖ + t*w := by
    have := ht.1
    positivity
  have hi := integral_inverse_sq hr hw (show 0 ≤ 2560*M*D/w by positivity) le_rfl hT
  rw [zero_mul,add_zero,show 2560*M*D/w/(w*‖Y 0‖) = 2560*M/(‖Y 0‖*w^2)*D by ring] at hi
  refine le_trans ?_ hi
  apply change_le_integral (f := fun t => U t - V t) hT (continuousOn_const.div (by fun_prop)
    (fun t ht => pow_ne_zero _ (hp t ht).ne'))
  intro t ht
  refine ⟨_, (H.vel t ht.1).fun_sub (G.vel t ht.1),?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hM]
  have hx := G.lower hα hv ht.1
  rw [h₀] at hx
  have hg := grav_diff hα (half_pos (hp t ht)) (H.lower hα hu ht.1) hx
  have hxy := position_diff H G h₀ ht.1 fun s hs => hD s (Icc_subset_Icc_right ht.2 hs)
  have h := hp t ht
  refine (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hxy
    (by positivity))) hM.le).trans ?_
  simp only [Pi.div_apply]
  have ht₀ := ht.1
  field_simp
  nlinarith [mul_nonneg hr.le hd]


lemma stable_correction (H : Escape M Y U) (G : Escape M X V) (hα : α = 1)
    (h₀ : X 0 = Y 0) (hw : 0 < w) (hu : w ≤ ‖U 0‖) (hv : w ≤ ‖V 0‖)
    (hsmall : 10240*M ≤ ‖Y 0‖ * w^2) (hT : 0 ≤ T) :
    ‖(U T - V T) - (U 0 - V 0)‖ ≤
      5120*M / (‖Y 0‖ * w^2) * ‖U 0 - V 0‖ := by
  have hM := H.mass
  have hr := H.rpos
  have hcont : ContinuousOn (fun t => ‖U t - V t‖) (Icc 0 T) :=
    fun t ht => (((H.vel t ht.1).continuousAt.sub
      (G.vel t ht.1).continuousAt).norm).continuousWithinAt
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcont
  have he := finite_comparison H G hα h₀ hw hu hv ht.1 (D := ‖U t - V t‖)
    (fun s hs => hmax (Icc_subset_Icc_right ht.2 hs))
  have hq : 2560*M / (‖Y 0‖ * w^2) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd : ‖U t - V t‖ ≤ 2 * ‖U 0 - V 0‖ := by
    linarith [norm_sub_norm_le (U t - V t) (U 0 - V 0),
      mul_le_mul_of_nonneg_right hq (norm_nonneg (U t - V t)),norm_nonneg (U 0 - V 0)]
  refine (finite_comparison H G hα h₀ hw hu hv hT (D := ‖U t - V t‖)
    (fun s hs => hmax hs)).trans ?_
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

theorem inverse_bound (H : Escape M Y U) (G : Escape M X V) (hα : α = 1)
    (h₀ : X 0 = Y 0) (hw : 0 < w) (hu : w ≤ ‖U 0‖) (hv : w ≤ ‖V 0‖)
    (hsmall : 10240*M ≤ ‖Y 0‖ * w^2) {u v : Space}
    (hl : Tendsto U atTop (𝓝 u)) (hk : Tendsto V atTop (𝓝 v)) :
    ‖U 0 - V 0‖ ≤ 2 * ‖u - v‖ := by
  have hr := H.rpos
  have hq : 5120*M / (‖Y 0‖ * w^2) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : ‖(u - v) - (U 0 - V 0)‖ ≤ 1/2 * ‖U 0 - V 0‖ := by
    apply le_of_tendsto (((hl.sub hk).sub tendsto_const_nhds).norm)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (stable_correction H G hα h₀ hw hu hv hsmall ht).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (U 0 - V 0) (u-v)]

end SixSeven.Flight
