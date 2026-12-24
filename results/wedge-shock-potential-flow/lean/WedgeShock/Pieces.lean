import WedgeShock.Geometry
import WedgeShock.Compact

/-! # The alternative of Step 2: "shock at finite distance" or "the shock escapes" -/

open Set Filter Topology Complex

namespace WedgeShock.Zoom

variable {θ δ : ℝ} {K : NNReal} {F : ℕ → Flow} {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ}

theorem continuous_dot_left (w : ℂ) : Continuous fun y : ℂ => dot y w := by unfold dot; fun_prop

/-- The segment between two points at the same position along the wedge. -/
theorem isPreconnected_fibre (θ t a b : ℝ) :
    IsPreconnected ((fun s : ℝ => (t * tauV θ + s * nuV θ : ℂ)) '' Icc a b) :=
  isPreconnected_Icc.image _ (by fun_prop)

/-- **Shock at finite distance.** If the rescaled graphs converge, the limit graph over a small
interval around `0` bounds the component of the unit ball. This includes centres over the axis
and the case where the wedge is the nearest boundary. -/
theorem shock_piece (h : Zoom θ δ K F g x) {H : ℝ → ℝ} (hHc : Continuous H)
    (hH : ∀ t, Tendsto (fun n => hG F g x n t) atTop (𝓝 (H t))) :
    ∃ O, HasShock θ F x H O := by
  obtain ⟨hs, hc⟩ := h.pos_of_angle
  have hc1 := Real.cos_le_one θ
  have htan : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  set c₀ := (K + Real.tan θ + 1)⁻¹ with hc₀
  have hden : (0 : ℝ) < K + Real.tan θ + 1 := by positivity
  have hc₀0 : 0 < c₀ := inv_pos.2 hden
  -- `P₂` stays away
  have hA0 : ∀ᶠ n in atTop, c₀ ≤ hA F x n := by
    have ht : Tendsto (fun n => Real.tan (F n).θ) atTop (𝓝 (Real.tan θ)) :=
      ((Real.continuousAt_tan.2 hc.ne').tendsto).comp h.angle
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    have h1 := (h.one_le_hG n).trans (h.hG_le_hA n)
    rw [hc₀, inv_le_iff_one_le_mul₀' hden]
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (h.hA_pos n).le
  set c := min (c₀ / 2) (Real.cos θ / 8) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcc₀ : c ≤ c₀ / 2 := min_le_left _ _
  have hc8 : c ≤ Real.cos θ / 8 := min_le_right _ _
  have hs1 := Real.sin_le_one θ
  let O : Set ℂ := {y | |dot y (tauV θ)| < c ∧ 1 / 4 < dot y (nuV θ)}
  have hO : IsOpen O := (isOpen_lt (continuous_dot_left _).abs continuous_const).inter
    (isOpen_lt continuous_const (continuous_dot_left _))
  have himpos : ∀ y ∈ O, 0 < y.im := by
    rintro y ⟨h1, h2⟩
    rw [im_eq θ y]
    have h3 := (abs_lt.1 h1).1
    have h5 : -(Real.cos θ / 8) ≤ dot y (tauV θ) * Real.sin θ := by nlinarith
    have h6 : Real.cos θ / 4 < dot y (nuV θ) * Real.cos θ := by nlinarith
    linarith
  have hGj : ∀ y : ℂ, Tendsto (fun z : ℕ × ℂ => hG F g x z.1 (dot z.2 (tauV (F z.1).θ)))
      (atTop ×ˢ 𝓝 y) (𝓝 (H (dot y (tauV θ)))) := fun y =>
    tendsto_comp_lipschitz (g := fun z : ℕ × ℂ => hG F g x z.1) (fun z => h.lip_hG z.1)
      ((hH _).comp tendsto_fst) (h.tendsto_dotT y)
  have him : ∀ y ∈ O, ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, 0 < z.2.im := fun y hy =>
    (tendsto_snd (f := atTop)).eventually
      (continuous_im.continuousAt.eventually (lt_mem_nhds (himpos y hy)))
  have hAT : ∀ y ∈ O, ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y,
      0 < hA F x z.1 + dot z.2 (tauV (F z.1).θ) := by
    intro y hy
    filter_upwards [(tendsto_fst (g := 𝓝 y)).eventually hA0,
      (h.tendsto_dotT y).eventually (lt_mem_nhds (abs_lt.1 hy.1).1)] with z h1 h2
    linarith
  have hdom : ∀ y ∈ O, dot y (nuV θ) < H (dot y (tauV θ)) → y ∈ Dom F x := by
    intro y hy hlt
    have hpos : 0 < dot y (nuV θ) := by linarith [hy.2]
    show ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, zoomPt F x z.1 z.2 ∈ region (F z.1)
    filter_upwards [h.zoom_small y, him y hy, hAT y hy,
      (h.tendsto_dotS y).eventually (lt_mem_nhds hpos),
      (h.tendsto_dotS y).eventually_lt (hGj y) hlt] with z h1 h2 h3 h4 h5
    exact h.zoom_mem z.1 h1 (h.im_zoom_nonneg_of_im z.1 h2.le) (by linarith [h.hS_pos z.1]) h3 h5
  have hbelow : ∀ y ∈ O, dot y (nuV θ) < H (dot y (tauV θ)) → y ∈ Comp F x := by
    intro y hy hlt
    set t := dot y (tauV θ) with ht
    set s := dot y (nuV θ) with hsd
    have hty := abs_lt.1 hy.1
    rcases le_or_gt s (3 / 8) with hs38 | hs38
    · apply h.ball_subset_Comp
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg y), norm_sq_frame θ y, ← ht, ← hsd]
      have hy2 : 1 / 4 < s := hy.2
      nlinarith
    · have hsub : (fun s : ℝ => (t * tauV θ + s * nuV θ : ℂ)) '' Icc (3 / 8) s ⊆ Dom F x := by
        rintro _ ⟨s', ⟨h1, h2⟩, rfl⟩
        obtain ⟨e1, e2⟩ := dot_frame θ t s'
        apply hdom
        · exact ⟨by rw [e1]; exact hy.1, by rw [e2]; linarith⟩
        · rw [e1, e2]; linarith
      refine subset_Comp (isPreconnected_fibre θ t (3 / 8) s) hsub
        (y := (t * tauV θ + (3 / 8 : ℝ) * nuV θ : ℂ)) ⟨3 / 8, ⟨le_rfl, hs38.le⟩, rfl⟩ ?_
        ⟨s, ⟨hs38.le, le_rfl⟩, (frame_decomp θ y).symm⟩
      apply h.ball_subset_Comp
      obtain ⟨e1, e2⟩ := dot_frame θ t (3 / 8)
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_frame θ, e1, e2]
      nlinarith
  refine ⟨O, hHc, hO, ?_, hbelow, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := dot_frame θ 0 (H 0)
    have h1 : 1 ≤ H 0 := ge_of_tendsto (hH 0) (Eventually.of_forall h.one_le_hG)
    exact ⟨by rw [e1, abs_zero]; exact hc0, by rw [e2]; linarith⟩
  · intro y hy hlt
    have hpos : 0 < dot y (nuV θ) := by linarith [hy.2]
    refine at_point (p := fun z : ℕ × ℂ => zoomPt F x z.1 z.2 ∉ region (F z.1) ∧
      0 < coordS (F z.1).θ (zoomPt F x z.1 z.2)) ?_
    filter_upwards [h.zoom_small y, him y hy, (h.tendsto_dotS y).eventually (lt_mem_nhds hpos),
      (hGj y).eventually_lt (h.tendsto_dotS y) hlt] with z h1 h2 h4 h5
    have h2' := h.im_zoom_nonneg_of_im z.1 h2.le
    refine ⟨h.zoom_notMem z.1 h1 h2' h5, ?_⟩
    rw [coordS_eq h2', h.coord_zoomS]
    exact mul_pos (h.clearance_pos _) (by linarith [h.hS_pos z.1])
  · intro y hy heq
    set t := dot y (tauV θ) with ht
    let w : ℕ → ℂ := fun n => t * tauV (F n).θ + (hG F g x n t : ℝ) * nuV (F n).θ
    have hw : Tendsto w atTop (𝓝 y) := by
      have h1 : Tendsto w atTop (𝓝 (t * tauV θ + (H t : ℝ) * nuV θ)) :=
        (((continuous_tauV.tendsto θ).comp h.angle).const_mul _).add
          (((continuous_ofReal.tendsto _).comp (hH t)).mul
            ((continuous_nuV.tendsto θ).comp h.angle))
      rwa [← heq, ht, ← frame_decomp θ y] at h1
    have hjoint : Tendsto (fun n => (n, w n)) atTop (atTop ×ˢ 𝓝 y) := tendsto_id.prodMk hw
    refine ⟨w, hw, ?_⟩
    filter_upwards [hjoint.eventually (h.zoom_small y), hjoint.eventually (him y hy),
      hjoint.eventually (hAT y hy), (hH t).eventually (lt_mem_nhds (by
        rw [← heq]; linarith [hy.2] : 0 < H t))] with n h1 h2 h3 h4
    have hR := h.clearance_pos n
    obtain ⟨e1, e2⟩ := dot_frame (F n).θ t (hG F g x n t)
    have e1' : dot (w n) (tauV (F n).θ) = t := e1
    have e2' : dot (w n) (nuV (F n).θ) = hG F g x n t := e2
    have him' : 0 < (zoomPt F x n (w n)).im := by
      simp only [zoomPt, add_im, im_ofReal_mul]
      exact add_pos_of_nonneg_of_pos (h.im n) (mul_pos hR h2)
    have hTδ : coordT (F n).θ (zoomPt F x n (w n)) < δ :=
      (le_abs_self _).trans_lt ((abs_coordT_le _ _).trans_lt h1)
    have a := h.coord_zoomS n (w n)
    have b := h.coord_zoomA n (w n)
    have d := h.coord_zoomG n (w n)
    rw [e1', e2', sub_self, mul_zero] at d
    have b' := mul_pos hR h3
    have hT0 : -footT (F n) < coordT (F n).θ (zoomPt F x n (w n)) := by
      rw [coordT_eq him'.le]; linarith
    refine ⟨him', ?_, hT0, ?_⟩
    · rw [coordS_eq him'.le, a, e2']
      exact mul_pos hR (by linarith [h.hS_pos n])
    · rw [← h.eq n _ ⟨hT0.le, hTδ⟩, coordS_eq him'.le, coordT_eq him'.le]
      linarith

/-- **The shock escapes.** Then `P₂` escapes too, a wedge side is at distance `1`, and an open
piece of it bounds the component of the unit ball. -/
theorem wedge_piece (h : Zoom θ δ K F g x) (hH : Tendsto (fun n => hG F g x n 0) atTop atTop)
    {σ : ℝ} (hσ : Tendsto (hS F x) atTop (𝓝 σ)) : ∃ p O, HasWedge θ F x p O := by
  obtain ⟨hs, hc⟩ := h.pos_of_angle
  have htan : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hden : (0 : ℝ) < K + Real.tan θ + 1 := by positivity
  have hσ0 : 0 ≤ σ := ge_of_tendsto hσ (Eventually.of_forall fun n => (h.hS_pos n).le)
  have hAt : Tendsto (hA F x) atTop atTop := by
    have ht : Tendsto (fun n => Real.tan (F n).θ) atTop (𝓝 (Real.tan θ)) :=
      ((Real.continuousAt_tan.2 hc.ne').tendsto).comp h.angle
    refine tendsto_atTop_mono' _ ?_ (hH.atTop_div_const hden)
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    rw [div_le_iff₀ hden, mul_comm]
    refine (h.hG_le_hA n).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (h.hA_pos n).le
  have hnear : ∀ᶠ n in atTop, hS F x n ≤ 1 ∧ -1 ≤ hT F x n := by
    filter_upwards [hH.eventually_ge_atTop (2 * (K + 1)), hAt.eventually_ge_atTop 2] with n h1 h2
    exact h.wedge_near n h1 h2
  have hGj : ∀ y : ℂ, ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y,
      dot z.2 (nuV (F z.1).θ) < hG F g x z.1 (dot z.2 (tauV (F z.1).θ)) := by
    intro y
    have hT' : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, |dot z.2 (tauV (F z.1).θ)| < |dot y (tauV θ)| + 1 :=
      (h.tendsto_dotT y).abs.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hT', (h.tendsto_dotS y).eventually (gt_mem_nhds (lt_add_one _)),
      (tendsto_fst (g := 𝓝 y)).eventually (hH.eventually_gt_atTop
        (dot y (nuV θ) + 1 + K * (|dot y (tauV θ)| + 1)))] with z h1 h2 h3
    have h4 := (le_abs_self _).trans ((h.lip_hG z.1).dist_le_mul 0 (dot z.2 (tauV (F z.1).θ)))
    rw [Real.dist_eq, zero_sub, abs_neg] at h4
    have h5 : (K : ℝ) * |dot z.2 (tauV (F z.1).θ)| ≤ K * (|dot y (tauV θ)| + 1) := by gcongr
    linarith
  have hAT : ∀ y : ℂ, ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y,
      0 < hA F x z.1 + dot z.2 (tauV (F z.1).θ) := by
    intro y
    filter_upwards [(tendsto_fst (g := 𝓝 y)).eventually (hAt.eventually_gt_atTop
        (1 - dot y (tauV θ))),
      (h.tendsto_dotT y).eventually (lt_mem_nhds (sub_one_lt _))] with z h1 h2
    linarith
  have hsj : ∀ y : ℂ, Tendsto (fun z : ℕ × ℂ => hS F x z.1 + dot z.2 (nuV (F z.1).θ))
      (atTop ×ˢ 𝓝 y) (𝓝 (σ + dot y (nuV θ))) := fun y =>
    (hσ.comp tendsto_fst).add (h.tendsto_dotS y)
  -- the strip next to the wedge side, and the quadrant above the centre
  let W₁ : Set ℂ := {y | 3 / 2 < dot y (tauV θ)} ∩ {y | -σ < dot y (nuV θ)}
  let W₂ : Set ℂ := {y | 0 < dot y (tauV θ)} ∩ {y | 0 < dot y (nuV θ)}
  have hlin : ∀ w, IsLinearMap ℝ fun y : ℂ => dot y w := fun w =>
    ⟨fun a b => by simp only [dot, add_re, add_im]; ring,
      fun r a => by simp only [dot, real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]; ring⟩
  have hconv : ∀ a b, Convex ℝ ({y : ℂ | a < dot y (tauV θ)} ∩ {y | b < dot y (nuV θ)}) :=
    fun a b => (convex_halfSpace_gt (hlin _) a).inter (convex_halfSpace_gt (hlin _) b)
  have hW₁ : W₁ ⊆ Dom F x := by
    rintro y ⟨h1, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    show ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, zoomPt F x z.1 z.2 ∈ region (F z.1)
    filter_upwards [h.zoom_small y, hGj y, hAT y,
      (hsj y).eventually (lt_mem_nhds (by linarith : 0 < σ + dot y (nuV θ))),
      (h.tendsto_dotT y).eventually (lt_mem_nhds h1),
      (tendsto_fst (g := 𝓝 y)).eventually hnear] with z a1 a2 a3 a4 a5 a6
    refine h.zoom_mem z.1 a1 ?_ a4 a3 a2
    rw [h.im_zoom]
    have := h.sin_pos z.1
    have := h.cos_pos z.1
    have := h.clearance_pos z.1
    have : 0 < hT F x z.1 + dot z.2 (tauV (F z.1).θ) := by linarith [a6.2]
    positivity
  have hW₂ : W₂ ⊆ Dom F x := by
    rintro y ⟨h1, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    have hyim : 0 < y.im := by rw [im_eq θ y]; positivity
    show ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y, zoomPt F x z.1 z.2 ∈ region (F z.1)
    filter_upwards [h.zoom_small y, hGj y, hAT y,
      (h.tendsto_dotS y).eventually (lt_mem_nhds h2),
      (tendsto_snd (f := atTop)).eventually
        (continuous_im.continuousAt.eventually (lt_mem_nhds hyim))] with z a1 a2 a3 a4 a5
    exact h.zoom_mem z.1 a1 (h.im_zoom_nonneg_of_im z.1 a5.le) (by linarith [h.hS_pos z.1]) a3 a2
  have hC₂ : W₂ ⊆ Comp F x := by
    obtain ⟨e1, e2⟩ := dot_frame θ (1 / 4) (1 / 4)
    refine subset_Comp (hconv 0 0).isPreconnected hW₂
      (y := ((1 / 4 : ℝ) * tauV θ + (1 / 4 : ℝ) * nuV θ : ℂ))
      ⟨by simp only [mem_ofPred_eq, e1]; norm_num, by simp only [mem_ofPred_eq, e2]; norm_num⟩ ?_
    apply h.ball_subset_Comp
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_frame θ, e1, e2]
    norm_num
  have hC₁ : W₁ ⊆ Comp F x := by
    obtain ⟨e1, e2⟩ := dot_frame θ 2 1
    refine subset_Comp (hconv (3 / 2) (-σ)).isPreconnected hW₁
      (y := ((2 : ℝ) * tauV θ + (1 : ℝ) * nuV θ : ℂ))
      ⟨by simp only [mem_ofPred_eq, e1]; norm_num, by simp only [mem_ofPred_eq, e2]; linarith⟩ ?_
    exact hC₂ ⟨by simp only [mem_ofPred_eq, e1]; norm_num,
      by simp only [mem_ofPred_eq, e2]; norm_num⟩
  let p : ℂ := (2 : ℝ) * tauV θ + (-σ : ℝ) * nuV θ
  obtain ⟨e1, e2⟩ : dot p (tauV θ) = 2 ∧ dot p (nuV θ) = -σ := dot_frame θ 2 (-σ)
  have hpν : ∀ y, dot (y - p) (nuV θ) = σ + dot y (nuV θ) := fun y => by
    have : dot (y - p) (nuV θ) = dot y (nuV θ) - dot p (nuV θ) := by
      simp only [dot, sub_re, sub_im]; ring
    rw [this, e2]; ring
  refine ⟨p, {y | 3 / 2 < dot y (tauV θ)} ∩ {y | -(Real.sin θ / 4) < σ + dot y (nuV θ)}, ?_, ?_,
    ?_, ?_⟩
  · exact (isOpen_lt continuous_const (continuous_dot_left _)).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_dot_left _)))
  · exact ⟨by simp only [mem_ofPred_eq, e1]; norm_num,
      by simp only [mem_ofPred_eq, e2]; linarith⟩
  · rintro y ⟨h1, -⟩ h2
    rw [hpν] at h2
    exact hC₁ ⟨h1, by simp only [mem_ofPred_eq]; linarith⟩
  · rintro y ⟨h1, h1'⟩ h2
    simp only [mem_ofPred_eq] at h1 h1'
    rw [hpν] at h2
    have hsin : Tendsto (fun n => Real.sin (F n).θ) atTop (𝓝 (Real.sin θ)) :=
      (Real.continuous_sin.tendsto θ).comp h.angle
    refine at_point (p := fun z : ℕ × ℂ => coordS (F z.1).θ (zoomPt F x z.1 z.2) < 0) ?_
    filter_upwards [(hsj y).eventually (gt_mem_nhds h2), (hsj y).eventually (lt_mem_nhds h1'),
      (h.tendsto_dotT y).eventually (lt_mem_nhds h1), (tendsto_fst (g := 𝓝 y)).eventually hnear,
      (tendsto_fst (g := 𝓝 y)).eventually
        (hsin.eventually (lt_mem_nhds (half_lt_self hs)))] with z a1 a2 a3 a4 a5
    have hR := h.clearance_pos z.1
    have hcz := h.cos_pos z.1
    have hc1 := Real.cos_le_one (F z.1).θ
    have him : 0 ≤ (zoomPt F x z.1 z.2).im := by
      rw [h.im_zoom]
      refine mul_nonneg hR.le ?_
      have b1 : 1 / 2 * Real.sin (F z.1).θ ≤
          (hT F x z.1 + dot z.2 (tauV (F z.1).θ)) * Real.sin (F z.1).θ :=
        mul_le_mul_of_nonneg_right (by linarith [a4.2]) (h.sin_pos z.1).le
      nlinarith
    rw [coordS_eq him, h.coord_zoomS]
    exact mul_neg_of_pos_of_neg hR a1

/-- **The alternative.** After passing to a subsequence the component of the unit ball has a
shock piece or an open wedge piece in its boundary. -/
theorem exists_piece (h : Zoom θ δ K F g x) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ((∃ H O, HasShock θ (F ∘ k) (x ∘ k) H O) ∨ ∃ p O, HasWedge θ (F ∘ k) (x ∘ k) p O) := by
  by_cases hb : ∃ M, ∃ᶠ n in atTop, hG F g x n 0 ≤ M
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨k₁, hk₁, hk₁M⟩ := extraction_of_frequently_atTop hM
    have h1 := h.comp hk₁.tendsto_atTop
    obtain ⟨k₂, H, hk₂, hHL, hHt⟩ := exists_subseq_lipschitz
      (g := fun n => hG F g x (k₁ n)) (fun n => h.lip_hG _) 0 (M := M)
      (fun n => abs_le.2 ⟨by linarith [h.one_le_hG (k₁ n), hk₁M n], hk₁M n⟩)
    exact ⟨k₁ ∘ k₂, hk₁.comp hk₂, Or.inl ⟨H,
      (h1.comp hk₂.tendsto_atTop).shock_piece hHL.continuous hHt⟩⟩
  · push Not at hb
    have hH : Tendsto (fun n => hG F g x n 0) atTop atTop :=
      tendsto_atTop.2 fun M => (hb M).mono fun n hn => hn.le
    have hev : ∀ᶠ n in atTop, hS F x n ∈ Icc (0 : ℝ) 1 := by
      have hA2 : ∀ᶠ n in atTop, 2 ≤ hA F x n := by
        have hc := h.pos_of_angle.2
        have ht : Tendsto (fun n => Real.tan (F n).θ) atTop (𝓝 (Real.tan θ)) :=
          ((Real.continuousAt_tan.2 hc.ne').tendsto).comp h.angle
        filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)),
          hH.eventually_ge_atTop (2 * (K + |Real.tan θ| + 1))] with n h1 h2
        have h3 := h.hG_le_hA n
        by_contra hcon
        push Not at hcon
        have h4 := h.hA_pos n
        have h5 : (K + Real.tan (F n).θ) * hA F x n ≤ (K + |Real.tan θ| + 1) * hA F x n :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Real.tan θ)]) h4.le
        have h6 : (K + |Real.tan θ| + 1) * hA F x n < (K + |Real.tan θ| + 1) * 2 := by gcongr
        linarith
      filter_upwards [hA2, hH.eventually_ge_atTop (2 * (K + 1))] with n h1 h2
      exact ⟨(h.hS_pos n).le, (h.wedge_near n h2 h1).1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨σ, -, k, hk, hkσ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun n => hS F x (n + N)) (fun n => hN _ (Nat.le_add_left _ _))
    have hk' : StrictMono fun n => k n + N := fun a b hab => Nat.add_lt_add_right (hk hab) N
    exact ⟨fun n => k n + N, hk', Or.inr
      ((h.comp hk'.tendsto_atTop).wedge_piece (hH.comp hk'.tendsto_atTop) hkσ)⟩

end WedgeShock.Zoom
