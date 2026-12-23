import Gasull.Plane

/-! One system with exactly two limit cycles. -/

open Set Filter Topology Real Metric intervalIntegral

namespace Gasull

theorem crv_pos {y c s : ℝ} (h : s^2 + c^2 = 1) (h1 : 0 < y) (h2 : y ≤ 1/500) : 0 < crv y c s := by
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c])
  have p1 : ∀ x : ℝ, |x| ≤ 1 → ∀ n : ℕ, |x^n| ≤ 1 := fun x hx n => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have pm : ∀ i j : ℕ, |c^i*s^j| ≤ 1 := fun i j => by
    rw [abs_mul]; exact (mul_le_mul (p1 c hc i) (p1 s hs j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hy : 500 ≤ 1/y := by rw [le_div_iff₀ h1]; linarith
  have b1 : |c^2 - s^2| ≤ 2 := by
    have := pm 2 0; have := pm 0 2; simp only [abs_le, pow_zero, mul_one, one_mul] at *
    constructor <;> linarith [this.1, this.2]
  have b2 : |c^3 + s^3| ≤ 2 := by
    have i := pm 3 0; have j := pm 0 3; simp only [abs_le, pow_zero, mul_one, one_mul] at *
    constructor <;> linarith [i.1, i.2, j.1, j.2]
  have b3 : |(c^2 - s^2) - c*s*(c^2 - s^2) + 2*c^2*s^2| ≤ 6 := by
    have i := pm 2 0; have j := pm 0 2; have k := pm 3 1; have l := pm 1 3; have m := pm 2 2
    simp only [abs_le, pow_zero, mul_one, one_mul, pow_one] at *
    constructor <;> nlinarith [i.1, i.2, j.1, j.2, k.1, k.2, l.1, l.2, m.1, m.2]
  have b4 : |s*c| ≤ 1 := by have := pm 1 1; rwa [pow_one, pow_one, mul_comm] at this
  have y2 : 0 < y^2 := by positivity
  have y3 : 0 < y^3 := by positivity
  have y2' : y^2 ≤ 1 := by nlinarith
  have y3' : y^3 ≤ 1 := by nlinarith [mul_pos h1 y2]
  have q : ∀ x K z : ℝ, |x| ≤ K → 0 < z → z ≤ 1 → -K ≤ x*z ∧ x*z ≤ K := fun x K z hx hz hz1 => by
    have hK := (abs_nonneg x).trans hx
    have := abs_le.1 (show |x*z| ≤ K by
      rw [abs_mul, abs_of_pos hz]; nlinarith [abs_nonneg x])
    exact this
  have c1 := q _ _ y b1 h1 (by linarith)
  have c2 := q _ _ _ b2 y2 y2'
  have c3 := q _ _ _ b3 y3 y3'
  have c4 := q _ _ y b4 h1 (by linarith)
  have hc' := abs_le.1 hc; have hs' := abs_le.1 hs
  unfold crv
  linarith [c1.1, c2.2, c3.1, c4.2, hc'.1, hs'.2]

/-- The example: `F = -10⁻¹² + x + y + x²/200000 + 4xy`. -/
theorem two_sols : ∃ u w, Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) u ∧
    Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) w ∧ u ≠ w := by
  have h2 := two_pi_pos'
  set a : ℝ := -1/10^12 with ha
  set M := linR 1 1 with hM
  set C := quadG (1/200000) 4 0 with hC
  have cM : Continuous M := linR_cont 1 1
  have cC : Continuous C := quadG_cont _ 4 0
  let W : ℝ → ℝ → ℝ := fun y t => crv y (cos t) (sin t)
  let W' : ℝ → ℝ → ℝ := fun y t => crv' y (cos t) (sin t)
  have pW : ∀ y, 0 < y → y ≤ 1/500 → ∀ t, 0 < W y t := fun y h1 h3 t =>
    crv_pos (sin_sq_add_cos_sq t) h1 h3
  have dW : ∀ y t, HasDerivAt (W y) (W' y t) t := hasDerivAt_crv
  have perW : ∀ y, W y (2*π) = W y 0 := fun y => by simp [W]
  have eW : ∀ y, 0 < y → y ≤ 1/500 → ∀ t, -a*W y t - M t - C t/W y t - W' y t
      = -(dfc y (cos t) (sin t))/W y t := fun y h1 h3 t => by
    have := pW y h1 h3 t
    have e : dfc y (cos t) (sin t) = W y t*W' y t - 1/10^12*W y t^2 + (cos t + sin t)*W y t
      + (1/200000*cos t^2 + 4*(cos t*sin t)) := rfl
    rw [e, hM, hC, ha, linR, quadG]; field_simp; ring
  have s1 : ∀ t, 0 < -a*W (1/500) t - M t - C t/W (1/500) t - W' (1/500) t := fun t => by
    rw [eW _ (by norm_num) le_rfl]
    exact div_pos (neg_pos.2 (dfc1 (sin_sq_add_cos_sq t))) (pW _ (by norm_num) le_rfl t)
  have s2 : ∀ t, 0 < -1*(-a*W (1/1000) t - M t - C t/W (1/1000) t - W' (1/1000) t) := fun t => by
    rw [eW _ (by norm_num) (by norm_num)]
    have := div_pos (dfc2 (sin_sq_add_cos_sq t)) (pW (1/1000) (by norm_num) (by norm_num) t)
    rw [neg_div]; linarith
  have s3 : ∀ t, 0 < -a*W (1/2000) t - M t - C t/W (1/2000) t - W' (1/2000) t := fun t => by
    rw [eW _ (by norm_num) (by norm_num)]
    exact div_pos (neg_pos.2 (dfc3 (sin_sq_add_cos_sq t)))
      (pW _ (by norm_num) (by norm_num) t)
  have o12 : W (1/500) 0 < W (1/1000) 0 := by simp only [W, crv, cos_zero, sin_zero]; norm_num
  have o23 : W (1/1000) 0 < W (1/2000) 0 := by simp only [W, crv, cos_zero, sin_zero]; norm_num
  have ea : ∀ f : ℝ → ℝ, aff f (fun _ => 0) 0 = f := fun f => by funext t; simp [aff]
  obtain ⟨U, cU, pU, hU⟩ := family_above (a0 := a) (a1 := 0) (m1 := 0) (m2 := 0)
    (X := W (1/2000) 0) cM (continuous_const (y := (0:ℝ))) cC (continuous_const (y := (0:ℝ)))
    (pW (1/500) (by norm_num) le_rfl) (dW _) (o12.trans o23).le le_rfl (fun μ hμ t => by
      have : μ = 0 := le_antisymm hμ.2 hμ.1
      rw [this, ea, ea, zero_mul, add_zero]; linarith [s1 t])
  have hV : ∀ x ∈ Icc (W (1/500) 0) (W (1/2000) 0), Arc a M C (U x 0) ∧ U x 0 0 = x :=
    fun x hx => by
      obtain ⟨h3, h4, -⟩ := hU x hx 0 ⟨le_rfl, le_rfl⟩
      rw [ea, ea] at h3
      exact ⟨by simpa using h3, h4⟩
  let g := fun x => U x 0 (2*π) - x
  have cg : Continuous g :=
    (cU.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).sub continuous_id
  have g1 : 0 < g (W (1/500) 0) := by
    obtain ⟨h3, h4⟩ := hV _ ⟨le_rfl, (o12.trans o23).le⟩
    have := h3.gt_curve cC (pW _ (by norm_num) le_rfl) (dW _) h4 (σ := 1)
      (fun t => by rw [one_mul]; exact s1 t)
    rwa [perW, one_mul] at this
  have g2 : g (W (1/1000) 0) < 0 := by
    obtain ⟨h3, h4⟩ := hV _ ⟨o12.le, o23.le⟩
    have := h3.gt_curve cC (pW _ (by norm_num) (by norm_num)) (dW _) h4 s2
    rw [perW] at this; simp only [g]; linarith
  have g3 : 0 < g (W (1/2000) 0) := by
    obtain ⟨h3, h4⟩ := hV _ ⟨(o12.trans o23).le, le_rfl⟩
    have := h3.gt_curve cC (pW _ (by norm_num) (by norm_num)) (dW _) h4 (σ := 1)
      (fun t => by rw [one_mul]; exact s3 t)
    rwa [perW, one_mul] at this
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' o12.le cg.continuousOn ⟨g2, g1⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo o23.le cg.continuousOn ⟨g2, g3⟩
  have close : ∀ x ∈ Icc (W (1/500) 0) (W (1/2000) 0), g x = 0 → ∃ v, Sol a M C v ∧ v 0 = x := by
    intro x hx h0
    obtain ⟨h3, h4⟩ := hV x hx
    obtain ⟨v, hv, ev⟩ := h3.extend (by rw [h4]; exact sub_eq_zero.1 h0) (linR_per 1 1)
      (quadG_per _ 4 0)
    exact ⟨v, hv, by rw [ev 0 ⟨le_rfl, h2.le⟩, h4]⟩
  obtain ⟨u, hu, u0⟩ := close x ⟨hx.1.le, hx.2.le.trans o23.le⟩ hx0
  obtain ⟨w, hw, w0⟩ := close y ⟨o12.le.trans hy.1.le, hy.2.le⟩ hy0
  refine ⟨u, w, hu, hw, fun e => ?_⟩
  rw [e, w0] at u0
  linarith [hx.2, hy.1]

theorem exactly_two :
    {γ | IsLimitCycle (field (-1/10^12) 1 1 (1/200000) 4 0) γ}.encard = 2 := by
  refine le_antisymm (at_most_two _ _ _ _ _ _) ?_
  obtain ⟨u, w, hu, hw, hne⟩ := two_sols
  have hle : {v | Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) v}.encard ≤ 2 :=
    (scalar_general _ _ _ _ _ _).resolve_right fun h => by have := h.1; norm_num at this
  have cC := quadG_cont (1/200000) 4 0
  have all : ∀ v, Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) v → v = u ∨ v = w := by
    have hsub : ({u, w} : Set (ℝ → ℝ)) ⊆ {v | Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) v} := by
      rintro v (rfl | rfl) <;> assumption
    have heq := (Set.toFinite ({u, w} : Set (ℝ → ℝ))).eq_of_subset_of_encard_le hsub
      (by rw [Set.encard_pair hne]; exact hle)
    intro v hv
    have : v ∈ ({u, w} : Set (ℝ → ℝ)) := heq ▸ hv
    simpa using this
  have cyc : ∀ {p q : ℝ → ℝ}, Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) p →
      Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) q → p ≠ q →
      (∀ v, Sol (-1/10^12) (linR 1 1) (quadG (1/200000) 4 0) v → v = p ∨ v = q) →
      IsLimitCycle (field (-1/10^12) 1 1 (1/200000) 4 0) (range (pt p)) := by
    intro p q hp hq hpq hall
    refine ⟨hp.orbit_plane, (range (pt q))ᶜ, ?_, ?_, fun γ' h1 h2 => ?_⟩
    · rw [hq.range_eq]; exact (isCompact_Icc.image hq.pt_cont).isClosed.isOpen_compl
    · rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
      exact hpq (hp.eq_of_pt cC hq hs.symm)
    · obtain ⟨v, hv, rfl⟩ := exists_sol h1
      rcases hall v hv with rfl | rfl
      · rfl
      · exact absurd ⟨0, rfl⟩ (h2 ⟨0, rfl⟩)
  have hd : range (pt u) ≠ range (pt w) := fun e => by
    obtain ⟨s, hs⟩ : pt u 0 ∈ range (pt w) := e ▸ ⟨0, rfl⟩
    exact hne (hu.eq_of_pt cC hw hs.symm)
  rw [← Set.encard_pair hd]
  refine Set.encard_le_encard ?_
  rintro γ (rfl | rfl)
  · exact cyc hu hw hne all
  · exact cyc hw hu hne.symm fun v hv => (all v hv).symm

end Gasull
