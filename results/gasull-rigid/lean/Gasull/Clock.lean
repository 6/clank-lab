import Gasull.Branches

/-! Comparison of two half turns after changing time in each. -/

open Set Filter Topology Real intervalIntegral

namespace Gasull

theorem cot_lt {t θ : ℝ} (ht : 0 < t) (h : t < θ) (hθ : θ < π) :
    0 < cos t/sin t - cos θ/sin θ := by
  have s1 := sin_pos_of_pos_of_lt_pi ht (h.trans hθ)
  have s2 := sin_pos_of_pos_of_lt_pi (ht.trans h) hθ
  have s3 := sin_pos_of_pos_of_lt_pi (sub_pos.2 h) (by linarith)
  rw [sin_sub] at s3
  have e : cos t/sin t - cos θ/sin θ = (sin θ*cos t - cos θ*sin t)/(sin t*sin θ) := by field_simp
  rw [e]; positivity

theorem clock_compare {p1 p2 g1 g2 : ℝ → ℝ} {a : ℝ} (ha : a ≤ 0)
    (cp1 : ContinuousOn p1 (Icc 0 π)) (cp2 : ContinuousOn p2 (Icc 0 π))
    (cg1 : Continuous g1) (cg2 : Continuous g2)
    (h10 : p1 0 = 0) (h20 : p2 0 = 0) (h1π : p1 π = 0) (h2π : p2 π = 0)
    (g1pos : ∀ t ∈ Ioo 0 π, 0 < g1 t) (g2pos : ∀ t ∈ Ioo 0 π, 0 < g2 t)
    (d1 : ∀ t ∈ Ioo 0 π, HasDerivAt p1 (g1 t*(cos t/sin t - a - p1 t)) t)
    (d2 : ∀ t ∈ Ioo 0 π, HasDerivAt p2 (g2 t*(cos t/sin t + a - p2 t)) t)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), g2 t < g1 t)
    (hc : ∀ t ∈ Ioo 0 π, p2 t ≤ p1 t → g2 t < g1 t) :
    ∫ t in (0:ℝ)..π, g2 t < ∫ t in (0:ℝ)..π, g1 t := by
  have hπ := pi_pos
  by_contra hn
  have hn := not_lt.1 hn
  let T1 := fun t => ∫ x in (0:ℝ)..t, g1 x
  let T2 := fun t => ∫ x in (0:ℝ)..t, g2 x
  have D1 : ∀ t, HasDerivAt T1 (g1 t) t := fun t => cg1.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have D2 : ∀ t, HasDerivAt T2 (g2 t) t := fun t => cg2.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have C1 : Continuous T1 := continuous_iff_continuousAt.2 fun t => (D1 t).continuousAt
  have C2 : Continuous T2 := continuous_iff_continuousAt.2 fun t => (D2 t).continuousAt
  have T10 : T1 0 = 0 := integral_same
  have T20 : T2 0 = 0 := integral_same
  have M1 : StrictMonoOn T1 (Icc 0 π) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    C1.continuousOn fun x hx => by rw [interior_Icc] at hx; rw [(D1 x).deriv]; exact g1pos x hx
  have M2 : StrictMonoOn T2 (Icc 0 π) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    C2.continuousOn fun x hx => by rw [interior_Icc] at hx; rw [(D2 x).deriv]; exact g2pos x hx
  obtain ⟨h, ch, hI, hO, hh0, hh1, hD⟩ := exists_inverse hπ C2.continuousOn M2
  have m0 : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl, hπ.le⟩
  have mπ : π ∈ Icc (0:ℝ) π := ⟨hπ.le, le_rfl⟩
  have hT : T1 π ≤ T2 π := hn
  let θ := fun t => h (T1 t)
  have cθ : Continuous θ := ch.comp C1
  have mem : ∀ t ∈ Icc 0 π, T1 t ∈ Icc (T2 0) (T2 π) := fun t ht => by
    rw [T20, ← T10]
    exact ⟨M1.monotoneOn m0 ht ht.1, (M1.monotoneOn ht mπ ht.2).trans hT⟩
  have mem' : ∀ t ∈ Ioo 0 π, T1 t ∈ Ioo (T2 0) (T2 π) := fun t ht => by
    rw [T20, ← T10]
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨M1 m0 ht' ht.1, (M1 ht' mπ ht.2).trans_le hT⟩
  have θI : ∀ t ∈ Icc 0 π, θ t ∈ Icc 0 π ∧ T2 (θ t) = T1 t := fun t ht => hI _ (mem t ht)
  have θO : ∀ t ∈ Ioo 0 π, θ t ∈ Ioo 0 π := fun t ht => hO _ (mem' t ht)
  have θ0 : θ 0 = 0 := (congrArg h (T10.trans T20.symm)).trans hh0
  have dθ : ∀ t ∈ Ioo 0 π, HasDerivAt θ (g1 t/g2 (θ t)) t := fun t ht => by
    have h1 := hD _ (mem' t ht) _ (D2 _) (g2pos _ (θO t ht)).ne'
    exact (h1.comp t (D1 t)).congr_deriv (by simp only [θ]; ring)
  -- the difference at matched times is positive while `θ` is ahead
  have key : ∀ s ∈ Ioc 0 π, (∀ t ∈ Ioo 0 s, t < θ t) → 0 < p1 s - p2 (θ s) := by
    intro s hs hlt
    let F := fun t => (p1 t - p2 (θ t))*exp (T1 t)
    have hF : ∀ t ∈ Ioo 0 s, HasDerivAt F
        (g1 t*(cos t/sin t - cos (θ t)/sin (θ t) - 2*a)*exp (T1 t)) t := fun t ht => by
      have ht' : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans_le hs.2⟩
      have hg := (g2pos _ (θO t ht')).ne'
      have h1 := ((d1 t ht').sub ((d2 _ (θO t ht')).comp t (dθ t ht'))).mul (D1 t).exp
      refine h1.congr_deriv ?_
      simp only [Pi.sub_apply, Function.comp]
      field_simp; ring
    have cF : ContinuousOn F (Icc 0 s) := by
      have i : Icc 0 s ⊆ Icc 0 π := Icc_subset_Icc_right hs.2
      exact ((cp1.mono i).sub (cp2.comp cθ.continuousOn fun t ht => (θI t (i ht)).1)).mul
        (by fun_prop)
    have mF : StrictMonoOn F (Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc _ _) cF
      fun x hx => by
        rw [interior_Icc] at hx
        have hx' : x ∈ Ioo 0 π := ⟨hx.1, hx.2.trans_le hs.2⟩
        rw [(hF x hx).deriv]
        have := cot_lt hx.1 (hlt x hx) (θO x hx').2
        have := g1pos x hx'
        exact mul_pos (mul_pos this (by linarith)) (exp_pos _)
    have := mF ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    simp only [F, θ0, h10, h20, sub_self, zero_mul] at this
    exact pos_of_mul_pos_left this (exp_pos _).le
  -- `θ` starts ahead
  obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  have hε : 0 < ε := hε
  have start : ∀ t ∈ Ioo 0 (min ε π), t < θ t := by
    intro t ht
    have h1 : StrictMonoOn (fun t => T1 t - T2 t) (Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (C1.sub C2).continuousOn fun x hx => by
        rw [interior_Icc] at hx
        have d : HasDerivAt (fun t => T1 t - T2 t) _ x := (D1 x).sub (D2 x)
        rw [d.deriv]
        exact sub_pos.2 (hε' ⟨hx.1, hx.2.trans (ht.2.trans_le (min_le_left _ _))⟩)
    have h2 := h1 ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    simp only [T10, T20, sub_self] at h2
    have ht' : t ∈ Icc 0 π := ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    obtain ⟨h3, h4⟩ := θI t ht'
    exact (M2.lt_iff_lt ht' h3).1 (by rw [h4]; linarith)
  have ahead : ∀ t ∈ Ioo 0 π, t < θ t := by
    intro t1 ht1
    by_contra hc1
    have hc1 := not_lt.1 hc1
    obtain ⟨p, hp0, hp⟩ := exists_between (lt_min ht1.1 (lt_min hε hπ))
    have hp1 : p < t1 := hp.trans_le (min_le_left _ _)
    have hp2 : p < min ε π := hp.trans_le (min_le_right _ _)
    obtain ⟨s, hs1, hs2, hs3⟩ := first_nonpos (f := fun t => θ t - t) hp1.le
      (by fun_prop) (sub_pos.2 (start p ⟨hp0, hp2⟩)) (sub_nonpos.2 hc1)
    have hsO : s ∈ Ioo 0 π := ⟨hp0.trans hs1.1, hs1.2.trans_lt ht1.2⟩
    have hs2 : θ s = s := sub_eq_zero.1 hs2
    have h1 := key s (Ioo_subset_Ioc_self hsO) fun t ht => by
      rcases le_or_gt p t with h | h
      · exact sub_pos.1 (hs3 t ⟨h, ht.2⟩)
      · exact start t ⟨ht.1, h.trans hp2⟩
    rw [hs2] at h1
    have h2 := hc s hsO (sub_pos.1 h1).le
    have h3 := (dθ s hsO).sub (hasDerivAt_id s)
    rw [hs2] at h3
    have h4 := eventually_left h3 (sub_pos.2 ((one_lt_div (g2pos s hsO)).2 h2))
    have h5 : ∀ᶠ y in 𝓝[<] s, y ∈ Ico p s := Ico_mem_nhdsLT hs1.1
    obtain ⟨y, hy, hy'⟩ := (h4.and h5).exists
    have h6 := hs3 y hy'
    simp only [Pi.sub_apply, id, hs2] at hy
    linarith
  have hend : π ≤ θ π := by
    have h1 : Tendsto (fun t => θ t - t) (𝓝[<] π) (𝓝 (θ π - π)) :=
      ((cθ.sub continuous_id).tendsto π).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[<] π, 0 ≤ θ t - t := by
      filter_upwards [Ioo_mem_nhdsLT hπ] with t ht using (sub_pos.2 (ahead t ht)).le
    linarith [ge_of_tendsto h1 h2]
  have h1 := key π ⟨hπ, le_rfl⟩ ahead
  rw [le_antisymm (θI π mπ).1.2 hend, h1π, h2π] at h1
  simp at h1

end Gasull
