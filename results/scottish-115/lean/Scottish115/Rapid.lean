import Scottish115.Phase

/-! On any open time window where a continuous function varies, a large
multiple assumes any prescribed value modulo one. Make the lower bound
on the multiplier uniform over a neighbourhood of the parameter. -/

open Set Filter Topology
noncomputable section
namespace Scottish115.Hopf

private theorem covers {a b : ℝ} (h : 1 ≤ |a-b|) (c : ℝ) :
    ∃ s ∈ uIcc a b, Modulo 1 s c := by
  obtain ⟨s, hs, hm⟩ := modulo_rep zero_lt_one c (min a b)
  have hd : min a b + 1 ≤ max a b := by
    rcases le_total a b with h₁ | h₁
    · rw [min_eq_left h₁, max_eq_right h₁]
      rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at h
      linarith
    · rw [min_eq_right h₁, max_eq_left h₁]
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h
      linarith
  exact ⟨s, ⟨hs.1, hs.2.trans hd⟩, hm.symm⟩

theorem rapid {X : Type*} [MetricSpace X] {x : X}
    {f : ℝ → X → ℝ} (hf : Continuous (fun v : ℝ × X => f v.1 v.2))
    {t : ℝ} (hv : ∃ᶠ u in 𝓝 t, f u x ≠ f t x)
    {g : ℝ → X → Prop} (hg : ∀ᶠ v : ℝ × X in 𝓝 (t, x), g v.1 v.2) (a : ℝ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ L > B, ∃ u, g u y ∧ Modulo 1 (L * f u y) a := by
  obtain ⟨d, hd, hg'⟩ := Metric.eventually_nhds_iff.mp hg
  obtain ⟨v, hne, hvt⟩ := (hv.and_eventually (Metric.eventually_nhds_iff.mpr
    ⟨d, hd, fun _ h => h⟩ : ∀ᶠ v in 𝓝 t, dist v t < d)).exists
  let D := |f v x - f t x| / 2
  have hp : 0 < |f v x - f t x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hD : 0 < D := half_pos hp
  have hc (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᶠ y in 𝓝 x, D < |f v y - f t y| :=
    ((hc v).sub (hc t)).abs.continuousAt.eventually
      (lt_mem_nhds (show D < |f v x - f t x| from half_lt_self hp))
  refine ⟨1/D, ?_⟩
  filter_upwards [hb, Metric.ball_mem_nhds x hd] with y hy hy' L hL
  have hpos : 0 < L := lt_trans (by positivity) hL
  have hdif : 1 ≤ |L*f v y - L*f t y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos]
    exact ((div_lt_iff₀ hD).mp hL).le.trans (mul_le_mul_of_nonneg_left hy.le hpos.le)
  obtain ⟨s, hs, he⟩ := covers hdif a
  have hcon : Continuous (fun u => L * f u y) :=
    continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc hcon.continuousOn hs
  have hh : dist u t < d := by
    rw [Real.dist_eq, abs_lt] at hvt ⊢
    rcases mem_uIcc.mp hu with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
  exact ⟨u, hg' (y := (u, y)) (by rw [Prod.dist_eq]; exact max_lt hh hy'), by rw [← hu'] at he; exact he⟩

theorem common_scale {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P : ℝ → X → Prop} (h : ∀ x, ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ L > B, P L y) :
    ∃ L, ∀ x, P L x := by
  have h' : ∀ᶠ v : ℝ × X in atTop ×ˢ 𝓝ˢ (univ : Set X), P v.1 v.2 := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro x _
    obtain ⟨B, hb⟩ := h x
    exact ((eventually_gt_atTop B).prod_mk hb).mono fun v hv => hv.2 _ hv.1
  exact (h'.curry.mono fun _ hv y => hv.self_of_nhdsSet y (mem_univ _)).exists

end Scottish115.Hopf
