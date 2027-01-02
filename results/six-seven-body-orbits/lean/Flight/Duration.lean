import Flight.Ejection
import Common.Geometry
import Common.Relabel

/-! # Time required for a full outgoing traversal -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T c C : ℝ}

/-- Choose one radial speed bound for all labels. The hard pair may be
arbitrarily close to collision. Its contribution is bounded using x·px. -/
theorem radial_cap (hα : α = 1) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ V in atTop, ∀ d : Triple n, ∀ z : FullPhase (Fin n),
      Function.Injective z.1 → outgoing hm c C V d z →
      radial d hm z.1 z.2 / d.S hm z.1 ≤ K * V := by
  let B (d : Triple n) := Real.sqrt (2 * (d.mx hm).μ * (m d.i * m d.j)^2 / c)
  obtain ⟨b,hb⟩ := Finite.bddAbove_range B
  obtain ⟨k,hk⟩ := Finite.bddAbove_range (fun d : Triple n => d.upper hm)
  refine ⟨1 + |k| * C, by positivity, ?_⟩
  filter_upwards [binary_small n b, eventually_gt_atTop 0] with V hV hv d z hf ho
  obtain ⟨-, -, hs, -, -, -, -, he, -, hp⟩ := ho
  have hS : 0 < d.S hm z.1 := (Real.rpow_pos_of_pos hv _).trans_le hs
  have hx : ‖d.x z.1‖ * ‖d.px hm z.2‖ ≤ d.S hm z.1 * V := by
    refine (hard_pair d hm hα hf hv hc he).2.trans ?_
    rw [div_le_iff₀ hv, mul_assoc _ V V, ← sq]
    exact (hb (mem_range_self d)).trans ((div_le_iff₀ (by positivity)).mp (hV.trans hs))
  have hy : ‖d.y hm z.1‖ ≤ |k| * d.S hm z.1 := by
    refine le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((d.xy_le hm z.1).trans ?_)
    exact mul_le_mul_of_nonneg_right ((hk (mem_range_self d)).trans (le_abs_self k)) hS.le
  rw [div_le_iff₀ hS, radial]
  refine (add_le_add ((real_inner_le_norm _ _).trans hx)
    ((real_inner_le_norm _ _).trans (mul_le_mul hy hp (norm_nonneg _) (by positivity)))).trans ?_
  exact le_of_eq (by ring)

lemma crossing_duration {V K τ l r : ℝ} {q u : ℝ → Config (Fin n)} {d : Triple n}
    (hr : Regular m q u (Icc 0 τ)) (hl : 0 ≤ l) (hu : r ≤ τ) (hlt : l < r)
    (ha : d.S hm (q l) = s n V) (hb : d.S hm (q r) = 2 * s n V)
    (hf : ∀ t ∈ Ioo l r, radial d hm (q t) (u t) / d.S hm (q t) ≤ K * V) :
    s n V ≤ K * V * (r-l) := by
  have hd (t) (ht : t ∈ Icc l r) := S_deriv d hm hr (Icc_subset_Icc hl hu ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ (fun t => radial d hm (q t) (u t) /
    d.S hm (q t)) hlt (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h := hf t ht
  rw [he, ha, hb, div_le_iff₀ (sub_pos.mpr hlt)] at h
  linarith

/-- Conditional only on the departure estimate for the chosen constants.
On regular compact prefixes we can discard all completed high-speed slabs
at once. Reaching such a slab is a separate dynamical assertion. -/
theorem no_full_crossing (hα : α = 1) (hc : 0 < c) (hC : 0 < C)
    (hd : DepartureEstimate hm M T c C) :
    ∃ bad : ℝ → Set (FullPhase (Fin n)), Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T → (q 0,u 0) = z →
      Regular m q u (Icc 0 τ) → ∀ j : ℕ, let V := scale v j
        ∀ (l r : ℝ) (d : Triple n), 0 ≤ l → r ≤ τ → l < r →
        d.S hm (q l) = s n V → d.S hm (q r) = 2 * s n V →
        ¬ (∀ t ∈ Ioc l r, outgoing hm c C V d (q t,u t) ∧ V / 2 ≤ ‖d.p hm (u t)‖) := by
  obtain ⟨K,hK,he⟩ := radial_cap hm hα hc hC
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  obtain ⟨bad,hbad,h⟩ := no_ejection_slab hd hK
  refine ⟨bad,hbad,?_⟩
  filter_upwards [h, eventually_ge_atTop b, eventually_ge_atTop 0] with
    v hv hv' hv₀ z hz hg τ q u hτ h₀ hr j
  dsimp only
  intro l r d hl hu hlt ha hc' ho
  apply hv z hz hg τ q u hτ h₀ hr j l r hl hu
  · exact crossing_duration hm hr hl hu hlt ha hc' fun t ht =>
      hb _ (hv'.trans (le_scale hv₀ j)) d (q t,u t)
        (hr.free t (Icc_subset_Icc hl hu (Ioo_subset_Icc_self ht))) (ho t (Ioo_subset_Ioc_self ht)).1
  exact fun t ht => ⟨d,ho t ht⟩

end SixSeven.Flight
