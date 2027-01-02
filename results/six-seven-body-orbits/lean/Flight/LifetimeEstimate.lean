import Flight.Estimate

/-! # Departures up to the open endpoint, with a sum of exceptional volumes -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {bad : ℝ → Set X}

theorem sum_bad_le {v r C : ℝ} (hv : 0 < v) (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ w ≥ v, μ (bad w) ≤ ENNReal.ofReal (C * w ^ r)) :
    (∑' j : ℕ, μ (bad (scale v j))) ≤ ENNReal.ofReal ((1 - (2:ℝ) ^ r)⁻¹ * (C * v ^ r)) := by
  have H := hasSum_scale hv hr C
  rw [← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg hC (Real.rpow_nonneg (scale_pos hv j).le r)) H.summable]
  exact ENNReal.tsum_le_tsum fun j => h _ (le_scale hv.le j)

theorem tendsto_sum_bad {r C : ℝ} (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ᶠ w in atTop, μ (bad w) ≤ ENNReal.ofReal (C * w ^ r)) :
    Tendsto (fun v => (∑' j : ℕ, μ (bad (scale v j)))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun v : ℝ => v ^ r) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  have hlim := ENNReal.tendsto_ofReal ((hpow.const_mul C).const_mul (1 - (2:ℝ) ^ r)⁻¹)
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop a] with v hv hva
  exact sum_bad_le hv hr hC fun w hw => ha w (hva.trans hw)

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (M T c C : ℝ)

/-- A separate exceptional set at each speed. Even the sum of their
outer volumes over the full dyadic tail tends to zero. -/
def LifetimeEstimate : Prop :=
  ∃ (η : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
    Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun v => ∑' j : ℕ, volume (bad (scale v j))) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Ioc 0 T → (q 0,u 0) = z →
        Regular m q u (Ico 0 τ) →
        (∫⁻ t in Ico 0 τ, rate hm c C v (q t,u t)) ≤ ENNReal.ofReal (η v)

theorem both_of_majorant (hT : 0 ≤ T) {K r p : ℝ} (hk : 0 ≤ K) (hr : r < 0)
    {G : ℝ → FullPhase (Fin n) → ℝ≥0∞} (hg : ∀ᶠ v in atTop, Measurable (G v))
    (hc : ∀ᶠ v in atTop, (∫⁻ z, G v z) ≤ ENNReal.ofReal (K * (Real.log v ^ p * v ^ r)))
    {N : Set (FullPhase (Fin n))} (hn : volume N = 0)
    (hd : ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ N →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T → (q 0,u 0) = z →
        Regular m q u (Icc 0 τ) → ∀ t ∈ Icc 0 τ, ∀ d : Triple n,
        outgoing hm c C v d (q t,u t) →
          ENNReal.ofReal (weight (s n v) v ‖d.p hm (u t)‖) ≤ G v (q t,u t)) :
    DepartureEstimate hm M T c C ∧ LifetimeEstimate hm M T c C := by
  refine ⟨departure_of_majorant hm M T c C hT hk hr hg hc hn hd, ?_⟩
  let D := fun v => paid m T (G v) (ENNReal.ofReal (v ^ (r/3)))
  have hD : ∀ᶠ v in atTop, volume (D v) ≤ ENNReal.ofReal (T * K * v ^ (r/3)) := by
    apply measure_bad_le (p := p) hr (mul_nonneg hT hk)
    filter_upwards [hg, hc] with v hv h
    have ho := newton_occupation (T := T) hm hv (s := D v)
      (c := ENNReal.ofReal (v ^ (r/3))) (fun _ hz => hz)
    refine ho.trans ?_
    rw [mul_comm _ (ENNReal.ofReal T), mul_assoc T K, ENNReal.ofReal_mul hT]
    exact mul_le_mul_right h _
  refine ⟨fun v => v ^ (r/3),fun v => N ∪ D v,?_,?_,?_⟩
  · simpa using tendsto_rpow_neg_atTop (by linarith : 0 < -(r/3))
  · apply tendsto_sum_bad (μ := volume) (bad := fun v => N ∪ D v) (by linarith : r/3 < 0) (mul_nonneg hT hk)
    filter_upwards [hD] with v hv
    exact (measure_union_le _ _).trans (by simpa [hn] using hv)
  filter_upwards [hd] with v hv z hz h τ q u hτ h₀ hq
  have hN : z ∉ N := fun e => h (Or.inl e)
  have hB : z ∉ D v := fun e => h (Or.inr e)
  obtain ⟨b, hb, hb', hlim⟩ := exists_seq_strictMono_tendsto' hτ.1
  have he : Ico 0 τ = ⋃ i, Icc 0 (b i) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := (hlim.eventually_const_lt hx.2).exists
      exact mem_iUnion.mpr ⟨i, hx.1, hi.le⟩
    · exact iUnion_subset fun i => Icc_subset_Ico_right (hb' i).2
  have hd : Monotone fun i => Icc 0 (b i) :=
    fun _ _ h => Icc_subset_Icc_right (hb.monotone h)
  rw [he, setLIntegral_iUnion_of_directed _ hd.directed_le]
  refine iSup_le fun i => ?_
  have ht : b i ∈ Icc 0 T := ⟨(hb' i).1.le, (hb' i).2.le.trans hτ.2⟩
  have hp := hq.mono (Icc_subset_Ico_right (hb' i).2)
  have hl : (∫⁻ t in Icc 0 (b i), G v (q t,u t)) < ENNReal.ofReal (v ^ (r/3)) :=
    lt_of_not_ge fun e => hB ⟨b i,q,u,ht,h₀,hp,e⟩
  exact le_trans (setLIntegral_mono' measurableSet_Icc fun t he => rate_le _ _ _ _
    (hv z hz hN (b i) q u ht h₀ hp t he)) hl.le

end SixSeven.Flight
