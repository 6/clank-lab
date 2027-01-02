import Flight.Restart
import Flight.VisitPowers
import Common.Occupation

/-! # From local visit estimates to the common stopping schedule

A state rate G pays only on the small-separation region. A deterministic
per-time allowance B pays on its complement, where a spatial integral
over all states would be inappropriate. Both contributions are counted
once over the full lifetime, regardless of the number of stops. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T C : ℝ}

theorem visits_of_steps (hα : α = 1) (hC : 0 < C) (hT : 0 ≤ T)
    {G : ℝ → FullPhase (Fin n) → ℝ≥0∞} {B D : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝 0))
    (hg : ∀ᶠ v : ℝ in atTop, 0 ≤ B v ∧ Measurable (G v) ∧
      (∫⁻ y, G v y) * ENNReal.ofReal T ≤ ENNReal.ofReal (D v))
    {N : ℝ → Set (FullPhase (Fin n))} (hN : Tendsto (fun v => volume (N v)) atTop (𝓝 0))
    (hs : ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ N v →
      ∃ (L : ℝ) (q u : ℝ → Config (Fin n)), L ∈ Ioc 0 T ∧ (q 0,u 0) = z ∧
        Regular m q u (Ico 0 L) ∧ nextPiece hm v C L q u ∧
        ∀ b, 0 ≤ b.entry → b.exit < L → VisitBounds hm v C q u b → ∀ t ∈ Ioc b.entry b.exit,
          ENNReal.ofReal (variationCost m C v (separation b.triple hm (q t))) ≤
            G v (q t,u t) + ENNReal.ofReal (B v)) :
    VisitsEstimate hm M T := by
  obtain ⟨r,bad,hr,hbad,ho⟩ := occupation_small hm hD (hg.mono fun _ h => h.2)
  refine ⟨C,fun v => r v + B v*T,fun v => N v ∪ bad v,hC,?_,?_,?_⟩
  · simpa using hr.add (hB.mul_const T)
  · have ht := hN.add hbad
    rw [zero_add] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun v => measure_union_le _ _)
  filter_upwards [eventual_separation hm, eventually_ge_atTop 1,hg,hs,ho] with
    v he hv hg' hs' ho' z hz hn
  obtain ⟨L,q,u,hL,h₀,hreg,hstep,hd⟩ := hs' z hz (fun h => hn (Or.inl h))
  have ht (t : ℝ) (ht : t ∈ Ico 0 L) :
      (∫⁻ x in Icc 0 t, G v (q x,u x) + ENNReal.ofReal (B v)) ≤
        ENNReal.ofReal (r v + B v*T) := by
    have hle := ht.2.le.trans hL.2
    have hp := ho'.2 z (fun h => hn (Or.inr h)) t ⟨ht.1,hle⟩ q u h₀
      (hreg.mono fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩)
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Icc,
      sub_zero, ENNReal.ofReal_add ho'.1.le (mul_nonneg hg'.1 hT), ENNReal.ofReal_mul hg'.1]
    exact add_le_add hp (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) bot_le)
  obtain ⟨k,V,t,hsched⟩ := schedule_of_steps hm hα hv hC he hL hreg hstep hd ht
  exact ⟨k,V,t,q,u,h₀,hsched⟩

end SixSeven.Flight
