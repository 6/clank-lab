import Flight.Departure
import Flight.ShearPowers
import Common.Ending

/-! # Interface from the spatial flight estimate to compact regular prefixes -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped Topology ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (M T c C : ℝ)

/-- One exceptional set and one threshold for *all* speeds in the dyadic tail. -/
def DepartureEstimate : Prop :=
  ∃ (η : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
    Tendsto η atTop (𝓝 0) ∧ Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T → (q 0,u 0) = z →
        Regular m q u (Icc 0 τ) → ∀ j : ℕ,
        (∫⁻ t in Icc 0 τ, rate hm c C (scale v j) (q t,u t)) ≤ ENNReal.ofReal (η v)

/-- The bounded-ending exception may be a fixed null set. Spatial volume
and domination on ending orbits are independent obligations. -/
theorem departure_of_majorant (hT : 0 ≤ T) {K r p : ℝ} (hk : 0 ≤ K) (hr : r < 0)
    {G : ℝ → FullPhase (Fin n) → ℝ≥0∞} (hg : ∀ᶠ v in atTop, Measurable (G v))
    (hc : ∀ᶠ v in atTop, (∫⁻ z, G v z) ≤ ENNReal.ofReal (K * (Real.log v ^ p * v ^ r)))
    {N : Set (FullPhase (Fin n))} (hn : volume N = 0)
    (hd : ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ N →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T → (q 0,u 0) = z →
        Regular m q u (Icc 0 τ) → ∀ t ∈ Icc 0 τ, ∀ d : Triple n,
        outgoing hm c C v d (q t,u t) →
          ENNReal.ofReal (weight (s n v) v ‖d.p hm (u t)‖) ≤ G v (q t,u t)) :
    DepartureEstimate hm M T c C := by
  refine ⟨fun v => v ^ (r/3),fun v => N ∪ tailBad m T G r v,?_,?_,?_⟩
  · simpa using tendsto_rpow_neg_atTop (by linarith : 0 < -(r/3))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tailBad_limit hm hT hk hr hg hc) (fun _ => bot_le)
    intro v
    simpa [hn] using measure_union_le N (tailBad m T G r v) (μ := volume)
  obtain ⟨a,ha⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop 0] with v hva hv z hz h τ q u hτ h₀ hq j
  subst z
  have hN : (q 0,u 0) ∉ N := fun e => h (Or.inl e)
  have hB : (q 0,u 0) ∉ tailBad m T G r v := fun e => h (Or.inr e)
  refine le_trans ?_ ((prefix_lt hτ hq hB j).le.trans
    (ENNReal.ofReal_le_ofReal (threshold_le hv hr j)))
  exact setLIntegral_mono' measurableSet_Icc fun t ht => rate_le _ _ _ _
    (ha _ (hva.trans (le_scale hv.le j)) _ hz hN τ q u hτ rfl hq t ht)

omit [Setting] in
open NBody.ShearPowers in
lemma flight_margin {z v : ℝ} (hz : 0.40 ≤ z) (hu : z ≤ 1) (hv : 1 ≤ v) (r : Row) :
    v ^ total3 z r ≤ v ^ (-0.034 : ℝ) ∧ v ^ total4 z r ≤ v ^ (-0.034 : ℝ) := by
  obtain ⟨h₃,h₄,-⟩ := margins z (by linarith) hu r
  exact ⟨Real.rpow_le_rpow_of_exponent_le hv (by linarith),
    Real.rpow_le_rpow_of_exponent_le hv (by linarith)⟩

end SixSeven.Flight
