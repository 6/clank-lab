import Planar.Dyadic
import Planar.Slabs

/-! Apply the slab-to-fiber theorem to the same ODE event as the reduction. -/
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace Planar
noncomputable section
variable {S : System} {K' : Launch S}

def launches (S : System) (U : Set Phase) (W : ℝ) :=
  U ∩ {p | burst S W p}

/-- The enlargement is specified explicitly, as are the coarea inputs on
the open regular loci. No exceptional levels are discarded. -/
theorem Claim.levels (hs : Claim S K') (K : Launch S) {U : Set Phase}
    (hu : K.K ⊆ U) (hk : U ⊆ K'.K) (ho : ∀ W, IsOpen (launches S U W))
    {R : ℝ} (hr : 0 < R)
    (hH : MapsTo (energy S) U (Metric.ball 0 R))
    (hJ : MapsTo (angular S) U (Metric.ball 0 R))
    {RH RJ RHJ : Set Phase} {νH νJ : ℝ → Measure Phase}
    {νHJ : ℝ × ℝ → Measure Phase}
    (oH : IsOpen RH) (oJ : IsOpen RJ) (oHJ : IsOpen RHJ)
    (cH : Slabs.CutoffCoarea volume (energy S) RH νH volume)
    (cJ : Slabs.CutoffCoarea volume (angular S) RJ νJ volume)
    (cHJ : Slabs.CutoffCoarea volume (fun p => (energy S p, angular S p)) RHJ νHJ volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop,
      let c := ENNReal.ofReal (C * W ^ (-(1 - S.α) / 36))
      let E := launches S K.K W
      let b := volume (Metric.ball (0 : ℝ) R)
      volume E ≤ c * b * b ∧
      (∀ h, νH h (E ∩ RH) ≤ c * b) ∧
      (∀ j, νJ j (E ∩ RJ) ≤ c * b) ∧
      ∀ p, νHJ p (E ∩ RHJ) ≤ c := by
  obtain ⟨C,hC,H⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [H, eventually_ge_atTop (1 : ℝ)] with W hw hw1
  have sub : launches S K.K W ⊆ launches S U W := fun _ h => ⟨hu h.1,h.2⟩
  have sb : Slabs.SlabBound volume (launches S U W) (energy S) (angular S)
      (ENNReal.ofReal (C * W ^ (-(1 - S.α) / 36))) := by
    intro a b c d hab hcd
    let B : Box := ⟨a,c,b-a,d-c,sub_pos.mpr hab,sub_pos.mpr hcd⟩
    refine le_trans (measure_mono ?_) ((hw B).trans ?_)
    · rintro p ⟨⟨hp, hb⟩, he, hj⟩
      refine ⟨hk hp, ?_, hb⟩
      simpa [slab,B] using And.intro he hj
    · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [B]; ring))
  have hbH : MapsTo (energy S) (launches S U W) (Metric.ball 0 R) := fun _ hx => hH hx.1
  have hbJ : MapsTo (angular S) (launches S U W) (Metric.ball 0 R) := fun _ hx => hJ hx.1
  exact ⟨sb.full sub hr hr hbH hbJ, sb.energy (ho W) sub hr hbJ oH cH,
    sb.angularMomentum (ho W) sub hr hbH oJ cJ, sb.joint (ho W) sub oHJ cHJ⟩

end
end Planar
