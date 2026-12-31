import ArcBound
import MeasurableObstruction
import Finite.Transfer.RealTransfer

/-!
# Long right triangles in the three-coloured plane

The two fields of the original reduction are proved here over the reals.
The measurable field uses `Pollard.arc_bound`, a proof of the needed compact
group inequality. The signed and distance conclusions apply to arbitrary
colourings. The separate positive-measure assertion uses the completion.
-/
namespace Graham.Full

open Complex

/-- The measurable field without any rearrangement hypothesis. -/
theorem inputs_measurable :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      ∀ b : Colouring ℝ, regular b → ¬Null (mono h b) :=
  MeasurableObstruction.inputs_measurable Pollard.arc_bound

/-- (A) and (B), in the cube-cover and rectangle conventions of Section 3. -/
theorem realInputs : Inputs ℝ :=
  ⟨inputs_measurable, Transfer.RealTransfer.transfer_real⟩

/-- Lemma 6 applied over the reals. -/
theorem realClaim : Claim ℝ :=
  main_of_inputs realInputs

/-- Lemma 7 with its real inputs supplied. -/
theorem euclideanConclusion :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      let d := Real.sqrt (1+h^2)
      0 < h ∧ 0 < d ∧ 1+h > d ∧ 1+d > h ∧ h+d > 1 ∧
      ∀ c : EuclideanSpace ℝ (Fin 2) → Fin 3,
        ∃ x y z : EuclideanSpace ℝ (Fin 2), dist x y = 1 ∧ dist x z = h ∧
          dist y z = d ∧ c x = c y ∧ c x = c z :=
  euclideanSpace realInputs

/-- Theorem 1. The colour labels are the three elements of Fin 3. -/
theorem monochromatic :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ < H → ∀ c : ℂ → Fin 3,
      ∃ (x t : ℂ) (σ : ℝ), ‖t‖ = 1 ∧ (σ = -1 ∨ σ = 1) ∧
        c x = c (x + t) ∧ c x = c (x + σ * I * H * t) := by
  obtain ⟨H₀, lower, hit⟩ := placements realInputs
  refine ⟨H₀, lower, fun H large c => ?_⟩
  obtain ⟨x, t, k, unit, hk, first, second⟩ := hit H large c
  rcases hk with rfl | rfl
  · exact ⟨x, t, 1, unit, Or.inr rfl, first, by simpa using second⟩
  · exact ⟨x, t, -1, unit, Or.inl rfl, first, by simpa using second⟩

open MeasureTheory Filter MeasureBridge

/-- A null change to the colouring misses almost every placement of any one vertex. -/
private theorem translated {c b : Colouring ℝ} (heq : c =ᵐ[MeasureTheory.volume] b)
    (v : ℝ → Plane ℝ) (hv : Measurable v) :
    ∀ᵐ p : Plane ℝ × ℝ ∂MeasureTheory.volume, c (p.1 + v p.2) = b (p.1 + v p.2) := by
  have hm : MeasurePreserving (fun p : Plane ℝ × ℝ => (p.1 + v p.2, p.2))
      MeasureTheory.volume MeasureTheory.volume :=
    TorusSmoothing.measurePreserving_prod_fiber (g := fun θ x => x + v θ)
      (measurable_fst.add (hv.comp measurable_snd))
      (fun θ => measurePreserving_add_right MeasureTheory.volume (v θ))
  exact (Measure.quasiMeasurePreserving_fst.comp hm.quasiMeasurePreserving).ae_eq_comp heq

/-- Lemma 2. Use the Lebesgue completion for the colouring and divide angular
length by 2π for uniform direction probability. -/
theorem measurable :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ < H → ∀ c : Colouring ℝ,
      AEMeasurable c MeasureTheory.volume →
      0 < (ENNReal.ofReal (2 * Real.pi))⁻¹ * MeasureTheory.volume (monoAngle H c) := by
  obtain ⟨H₀, lo, hit⟩ := inputs_measurable
  refine ⟨H₀, lo, fun H large c hc => ?_⟩
  let b := hc.mk c
  have heq : c =ᵐ[MeasureTheory.volume] b := hc.ae_eq_mk
  have sets : monoAngle H c =ᵐ[MeasureTheory.volume] monoAngle H b := by
    have h₀ : ∀ᵐ p : Plane ℝ × ℝ ∂MeasureTheory.volume, c p.1 = b p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp heq
    have h₁ := translated heq (fun θ => (Real.cos θ, Real.sin θ)) (by fun_prop)
    have h₂ := translated heq (fun θ => (-(H * Real.sin θ), H * Real.cos θ)) (by fun_prop)
    filter_upwards [h₀, h₁, h₂] with p hp h1 h2
    change c (p.1.1 + Real.cos p.2, p.1.2 + Real.sin p.2) =
      b (p.1.1 + Real.cos p.2, p.1.2 + Real.sin p.2) at h1
    change c (p.1.1 + -(H * Real.sin p.2), p.1.2 + H * Real.cos p.2) =
      b (p.1.1 + -(H * Real.sin p.2), p.1.2 + H * Real.cos p.2) at h2
    apply propext
    simp only [monoAngle, Set.mem_ofPred_eq, sub_eq_add_neg, hp, h1, h2]
  rw [measure_congr sets]
  apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  exact fun hz =>
    hit H large b ((regular_iff_measurable b).mpr hc.measurable_mk)
      ((mono_null_iff_angle_null H b).mpr hz)

end Graham.Full

/-- info: 'Graham.Pollard.arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Pollard.arc_bound

/-- info: 'Graham.Full.inputs_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.inputs_measurable

/-- info: 'Graham.Transfer.RealTransfer.transfer_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Transfer.RealTransfer.transfer_real

/-- info: 'Graham.Full.realInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.realInputs

/-- info: 'Graham.Full.realClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.realClaim

/-- info: 'Graham.Full.euclideanConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.euclideanConclusion

/-- info: 'Graham.Full.monochromatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.monochromatic

/-- info: 'Graham.Full.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.Full.measurable
