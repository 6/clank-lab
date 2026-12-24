import CriticalAngle.ThetaS
import WedgeShock.BlowUp
import DetachedShock.Main

/-! # `θ_c = max(θ_d, θ_s)` for an abstract class of flows -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock DetachedShock

/-- The lower bound: detached reflections above `θ_c` and none up to `θ_s` give `θ_s ≤ θ_c`. -/
theorem θs_le_of_existence (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θc : ℝ} (h0 : 0 ≤ θc)
    (h : ∀ θ, θc < θ → θ < Real.pi / 2 → Nonempty (DetachedReflection D θ)) : D.θs ≤ θc := by
  by_contra hlt
  push Not at hlt
  have hs : D.θs ≤ Real.pi / 2 :=
    Real.sSup_le (fun _ h => h.1.2) (by positivity)
  obtain ⟨θ, h1, h2⟩ := exists_between hlt
  obtain ⟨R⟩ := h θ h1 (h2.trans_le hs)
  exact (theorem4 D hu (h0.trans_lt h1) (h2.trans_le hs) h2.le).false R

/-- **The critical angle for an abstract class `Adm`.** The hypotheses are those of `main_of_cited`, and
* `unpack`: the *definition* of an admissible flow contains the fields of `DetachedReflection`;
* `hθd`, `hθdc`: `0 ≤ θ_d ≤ θ_c`, by the definitions of the two angles. -/
theorem corollary5_of_inputs (D : Data) (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) {θd θc : ℝ}
    (Adm : Flow → Prop)
    (unpack : ∀ F, Adm F → 0 < F.foot → Nonempty (DetachedReflection D F.θ))
    (hθd : 0 ≤ θd) (hθdc : θd ≤ θc)
    (hθc : θc < Real.pi / 2)
    (attachment : AttachmentAtCriticalAngle Adm θd θc)
    (foot : FootTendsToVertex Adm θd)
    (existence : ExistenceAboveCriticalAngle Adm θc)
    (graph : GraphStructure Adm θd)
    (lipschitz : LipschitzBound Adm θd)
    (ellipticity : UniformEllipticity D.γ D.u₁ Adm θd)
    (regularity : InteriorRegularity Adm θd)
    (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot D.γ D.u₁ Adm)
    (weak : WeakEquation D.γ D.u₁ Adm θd)
    (trace : ShockTrace D.u₁ Adm θd)
    (estimate : InteriorEstimate)
    (quasiregular : QuasiregularConstOrOpen) :
    θc = max θd D.θs := by
  refine le_antisymm ?_ (max_le hθdc ?_)
  · rw [D.θs_eq_thetaS h1 hu]
    exact (main_of_cited D.one_lt_γ hu Adm hθc attachment foot existence graph lipschitz ellipticity
      regularity vertex normal weak trace estimate quasiregular).1
  · refine θs_le_of_existence D (by rw [D.c₁sq_eq_one h1]; nlinarith) (hθd.trans hθdc)
      fun θ h2 h3 => ?_
    obtain ⟨F, hF, rfl, hf⟩ := existence θ h2 h3
    exact unpack F hF hf

end CriticalAngle
