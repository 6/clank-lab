import CriticalAngle.Mach
import CriticalAngle.Units
import CriticalAngle.Example

/-! # `θ_c = max(θ_d, θ_s)`, from the cited theorems, which are hypotheses -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

/-- **The critical angle.** In units with `ρ₁ = c₁ = 1` and for `u₁ > c₁`, the critical angle of [B] Definition
15.7.3 is the larger of the detachment angle of [B] Theorem 7.1.1 and the steady detachment angle of the
stream `(u₁, 0)`. The hypotheses are eleven of the cited theorems of `Cited.lean`. -/
theorem corollary5
    (cited : Cited.Near) (critical_lt : Cited.CriticalLt) (existence : Cited.Existence)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) : θc D = max D.θd D.θs :=
  corollary5_of_inputs D h1 hu (Adm D) (fun _ hF _ => hF.unpack) D.θd_nonneg
    (θd_le_θc D (θd_mem cited.localTheory D).2) (critical_lt D)
    (attachment_input cited critical_lt shock_off_wedge D) (foot_input cited shock_above_axis D)
    (existence_input cited existence D) (graph_input cited D) (lipschitz_input cited D)
    (ellipticity_input cited D h1 hu) (regularity_input cited D) (vertex_input cited D) (normal_input cited D h1)
    (weak_input cited D h1) (trace_input cited D) (interiorEstimate_of_one interiorEstimate_one)
    (quasiregular_of_reshetnyak reshetnyak)

/-- **The critical angle in any units**: `u₁ > c₁`, with `c₁² = ρ₁^(γ-1)`. -/
theorem critical_eq
    (cited : Cited.Near) (critical_lt : Cited.CriticalLt) (existence : Cited.Existence)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) : θc D = max D.θd D.θs := by
  have S := scaled_unit D
  rw [← S.θc, ← S.θd, ← S.θs]
  exact corollary5 cited critical_lt existence shock_above_axis shock_off_wedge interiorEstimate_one reshetnyak _ rfl
    (unit_u₁ D hu)

/-- `θ_s` is one number, in any units. -/
theorem steady_eq (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) :
    D.θs = WedgeShock.thetaS D.γ (D.u₁ / Real.sqrt D.c₁sq) := by
  rw [← (scaled_unit D).θs, (unitData D).θs_eq_thetaS rfl (unit_u₁ D hu), div_eq_inv_mul]; rfl

/-- `θ_s < π/2`: behind a steady shock the velocity along the stream is positive. -/
theorem θs_lt_pi_div_two (D : Data) : D.θs < Real.pi / 2 := by
  have hpi := Real.pi_pos
  rcases le_or_gt D.θs 0 with h | h
  · linarith
  obtain ⟨s, hs, hq⟩ := D.exists_shockState h le_rfl
  have hlt := D.polar_lt hq
  have hc : 0 < s * Real.cos D.θs := by
    rw [(D.shock_polar_iff hs.le hlt).1 hq]; exact D.polarX_pos ⟨hs.le, hlt.le⟩
  have hle : D.θs ≤ Real.pi / 2 := Real.sSup_le (fun _ h => h.1.2) (by positivity)
  by_contra hge
  have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hge) (by linarith)
  linarith [mul_nonpos_of_nonneg_of_nonpos hs.le this]

/-- **The angles of Corollary 3, in any units**: `γ = 5/4` and `ρ₀/ρ₁ ≤ 2⁻⁴⁰`. -/
theorem strong_shock (D : Data) (hγ : D.γ = 5 / 4) (hρ : D.ρ₀ / D.ρ₁ ≤ (1 / 2) ^ 40) :
    D.c₁sq < D.u₁ ^ 2 ∧ D.θd < Real.pi / 4 ∧ Real.pi / 4 < D.θs := by
  have h : Example.IsStrong (unitData D) := ⟨hγ, rfl, by rw [div_eq_inv_mul] at hρ; exact hρ⟩
  have S := scaled_unit D
  refine ⟨?_, by rw [← S.θd]; exact h.θd_lt, by rw [← S.θs]; exact h.lt_θs⟩
  have h7 := h.u₁_sq_gt
  have hc := D.c₁sq_pos
  rw [S.u₁, mul_pow, inv_pow, Real.sq_sqrt hc.le, lt_inv_mul_iff₀ hc] at h7
  linarith

end CriticalAngle
