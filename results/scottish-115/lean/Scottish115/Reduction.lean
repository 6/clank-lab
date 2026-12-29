import Scottish115.Setup
import Scottish115.Restriction

/-! The initial reduction. Each input is a separate obligation. -/

namespace Scottish115

structure Inputs : Prop where
  initial : Initial
  geometry : Prepare
  stability : Stable
  iteration : Initial → Step → SphereClaim

theorem step_of_prepare (prepare : Prepare) (stable : Stable) : Step := by
  intro p q f r hr hr' hgood K hK hfar ε hε
  obtain ⟨G, S, N, hS, ha, hits, narrow⟩ :=
    prepare p q f r hr hr' hgood K hK hfar ε hε
  obtain ⟨ρ, hρ, robust⟩ := stable G S K N ε hK hS hε ha hits
  refine ⟨N, ρ, hρ, fun t ht => ?_⟩
  obtain ⟨h, ht', hd, agree⟩ := narrow t ht
  exact ⟨h, ht', hd, robust h agree⟩

theorem main_of_inputs (h : Inputs) : Claim :=
  claim_of_sphere (h.iteration h.initial (step_of_prepare h.geometry h.stability))

end Scottish115
