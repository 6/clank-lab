import Assemble
import EqClocks
import JoinArc
import RepairArc

/-! The phase-to-queue implication has no hypothesis about the sample. -/
namespace Traffic.V2

theorem realization (G : Network) (m : ℕ) (ph : Phases G m) : G.Equilibrium := by
  obtain ⟨U, X, hu, h₀, he, hx, hd, hi, hl⟩ := RepairArc.repair G m ph
  refine EqClocks.equilibrium (U := U) (X := X) (fun v => (hu v).1) (fun v => (hu v).2)
    h₀ (fun z hz => (he z hz).1) (fun z hz => (he z hz).2.1) hx ?_ ?_ hd hi ?_
    (fun z hz => (he z hz).2.2)
  · exact fun e => LocalArc.boundU ph.1 (hu _).2.monotoneOn (hl e)
  · exact fun e => LocalArc.boundV ph.1 (G.capPos e).le (hu _).2.monotoneOn (hl e)
  · exact fun e => LocalArc.pieces ph.1 (hl e)

theorem finish4 {A : ℝ → Sample}
    (valid : ∀ ε, 0 < ε → ∀ e ∈ (A ε).W, Event.Valid (A ε).g e)
    (covers : ∀ ε, 0 < ε → (A ε).Covers ε)
    (own : ∀ ε, 0 < ε → (A ε).Own ε)
    (later : ∀ ε, 0 < ε → (A ε).Later ε) :
    Claim :=
  finish valid covers own later realization

end Traffic.V2

#print axioms Traffic.V2.realization
#print axioms Traffic.V2.finish4
