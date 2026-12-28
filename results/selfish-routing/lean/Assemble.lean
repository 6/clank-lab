import Tests
import RoadDual
import Curl

namespace Traffic.V2

theorem Charges.toTests {g : Grid} {P : Profile g.m → Profile g.m}
    (hp : Charges g P) : Tests g ⟨fun _ => 0, P⟩ := by
  refine ⟨g.pos.le, hp.1, hp.2.1, ?_⟩
  intro p q h k d hd hn x hx
  change max 0 (0 - 0 - d) ≤ ∑ a, x a * (P q a - P p a)
  rw [sub_self, max_eq_left (sub_nonpos.mpr hd)]
  exact hp.2.2 p q h k d hd hn x hx

-- Here and below the quantifier over the list is outside the tests.
theorem finish {A : ℝ → Sample}
    (valid : ∀ ε, 0 < ε → ∀ e ∈ (A ε).W, Event.Valid (A ε).g e)
    (covers : ∀ ε, 0 < ε → (A ε).Covers ε)
    (own : ∀ ε, 0 < ε → (A ε).Own ε)
    (later : ∀ ε, 0 < ε → (A ε).Later ε)
    (realization : ∀ (G : Network) (m : ℕ), Phases G m → G.Equilibrium) :
    Claim :=
  main_of_inputs ⟨valid, covers, own, later, roadDual, realization⟩

end Traffic.V2

#print axioms Traffic.V2.Charges.toTests
#print axioms Traffic.V2.finish
