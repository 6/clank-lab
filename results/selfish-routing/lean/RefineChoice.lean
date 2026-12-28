import RefinePay
import Numeric

/-! A strict scalar solution suffices. The grid and every
finite law in the construction are chosen in this proof. -/
namespace Traffic.V2.Dyadic
open Real

theorem Plan.Good.choice {ε : ℝ} {p : Plan} (h : p.Good ε) : Nonempty (Choice ε) := by
  obtain ⟨s⟩ := h.slope
  obtain ⟨z⟩ := s.mesh
  refine ⟨⟨z.d,z.a,p.K,p.J,p.L,p.W,p.lo,p.mid,p.t,p.v,p.r,p.A,p.ρ,p.u,p.pay,
    z.margins,z.window,z.near,h.hη,h.start,z.large,z.fine.cover,z.fine.later,?_,
    h.tilt,h.hu,h.prefixSize,h.buffer,z.coverage,z.direct,z.own⟩⟩
  exact (add_le_add (add_le_add le_rfl z.fine.unit) le_rfl).trans s.onset

theorem of_plans (h : ∀ ε, 0 < ε → ∃ p : Plan, p.Good ε) : Claim := by
  apply of_choices
  intro ε he
  obtain ⟨p,hp⟩ := h ε he
  exact hp.choice

end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Plan.Good.choice
#print axioms Traffic.V2.Dyadic.of_plans
