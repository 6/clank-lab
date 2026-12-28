import RefineMargins

/-! Bound the three price payments by expressions fixed before
refining either mesh. Keep the final clock error explicit. -/
namespace Traffic.V2.Dyadic.Plan.Slope.Mesh
noncomputable section
open DyadLaw Real Finset
variable {p : Plan} {ε : ℝ} {s : p.Slope ε} (z : s.Mesh)

theorem pair_fee :
    z.d.allPairs.card * (z.d.penalty p.K p.L p.t * z.d.errorRate) =
      s.pairs*z.d.C.ν := by
  change ((s.labels ×ˢ s.labels).card:ℝ) * (s.penalty *
    ((p.m:ℝ)*s.T.L*((2*((3*p.m:ℕ):ℝ)+1)*p.γ*z.d.C.ν))) = _
  unfold pairs
  ring

theorem coverage : z.d.error p.ρ p.u p.pay ≤ ε := by
  have hi : 0 < z.clip := by
    by_contra! h
    have h' := z.large
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at h'
    norm_num at h'
  have hb := z.d.screen_bound s.good.hU z.screen s.good.tilt s.good.hκ hi
  unfold Data.error
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl hb)) ?_
  change p.ρ + p.u + p.η + (6*p.δ + s.T.τ) +
    (p.U*(p.leak+p.γ*z.d.C.ν) +
     (p.leak+p.γ*z.d.C.ν+2*p.δ+exp (-3/(8*p.δ))) +
     (p.leak+p.γ*z.d.C.ν+2*p.δ+exp (-3/(8*p.δ))) + p.screen) ≤ ε
  refine le_trans (b := p.coverage+s.T.τ+((p.U:ℝ)+2)*p.γ*z.d.C.ν) ?_ z.fine.coverage.le
  exact le_of_eq (by unfold Plan.coverage outside; ring)

theorem near_direct :
    z.a.nearBudget p.K p.L p.W p.t p.v p.r z.a.params.edgeFee ≤
      p.rate (4*exp 2) (duration p.δ p.r) := by
  rw [z.a.edge_eq]
  exact z.bill.near p.r (cap s) z.fine.unit (by positivity)

theorem near_pin :
    z.a.nearBudget p.K p.L p.W p.t p.v p.r (z.a.params.edgeFee*z.d.pinFactor p.r) ≤
      p.rate (4*exp 2*pinRate p.δ p.r) (duration p.δ p.r) := by
  rw [z.a.edge_eq,z.d.pinRate_eq,mul_assoc]
  have hp : 0 ≤ pinRate p.δ p.r := by
    have := PinMass.c_pos s.good.hd p.r
    have := s.good.hr
    unfold pinRate
    positivity
  exact z.bill.near p.r (cap s) z.fine.unit (mul_nonneg (by positivity) hp)

theorem mixed :
    z.a.mixedBudget p.K p.L p.W p.t p.v p.r ≤ p.rate (mixRate p.δ p.r) (duration p.δ p.δ) :=
  z.bill.mixed p.r (cap s) z.fine.unit s.good.mix_nn

theorem direct :
    z.d.laterFee p.K p.L p.t + z.a.nearBudget p.K p.L p.W p.t p.v p.r z.a.params.edgeFee ≤ ε := by
  refine (add_le_add le_rfl z.near_direct).trans ?_
  rw [Data.laterFee,z.pair_fee]
  change s.T.τ*p.buffer + (p.factor (2*exp 4)*p.sort + s.pairs*z.d.C.ν) +
    p.rate (4*exp 2) (duration p.δ p.r) ≤ ε
  refine le_trans (b := p.direct+s.T.τ*p.buffer+s.pairs*z.d.C.ν) ?_ z.fine.direct.le
  exact le_of_eq (by unfold Plan.direct; ring)

theorem own :
    2*(z.d.upperBudget p.K p.L p.t + (z.d.pinBudget p.K p.L p.t p.r +
      z.a.nearBudget p.K p.L p.W p.t p.v p.r (z.a.params.edgeFee*z.d.pinFactor p.r))) +
      z.a.mixedBudget p.K p.L p.W p.t p.v p.r ≤ log (p.δ/(8*p.r))*ε := by
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add le_rfl z.near_pin)) zero_le_two) z.mixed).trans ?_
  rw [Data.pinBudget,z.pair_fee]
  change 2*(Data.base p.t + p.risk*p.buffer +
    (p.start + (p.factor (3 / (PinMass.c p.δ p.r * p.r)) * p.sort + s.pairs*z.d.C.ν) +
      p.rate (4*exp 2 * pinRate p.δ p.r) (duration p.δ p.r))) +
    p.rate (mixRate p.δ p.r) (duration p.δ p.δ) ≤ _
  refine le_trans (b := p.own+2*s.pairs*z.d.C.ν) ?_ z.fine.own.le
  exact le_of_eq (by unfold Plan.own; ring)

end
end Traffic.V2.Dyadic.Plan.Slope.Mesh

#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.coverage
#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.direct
#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.own
