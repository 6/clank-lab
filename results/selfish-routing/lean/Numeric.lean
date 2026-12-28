import NearTests
import Realization

/-! A sufficient joint choice of parameters. No event list, network,
price function or distance is supplied by the caller. In particular,
the prefix, slope steps, offset law and block sizes must serve all
three inequalities. Existence of these choices remains to be proved. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Real

structure Choice (ε : ℝ) where
  d : Data
  a : d.Scale
  K : ℕ
  J : ℕ
  L : ℕ
  W : ℕ
  c : ℝ
  b : ℝ
  t : ℝ
  v : ℝ
  r : ℝ
  A : ℝ
  ρ : ℝ
  u : ℝ
  pay : ℝ
  margins : d.MarginsOK K (J+5) L c b t
  window : a.Window W v
  near : a.Near K J r A
  positive : 0 < d.η
  start : 8*r < d.δ
  clip : 2 < d.clip*d.C.ν
  mesh : d.g.m * d.C.ν ≤ d.δ^2
  fine : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1
  onset : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ log d.δ
  rate : 1 ≤ pay
  room : 0 ≤ u
  prefixSize : (d.T.D : ℝ) ≤ ρ*d.g.m
  buffer : 2*(d.M:ℝ)+2 ≤ u*(2:ℝ)^d.N
  coverage : d.error ρ u pay ≤ ε
  direct : d.laterFee K L t + a.nearBudget K L W t v r a.params.edgeFee ≤ ε
  localCost : 2*(d.upperBudget K L t + (d.pinBudget K L t r +
    a.nearBudget K L W t v r (a.params.edgeFee*d.pinFactor r))) +
    a.mixedBudget K L W t v r ≤ log (d.δ/(8*r)) * ε

variable {ε : ℝ} (p : Choice ε)

theorem Choice.covers : p.d.sample.Covers ε :=
  p.d.covers p.rate p.room p.prefixSize p.buffer p.coverage

theorem Choice.own : p.d.sample.Own ε :=
  p.near.own p.margins p.window p.clip p.positive p.mesh p.start p.localCost

theorem Choice.later : p.d.sample.Later ε :=
  p.near.later p.margins p.window p.positive p.fine p.onset p.direct

theorem of_choices (h : ∀ ε, 0 < ε → Nonempty (Choice ε)) : Claim := by
  let A (ε : ℝ) : Sample := if he : 0 < ε then (Classical.choice (h ε he)).d.sample
    else (Classical.choice (h 1 one_pos)).d.sample
  have ha (ε : ℝ) (he : 0 < ε) : A ε = (Classical.choice (h ε he)).d.sample := dite_eq_left he
  apply finish4 (A := A)
  · intro ε he
    rw [ha ε he]
    exact (Classical.choice (h ε he)).d.valid
  · intro ε he
    rw [ha ε he]
    exact (Classical.choice (h ε he)).covers
  · intro ε he
    rw [ha ε he]
    exact (Classical.choice (h ε he)).own
  · intro ε he
    rw [ha ε he]
    exact (Classical.choice (h ε he)).later

end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.of_choices
