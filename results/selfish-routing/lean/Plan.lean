import RateStage

/-! Parameters fixed before either mesh is chosen. The guard band and
the two intermediate margins use quarters of δ. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Real DyadLaw LevelWeights

structure Plan where
  δ : ℝ
  r : ℝ
  η : ℝ
  κ : ℝ
  v : ℝ
  ρ : ℝ
  u : ℝ
  pay : ℝ
  N : ℕ
  D : ℕ
  U : ℕ
  M : ℕ
  K : ℕ
  J : ℕ
  L : ℕ
  W : ℕ

namespace Plan
variable (p : Plan)
def m := p.D + n p.N
def b := 1-p.δ
def lo := 1-3*p.δ/4
def mid := 1-p.δ/2
def t := 1-p.δ/4
def γ := 1/p.δ^2
def c := p.r/8
def A := 1 + log p.U + 20 * log (n p.N)
def floor := p.c * exp (-p.δ/4-p.v)
def buffer := ExRoads.bufferBound p.K p.L (Data.base p.t) p.t
def funds (q : ℝ) := 2 * (p.b * Data.base p.t + p.U * q * p.buffer)
def risk := ((p.K:ℝ)+1) * exp (-p.κ * p.δ * 3 / 4)
def mark := ((p.K:ℝ)+1) * exp (-p.κ * p.δ / 2)
def tall := exp (-p.κ * log p.U * 3 / 4)
def main := 2*(4*p.κ+4) + 4*(10*(p.U:ℝ)*((8*p.γ+1)/p.c))*p.W
def rare := (AbsResponse.M p.γ p.κ + 10*(p.U:ℝ)*AbsResponse.A p.γ p.κ p.c) *
  (2*(n p.N:ℝ)^3)
def fail := Params.exceptional (n p.N) p.W p.tall (exp (-p.v))
def coeff := 12 * p.main * p.funds p.mark + 2
def rate (F time : ℝ) :=
  payment F time ((n p.N:ℝ)/p.D) (stripRate p.N p.K p.η) p.coeff
def sort := Data.allowance p.D p.m p.b p.U (p.b * Data.base p.t)
  (p.risk * p.m) (p.risk * (p.U * p.buffer))
def factor (a : ℝ) := 2*a / (p.η*p.δ^2) / ((p.N:ℝ)+1)
def screen :=
  p.m * (p.tall + exp (-20 * log (n p.N))) +
    ((p.m : ℝ) + 1) *
      ((1 + (p.pay - 1) * exp (-p.κ * p.δ * 3 / 4)) ^ p.K / p.pay ^ (p.J + 1) +
        (1 - Offsets.anchorBound p.δ / 2) ^ p.M / (1/2) ^ 5)
def leak := p.γ / (p.γ+p.κ)
def outside := p.leak + 2*p.δ + exp (-3/(8*p.δ))
def coverage := p.ρ + p.u + p.η + 6*p.δ +
  (p.U*p.leak + p.outside + p.outside + p.screen)
def direct := p.factor (2*exp 4) * p.sort + p.rate (4*exp 2) (duration p.δ p.r)
def start := 24 / PinMass.c p.δ 1 *
  (3 * Data.base p.t + (p.U/p.r) * (p.risk*p.buffer))
def own := 2*(Data.base p.t + p.risk*p.buffer +
    (p.start + p.factor (3 / (PinMass.c p.δ p.r * p.r)) * p.sort +
      p.rate (4*exp 2 * pinRate p.δ p.r) (duration p.δ p.r))) +
    p.rate (mixRate p.δ p.r) (duration p.δ p.δ)

structure Good (ε : ℝ) : Prop where
  hd : 0 < p.δ
  small : p.δ ≤ 1/100
  denom : ∃ a : ℕ, 0 < a ∧ p.δ*(a:ℝ) = 1
  hr : 0 < p.r
  start : 8*p.r < p.δ
  hη : 0 < p.η
  hκ : p.γ ≤ p.κ
  hU : 16 ≤ p.U
  hD : 0 < p.D
  hN : 1 ≤ p.N
  room : 2*(p.U:ℝ) ≤ p.D * p.t
  fit : p.L + 2*p.K ≤ p.D
  width : 0 < p.K
  slack : 2*((p.J+5:ℕ):ℝ)*p.U ≤ p.K*(p.lo - p.b)
  pay : (((p.J+5:ℕ):ℝ)+1)*p.U ≤ p.K*(p.mid-p.lo)
  gap : (3*(p.K:ℝ)+1)*p.U ≤ p.L*(p.t-p.mid)
  hW : 0 < p.W
  hv : 0 ≤ p.v
  power : (1-min 1 (p.floor/(2*p.c))) ^ (p.W/2) ≤ 1/2
  rare : 12*p.rare*p.fail*p.funds 1 ≤ 1
  tilt : 1 ≤ p.pay
  hu : 0 ≤ p.u
  prefixSize : (p.D:ℝ) ≤ p.ρ*p.m
  buffer : 2*(p.M:ℝ)+2 ≤ p.u*(2:ℝ)^p.N
  cover : p.coverage < ε
  later : p.direct < ε
  own : p.own < log (p.δ/(8*p.r)) * ε

end Plan
end
end Traffic.V2.Dyadic

namespace Traffic.V2.Dyadic.Plan.Good
open Real
variable {p : Plan} {ε : ℝ} (h : p.Good ε)

include h

theorem gamma : 0 < p.γ := by have := h.hd; unfold γ; positivity
theorem kappa : 0 < p.κ := h.gamma.trans_le h.hκ
theorem cap : (16:ℝ) ≤ p.U := by exact_mod_cast h.hU
theorem floor_pos : 0 < p.floor := by have := h.hr; unfold floor c; positivity
theorem top : p.t < 1 := by unfold t; linarith only [h.hd]
theorem t_pos : 0 < p.t := by unfold t; linarith only [h.small]

theorem funds_nn {q : ℝ} (hq : 0 ≤ q) : 0 ≤ p.funds q := by
  have hb : 0 ≤ p.b := by unfold b; linarith only [h.small]
  have ht := h.t_pos
  have ht' := sub_pos.mpr h.top
  unfold funds Plan.buffer ExRoads.bufferBound Data.base
  positivity

theorem mix_nn : 0 ≤ mixRate p.δ p.r := by
  have := h.hr
  have := h.hd
  have := PinMass.c_pos h.hd p.r
  have hl := Real.log_nonneg ((one_le_div (by positivity : 0 < 8*p.r)).mpr h.start.le)
  unfold mixRate
  positivity

end Traffic.V2.Dyadic.Plan.Good

#print axioms Traffic.V2.Dyadic.Plan.Good.funds_nn
#print axioms Traffic.V2.Dyadic.Plan.Good.mix_nn
