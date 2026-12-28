import Decay

/-! The rare branch pays for three powers of the number
of sites in the row estimate and a fourth in the union bound.
The two underlying probabilities beat all four. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable (f : Family)

def high := exp (-f.B*log f.U*3/4)
def holes := 4*exp (-f.v)

theorem high_eq (i : ℕ) : (f.plan i).tall = f.high^i := by
  rw [high,← exp_nat_mul]
  change exp (-(f.B*i)*log f.U*3/4) = _
  congr 1
  ring

theorem holes_eq (i : ℕ) :
    (2:ℝ)^(2*i) * exp (-f.v)^((2*i+1)/2) = f.holes^i := by
  rw [show (2*i+1)/2 = i by omega,pow_mul,holes,mul_pow]
  norm_num

theorem holes_small : f.E^4 * f.holes < 1 := by
  have he := f.E_pos
  rw [holes,v,exp_neg,exp_log (by positivity)]
  field_simp
  linarith

theorem exceptional_eq (i : ℕ) :
    (n (f.plan i).N:ℝ)^3 * (f.plan i).fail =
      f.s.R^4 * ((f.E^4 * f.high)^i + (f.E^4 * f.holes)^i) := by
  unfold Plan.fail Params.exceptional
  rw [f.n_eq,f.high_eq]
  change (f.s.R*f.E^i)^3 * (f.s.R*f.E^i * f.high^i +
    f.s.R*f.E^i * ((2:ℝ)^(2*i) * exp (-f.v)^((2*i+1)/2))) = _
  rw [f.holes_eq,mul_pow (f.E^4),mul_pow (f.E^4),← pow_mul, Nat.mul_comm 4 i, pow_mul]
  ring

def weight (i : ℕ) :=
  AbsResponse.M (1/f.s.δ^2) (f.B*i) +
    10*(f.U:ℝ)*AbsResponse.A (1/f.s.δ^2) (f.B*i) (f.s.r/8)

theorem weight_poly : Subexp f.weight := by
  unfold weight AbsResponse.A AbsResponse.M
  have h : Subexp (fun i => f.B*i) := Subexp.scale Subexp.index f.B
  intro q hq hl
  open Subexp in
    exact add (add (add (const (16*(1/f.s.δ^2))) (scale h 4)) (const 4))
      (scale (divide (add (add (const (8*(1/f.s.δ^2))) (scale h 8)) (const 5)) (f.s.r/8))
        (10*f.U)) hq hl

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem high_small : f.E^4 * f.high < 1 := by
  have e : f.E^4 * f.high = (2^8 * exp (-f.β*log f.U*3/4))^f.S := by
    rw [mul_pow,← exp_nat_mul,high,E,B,← pow_mul,← pow_mul]
    congr 1
    · congr 1; ring
    congr 1
    ring
  rw [e]
  exact pow_lt_one₀ (by positivity) h.tall h.step.ne'

theorem rare_limit :
    Tendsto (fun i => 12*(f.plan i).rare*(f.plan i).fail*(f.plan i).funds 1)
      atTop (𝓝 0) := by
  have H : Subexp (fun i => 24*f.s.R^4 * (f.weight i * (f.plan i).funds 1)) :=
    Subexp.scale (Subexp.mul f.weight_poly f.budget_poly) (24*f.s.R^4)
  have hE := f.E_pos
  have h₁ := H (show 0 ≤ f.E^4 * f.high by unfold high; positivity) h.high_small
  have h₂ := H (show 0 ≤ f.E^4 * f.holes by unfold holes; positivity) f.holes_small
  have T := h₁.add h₂
  rw [add_zero] at T
  refine T.congr' (Eventually.of_forall fun i => ?_)
  calc
    _ = 24 * (f.weight i * (f.plan i).funds 1) *
        ((n (f.plan i).N:ℝ)^3*(f.plan i).fail) := by rw [f.exceptional_eq]; ring
    _ = 12 * (f.weight i * (2*(n (f.plan i).N:ℝ)^3)) *
        (f.plan i).fail * (f.plan i).funds 1 := by ring

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.exceptional_eq
#print axioms Traffic.V2.Dyadic.Family.Valid.high_small
#print axioms Traffic.V2.Dyadic.Family.Valid.rare_limit
