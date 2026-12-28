import Plan
import Growth

/-! Outer parameters determine the three limiting costs. The
inner index i grows after these choices. Both block counts and
prefix lengths have the same exponential growth factor. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Filter Real DyadLaw
open scoped Topology

structure Shape where
  δ : ℝ
  z : ℕ
  r : ℝ

namespace Shape
variable (s : Shape)

def t := 1-s.δ/4
def R := (2:ℝ)^(2*s.z)
def C := (1-s.δ) * Data.base s.t
def sort := (5 + 24*(1-s.δ)*(1+s.R))*s.C
def coverage := 1/s.R + s.δ + 6*s.δ + (2*s.δ + exp (-3/(8*s.δ)) + (2*s.δ + exp (-3/(8*s.δ))))
def factor (x a : ℝ) := 2*a*x/s.δ^2
def rate (y F time : ℝ) := F*time*exp 1*s.R*y
def direct (x y : ℝ) := s.factor x (2*exp 4) * s.sort + s.rate y (4*exp 2) (duration s.δ s.r)
def start := 24 / PinMass.c s.δ 1 * (3*Data.base s.t)
def own (x y : ℝ) := 2*(Data.base s.t +
  (s.start + s.factor x (3 / (PinMass.c s.δ s.r * s.r)) * s.sort +
    s.rate y (4*exp 2*pinRate s.δ s.r) (duration s.δ s.r))) +
  s.rate y (mixRate s.δ s.r) (duration s.δ s.δ)
def goal (ε : ℝ) := log (s.δ/(8*s.r))*ε
def X (U : ℕ) := 10*(U:ℝ)*((8*(1/s.δ^2)+1)/(s.r/8))
def cost (P w : ℝ) := 8*P*(12*(8*w)*(2*s.C))
def quiet := 1-Offsets.anchorBound s.δ/2

structure Valid (ε : ℝ) : Prop where
  hd : 0 < s.δ
  small : s.δ ≤ 1/100
  denom : ∃ a : ℕ, 0 < a ∧ s.δ*(a:ℝ) = 1
  hr : 0 < s.r
  gap : 8*s.r < s.δ
  cover : s.coverage < ε

theorem R_pos : 0 < s.R := by unfold R; positivity

end Shape

structure Family where
  s : Shape
  P : ℝ
  β : ℝ
  U : ℕ
  S : ℕ
  j : ℕ

namespace Family
variable (f : Family)
def a := f.P/f.S
def B := f.β*f.S
def E := (2:ℝ)^(2*f.S)
def v := log (8*f.E^4)
def price := 2*f.E
def Y := f.s.cost f.P (f.β + f.s.X f.U/f.S)
def plan (i : ℕ) : Plan where
  δ := f.s.δ
  r := f.s.r
  η := f.a/i
  κ := f.B*i
  v := f.v
  ρ := 1/f.s.R
  u := f.s.δ
  pay := f.price
  N := f.s.z + f.S*i
  D := 2^(2*f.S*i)
  U := f.U
  M := f.j*i
  K := i^2
  J := i
  L := i^3
  W := 2*i

structure Valid (ε : ℝ) : Prop where
  shape : f.s.Valid ε
  pos : 0 < f.P
  beta : 0 < f.β
  cap : 16 ≤ f.U
  step : 0 < f.S
  tall : 2^8 * exp (-f.β*log f.U*3/4) < 1
  anchor : f.E * f.s.quiet^f.j < 1
  direct : f.s.direct (1/f.P) f.Y < ε
  own : f.s.own (1/f.P) f.Y < f.s.goal ε

theorem D_eq (i : ℕ) : ((f.plan i).D:ℝ) = f.E^i := by
  change ((2^(2*f.S*i):ℕ):ℝ) = _
  push_cast
  rw [E,pow_mul]

theorem n_eq (i : ℕ) : (n (f.plan i).N:ℝ) = f.s.R*f.E^i := by
  change ((2^(2*(f.s.z+f.S*i)):ℕ):ℝ) = _
  push_cast
  rw [mul_add,← mul_assoc,pow_add,Shape.R,E,pow_mul (2:ℝ) (2*f.S)]

theorem m_eq (i : ℕ) : ((f.plan i).m:ℝ) = (1+f.s.R)*f.E^i := by
  rw [Plan.m,Nat.cast_add,f.D_eq,f.n_eq,add_mul,one_mul]

theorem E_pos : 0 < f.E := by unfold E; positivity

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem growth : 1 < f.E := one_lt_pow₀ (by norm_num) (by have := h.step; omega)
theorem scale_pos : 0 < (f.S:ℝ) := by exact_mod_cast h.step
theorem a_pos : 0 < f.a := div_pos h.pos h.scale_pos
theorem B_pos : 0 < f.B := mul_pos h.beta h.scale_pos

end Valid
end Family
end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Family.n_eq
#print axioms Traffic.V2.Dyadic.Family.m_eq
#print axioms Traffic.V2.Dyadic.Family.Valid.growth
