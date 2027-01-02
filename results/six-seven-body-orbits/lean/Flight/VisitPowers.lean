import Flight.Scales
import Flight.Dyadic

/-!
# Uniform margins in the visit estimates

Each constructor records an exponent obtained by multiplying the displayed
factors of the indicated estimate. The geometric and measure bounds that
supply those factors are separate from this calculation.
-/

noncomputable section
namespace SixSeven.Flight
open Filter

inductive VisitPower : ℝ → Prop where
  | isolation {n d : ℕ} (low : Low n d) :
    VisitPower (3 + (-(d:ℝ) - 2 + (d:ℝ)*eps n) + (-(d:ℝ) + (d:ℝ)*eps n) + ((n:ℝ)-3)^2 - gamma n*((n:ℝ)-3))
  | extraPair {n d : ℕ} (low : Low n d) :
    VisitPower (3 + (-(d:ℝ) - 2 + (d:ℝ)*eps n) + (-(d:ℝ) + (d:ℝ)*eps n) - (d:ℝ) + ((n:ℝ)-3)*(((n:ℝ)-3)-1))
  | innerAcceleration {n d : ℕ} (low : Low n d) :
    VisitPower (((d:ℝ)+1)*(-2+eps n) + ((n:ℝ)-3)^2 - 1)
  | innerSpin {n d : ℕ} (low : Low n d) :
    VisitPower (((d:ℝ)+3)*(-2+eps n) + ((n:ℝ)-3)^2 + ((n:ℝ)-3) - 3 - (-1+eps n))
  | innerCrossing {n d : ℕ} (low : Low n d) :
    VisitPower (((d:ℝ)+1)*(-2+eps n) + ((n:ℝ)-3)^2 + 1 - gamma n*(((n:ℝ)-3)-1))
  | sixAcceleration : VisitPower (2 - a 6 + 1 + 3*(-1+eps 6))
  | sixSpin : VisitPower (3 - 3*a 6 + 1 + 2*(-1+eps 6))
  | sixCrossing : VisitPower (4 - a 6 + 1 + 3*(-1+eps 6) - 2*gamma 6)
  | sevenAcceleration : VisitPower (6 - a 7 + 1 + 6*(-1+eps 7) - 2*0.40)
  | sevenUniform : VisitPower (-1 + 2*0.40)
  | sevenCrossing : VisitPower (8 - a 7 + 1 + 6*(-1+eps 7) - 3*gamma 7)
  | slowSpin : VisitPower (7 + 5*(-1+eps 7) - 3*a 7 + 0.40 - 0.15)
  | slowUniform : VisitPower (1 - eps 7 - 2*a 7 + 3*0.15)
  | fastSpin {z : ℝ} (hz : 0.40 ≤ z) (hu : z ≤ 1) :
    VisitPower (7 + 5*(-1+eps 7) - 3*a 7 + z - (z-0.32))
  | fastVisit {z : ℝ} (hz : 0.40 ≤ z) (hu : z ≤ 1) :
    VisitPower (1 - eps 7 - 3*a 7 - z + 3*(z-0.32))

theorem VisitPower.margin {r : ℝ} (hr : VisitPower r) : r ≤ -0.045 := by
  cases hr
  all_goals try
    rename_i n d low
    rcases low with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  all_goals norm_num [eps,a,gamma]
  all_goals linarith

theorem VisitPower.cost (p : ℝ) :
    ∀ᶠ v : ℝ in atTop, ∀ r : ℝ, VisitPower r →
      Real.log v ^ p * v ^ r ≤ v ^ (-0.015:ℝ) * v ^ (-0.015:ℝ) := by
  filter_upwards [log_cost_le (by norm_num : (-0.045:ℝ) < 0) p, eventually_ge_atTop 1]
    with v h hv r hr
  rw [show (-0.045:ℝ)/3 = -0.015 by norm_num] at h
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv hr.margin)
    (Real.rpow_nonneg (Real.log_nonneg hv) p)).trans h

end SixSeven.Flight
