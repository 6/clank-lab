import Std.Tactic
namespace CubicPeriod

/-- Signed sums of the indicator of the distinguished class, grouped by the
cubic character taking the values 1, ζ, ζ². Coordinates use ζ² = -1 - ζ. -/
def coordinates (u v w : Int) : Int × Int := (u - w, v - w)

/-- The Hecke relation is for the raw period. Both character sums have
zero constant term. At conductor 13 the factor a₁₃+2 is -2. At conductor
1 the factor is 1. The conclusion is nonzero even modulo (1-ζ). -/
theorem divided_transfer (seed u v w : Int) (conductorThirteen : Bool)
    (hseed : seed % 3 ≠ 0)
    (htrace : -3 * (u + v + w) =
      (if conductorThirteen then -2 else 1) * (-3 * seed)) :
    ((coordinates u v w).1 + (coordinates u v w).2) % 3 ≠ 0 ∧
      coordinates u v w ≠ (0, 0) := by
  unfold coordinates
  cases conductorThirteen <;> simp at htrace <;>
    constructor
  all_goals first | omega | (intro h; have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h; dsimp at h₁ h₂; omega)

/-- For a finite genus packet the raw period of the function 1-3g
is obtained by summing with signs. -/
theorem raw_period (pos neg markedPos markedNeg : Int) (balance : pos = neg) :
    ((pos - markedPos) - 2 * markedPos) -
      ((neg - markedNeg) - 2 * markedNeg) = -3 * (markedPos - markedNeg) := by omega

theorem calibration : (2 - 1 : Int) % 3 = 1 ∧ -3 * (2 - 1 : Int) = -3 := by decide
#print axioms divided_transfer
#print axioms raw_period
#print axioms calibration
end CubicPeriod
