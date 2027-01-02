import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Departures, C.3–C.5: arithmetic of the powers after the shear

All exponents are real. We take the displayed inner factor and the seven
outer monomials as the starting formulas. This checks the exponent algebra
and its optimization only. The shear, volume and fraction estimates, hidden
constants and logarithmic losses are outside this file.
-/

namespace NBody.ShearPowers

noncomputable section

/-- Powers in the displacement bound s v / w and wedge error v λ / w,
where s = v^(-a), λ = v^(-1+ε), w = v^z. -/
theorem shear_errors (z : ℝ) (hz : 40 / 100 ≤ z) :
    1 - 75 / 100 - z ≤ -150 / 1000 ∧
    1 - 79 / 100 - z ≤ -190 / 1000 ∧
    1 + (-1 + 4 / 1000) - z ≤ -396 / 1000 ∧
    1 + (-1 + 1 / 1000) - z ≤ -399 / 1000 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Exponent of v^(-d-2) w² λ^(d-1) (w/v)². -/
def inner (d ε z : ℝ) : ℝ :=
  -d - 2 + 2 * z + (-1 + ε) * (d - 1) + 2 * (z - 1)

theorem inner_powers (z : ℝ) :
    inner 4 (4 / 1000) z = -10988 / 1000 + 4 * z ∧
    inner 7 (1 / 1000) z = -16994 / 1000 + 4 * z := by
  unfold inner
  constructor <;> ring

/-- Exponent of the two-edge product threshold Z₀. -/
def productPower : ℝ := 102 / 100

def b3 (z : ℝ) : ℝ := max (30 / 100) (90 / 100 - z)
def b4 (z : ℝ) : ℝ := max (24 / 100) (93 / 100 - z)

inductive Row where
  | o | slowO | f | oo | ofPair | ffExterior | ffTarget

/-- Outer volume times momentum fraction for m = 3, using d = 4. -/
def outer3 (z : ℝ) : Row → ℝ
  | .o          => 8 - 3 * (35 / 100)
  | .slowO      => 6 + 42 / 100 + 40 / 100 + 2 * (4 / 100)
  | .f          => 9 + 3 * b3 z - 3 * z
  | .oo         => 4 + 2 * productPower
  | .ofPair     => 6 + 2 * productPower - 2 * z
  | .ffExterior => 7 + (5 / 2) * productPower - 3 * z
  | .ffTarget   => 7 + 2 * productPower - 3 * z

/-- Outer volume times momentum fraction for m = 4, d = 7. -/
def outer4 (z : ℝ) : Row → ℝ
  | .o          => 14 - 6 * (20 / 100)
  | .slowO      => 12 + 42 / 100 + 40 / 100 + 3 * (4 / 100)
  | .f          => 13 + 4 * b4 z - z
  | .oo         => 8 + 3 * productPower
  | .ofPair     => 11 + 3 * productPower - 3 * z
  | .ffExterior => 13 + (9 / 2) * productPower - 6 * z
  | .ffTarget   => 14 + 3 * productPower - 6 * z

def total3 (z : ℝ) (r : Row) : ℝ := inner 4 (4 / 1000) z + outer3 z r
def total4 (z : ℝ) (r : Row) : ℝ := inner 7 (1 / 1000) z + outer4 z r

theorem slow_outer (z : ℝ) :
    outer3 z .slowO = 690 / 100 ∧ outer4 z .slowO = 1294 / 100 := by
  norm_num [outer3, outer4]

/-- Both affine formulas include the breakpoint. -/
theorem f3_pieces (z : ℝ) :
    (z ≤ 60 / 100 → total3 z .f = 712 / 1000 - 2 * z) ∧
    (60 / 100 ≤ z → total3 z .f = -1088 / 1000 + z) := by
  simp only [total3, outer3, (inner_powers z).1, b3]
  constructor
  · intro h
    rw [max_eq_right (by linarith : (30 : ℝ) / 100 ≤ 90 / 100 - z)]
    ring
  · intro h
    rw [max_eq_left (by linarith : 90 / 100 - z ≤ 30 / 100)]
    ring

theorem f4_pieces (z : ℝ) :
    (z ≤ 69 / 100 → total4 z .f = -274 / 1000 - z) ∧
    (69 / 100 ≤ z → total4 z .f = -3034 / 1000 + 3 * z) := by
  simp only [total4, outer4, (inner_powers z).2, b4]
  constructor
  · intro h
    rw [max_eq_right (by linarith : (24 : ℝ) / 100 ≤ 93 / 100 - z)]
    ring
  · intro h
    rw [max_eq_left (by linarith : 93 / 100 - z ≤ 24 / 100)]
    ring

def cap3 : Row → ℝ
  | .o          => -38 / 1000
  | .slowO      => -88 / 1000
  | .f          => -88 / 1000
  | .oo         => -948 / 1000
  | .ofPair     => -948 / 1000
  | .ffExterior => -438 / 1000
  | .ffTarget   => -948 / 1000

def cap4 : Row → ℝ
  | .o          => -194 / 1000
  | .slowO      => -54 / 1000
  | .f          => -34 / 1000
  | .oo         => -1934 / 1000
  | .ofPair     => -1934 / 1000
  | .ffExterior => -204 / 1000
  | .ffTarget   => -734 / 1000

theorem bound3 (z : ℝ) (hz : 40 / 100 ≤ z) (h1 : z ≤ 1) (r : Row) :
    total3 z r ≤ cap3 r := by
  cases r
  case f =>
    rcases le_total z (60 / 100) with h | h
    · rw [(f3_pieces z).1 h, cap3]
      linarith
    · rw [(f3_pieces z).2 h, cap3]
      linarith
  all_goals
    simp only [total3, (inner_powers z).1, outer3, cap3, productPower]
    linarith

theorem bound4 (z : ℝ) (hz : 40 / 100 ≤ z) (h1 : z ≤ 1) (r : Row) :
    total4 z r ≤ cap4 r := by
  cases r
  case f =>
    rcases le_total z (69 / 100) with h | h
    · rw [(f4_pieces z).1 h, cap4]
      linarith
    · rw [(f4_pieces z).2 h, cap4]
      linarith
  all_goals
    simp only [total4, (inner_powers z).2, outer4, cap4, productPower]
    linarith

/-- The m = 3 bounds are attained at z = 1, including the single F row. -/
theorem sharp3 (r : Row) : total3 1 r = cap3 r := by
  cases r
  case f =>
    rw [(f3_pieces 1).2 (by norm_num), cap3]
    norm_num
  all_goals norm_num [total3, inner, outer3, productPower, cap3]

/-- For m = 4 the two FF powers decrease with z. -/
def endpoint4 : Row → ℝ
  | .ffExterior | .ffTarget => 40 / 100
  | _ => 1

theorem sharp4 (r : Row) :
    40 / 100 ≤ endpoint4 r ∧ endpoint4 r ≤ 1 ∧ total4 (endpoint4 r) r = cap4 r := by
  cases r
  case f =>
    change (40 : ℝ) / 100 ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ total4 1 .f = cap4 .f
    rw [(f4_pieces 1).2 (by norm_num), cap4]
    norm_num
  all_goals norm_num [endpoint4, total4, inner, outer4, productPower, cap4]

/-- The other endpoint for F and the values where its two branches meet. -/
theorem f_values :
    total3 (40 / 100) .f = -88 / 1000 ∧ total3 (60 / 100) .f = -488 / 1000 ∧
    total4 (40 / 100) .f = -674 / 1000 ∧ total4 (69 / 100) .f = -964 / 1000 := by
  rw [(f3_pieces _).1 (by norm_num : (40 : ℝ) / 100 ≤ 60 / 100),
      (f3_pieces _).1 le_rfl, (f4_pieces _).1 (by norm_num : (40 : ℝ) / 100 ≤ 69 / 100),
      (f4_pieces _).1 le_rfl]
  norm_num

/-- The enlarged slow O window has the stated sharp exponents. -/
theorem slow_maxima :
    (∀ z : ℝ, 40 / 100 ≤ z → z ≤ 1 →
      total3 z .slowO ≤ -88 / 1000 ∧ total4 z .slowO ≤ -54 / 1000) ∧
    total3 1 .slowO = -88 / 1000 ∧ total4 1 .slowO = -54 / 1000 := by
  refine ⟨fun z hz h1 => ⟨bound3 z hz h1 .slowO, bound4 z hz h1 .slowO⟩, ?_, ?_⟩
  · exact sharp3 .slowO
  · exact (sharp4 .slowO).2.2

/-- Uniform negative margins for the whole table, also after halving. -/
theorem margins (z : ℝ) (hz : 40 / 100 ≤ z) (h1 : z ≤ 1) (r : Row) :
    total3 z r ≤ -38 / 1000 ∧ total4 z r ≤ -34 / 1000 ∧
    total3 z r / 2 ≤ -19 / 1000 ∧ total4 z r / 2 ≤ -17 / 1000 := by
  have h3 := (bound3 z hz h1 r).trans
    (show cap3 r ≤ -38 / 1000 by cases r <;> norm_num [cap3])
  have h4 := (bound4 z hz h1 r).trans
    (show cap4 r ≤ -34 / 1000 by cases r <;> norm_num [cap4])
  exact ⟨h3, h4, by linarith, by linarith⟩

end

#print axioms shear_errors
#print axioms inner_powers
#print axioms slow_outer
#print axioms f3_pieces
#print axioms f4_pieces
#print axioms bound3
#print axioms bound4
#print axioms sharp3
#print axioms sharp4
#print axioms f_values
#print axioms slow_maxima
#print axioms margins

end NBody.ShearPowers
