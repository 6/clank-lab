
import Std
open Lean.Grind Std
namespace TriangleRamp

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {a b c u v w d e i j k : R}

/-- All ramp outputs are multiplied by twice the parameter d. -/
def Clip (d a u : R) : Prop := 0 ≤ u ∧ u ≤ 2*d ∧
    (a ≤ 0 ∧ u = 0 ∨ a = u ∨ 2*d ≤ a ∧ u = 2*d)

def Allowed (t a b c : R) : Prop := a = 0 ∨ b = 0 ∨ c = 0 ∨ a+b+c ≤ t

theorem keep (hd : 0 < d) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (s : i+j+k = 2-2*d) (p : Allowed 1 a b c)
    (A : Clip d (2*a-i) u) (B : Clip d (2*b-j) v) (C : Clip d (2*c-k) w) :
    Allowed (2*d) u v w := by
  unfold Allowed Clip at *
  grind

theorem two (hd : 0 < d) (small : 6*d < 1) (p : Allowed 1 a b c)
    (A : Clip d (2*a-(1-d)) u) (B : Clip d (2*b-(1-d)) v) (C : Clip d (2*c) w) :
    Allowed (2*d) u v w := by
  exact keep hd (by grind : 0 ≤ 1-d) (by grind : 0 ≤ 1-d) (by grind : (0:R) ≤ 0)
    (by grind) p A B (by grind)

theorem one (hd : 0 < d) (small : 6*d < 1) (p : Allowed 1 a b c)
    (A : Clip d (2*a-(2-2*d)) u) (B : Clip d (2*b) v) (C : Clip d (2*c) w) :
    Allowed (2*d) u v w := by
  exact keep hd (by grind : 0 ≤ 2-2*d) (by grind : (0:R) ≤ 0) (by grind : (0:R) ≤ 0)
    (by grind) p A (by grind) (by grind)

theorem slack (sum : a+b+c = 1)
    (A : Clip d (2*a) u) (B : Clip d (2*b-(1-d)) v) (C : Clip d (2*c-(1-d)) w) :
    2*d ≤ u+v+w := by
  unfold Clip at *
  grind


theorem gap (hd : 0 < d) (small : 6*d < 1)
    (sum : a+b+c = 1) (A : Clip d (2*a-(1-d)) u)
    (E : Clip d (2*a-(2-2*d)) e)
    (B : Clip d (2*b) v) (C : Clip d (2*c) w)
    (G : Clip d (2*b-(1-d)) i) (H : Clip d (2*c-(1-d)) j) :
    e ≤ u ∧ u-e ≤ (v+u+j-2*d) + (w+u+i-2*d) := by
  have s : 2*d ≤ v+u+j := slack (by grind) B A H
  have r : 2*d ≤ w+u+i := slack (by grind) C A G
  have I := G.1
  have J := H.1
  clear G H
  unfold Clip at *
  grind

#print axioms gap
#print axioms slack
#print axioms one
#print axioms two
end TriangleRamp
