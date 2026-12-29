import Mathlib

/-! Oler's inequality in an equilateral triangle. Work in the basis
(1, ω). The determinant gives area in units of a unit equilateral
triangle. The long-edge inequality uses the Heron argument of Folkman
and Graham, A packing inequality for compact convex subsets of the plane,
Lemma 1. The rest of the proof will sum over empty circumcircles. -/
namespace TrianglePacking.Oler
noncomputable section

abbrev Pt := ℝ × ℝ
def sq (a b : Pt) := (b.1-a.1)^2 + (b.1-a.1)*(b.2-a.2) + (b.2-a.2)^2
def len (a b : Pt) := √(sq a b)
def area (a b c : Pt) := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
def dot (a b c : Pt) := sq a c + sq b c - sq a b
def inc (a b c d : Pt) := dot a b d * area a b c - dot a b c * area a b d
def flux (a b : Pt) := (a.1-b.1)*(a.2+b.2)

theorem sq_nn (a b : Pt) : 0 ≤ sq a b := by
  unfold sq
  nlinarith [sq_nonneg (b.1-a.1+b.2-a.2),sq_nonneg (b.1-a.1),sq_nonneg (b.2-a.2)]

theorem len_sq (a b : Pt) : len a b ^ 2 = sq a b := Real.sq_sqrt (sq_nn a b)
theorem len_ge {a b : Pt} (h : 1 ≤ sq a b) : 1 ≤ len a b := by
  unfold len
  exact Real.one_le_sqrt.mpr h

theorem sq_sym (a b : Pt) : sq a b = sq b a := by unfold sq; ring
theorem len_sym (a b : Pt) : len a b = len b a := by rw [len,sq_sym]; rfl
theorem area_rot (a b c : Pt) : area a b c = area b c a := by unfold area; ring
theorem area_flip (a b c : Pt) : area b a c = -area a b c := by unfold area; ring
theorem dot_flip (a b c : Pt) : dot b a c = dot a b c := by
  unfold dot
  rw [sq_sym b a,add_comm]
theorem inc_rot (a b c d : Pt) : inc a b c d = inc b c a d := by unfold inc dot sq area; ring
theorem inc_flip (a b c d : Pt) : inc b a c d = -inc a b c d := by
  rw [inc,inc,area_flip a b c,area_flip a b d,dot_flip a b c,dot_flip a b d]
  ring
theorem inc_last (a b c d : Pt) : inc a b d c = -inc a b c d := by unfold inc; ring
theorem area_flux (a b c : Pt) : area a b c = flux a b + flux b c + flux c a := by
  unfold area flux
  ring

theorem area_sq (a b c : Pt) :
    3*area a b c ^ 2 + dot a b c ^ 2 = 4*sq a c*sq b c := by
  unfold area dot sq
  ring

theorem heron {x y z A : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (ha : 0 ≤ A)
    (he : 3*A^2+(y^2+z^2-x^2)^2 = 4*y^2*z^2) : y+z-x ≤ A := by
  by_cases h : y+z ≤ x
  · linarith
  have p : 0 < y+z-x := by linarith
  have h1 : 1 ≤ x+y-z := by linarith
  have h2 : 1 ≤ x+z-y := by linarith
  have h3 : 3*(y+z-x) ≤ x+y+z := by linarith
  have h4 : 3*(y+z-x) ≤ (x+y+z)*((x+y-z)*(x+z-y)) :=
    h3.trans (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le h1 h2))
  have h5 := mul_le_mul_of_nonneg_right h4 p.le
  have hs : (y+z-x)^2 ≤ A^2 := by nlinarith only [he,h5]
  nlinarith

/-- At an angle over 120 degrees use the edge to absorb a possible
deficit. Its neighbor across a Delaunay edge will have angle below 60. -/
def weight (a b c : Pt) :=
  if dot a b c < -area a b c then -(len a b-1)
  else if area a b c < dot a b c then len a b-1 else 0

theorem weight_range {a b : Pt} (h : 1 ≤ sq a b) (c : Pt) :
    -(len a b-1) ≤ weight a b c ∧ weight a b c ≤ len a b-1 := by
  have := len_ge h
  unfold weight
  split_ifs <;> constructor <;> linarith

theorem longest {a b c : Pt} (hp : 0 < area a b c)
    (hx : 1 ≤ sq a b) (hy : 1 ≤ sq b c) (hz : 1 ≤ sq c a)
    (hy' : sq b c ≤ sq a b) (hz' : sq c a ≤ sq a b) :
    1+weight a b c+weight b c a+weight c a b ≤ area a b c := by
  have h1 := len_ge hx
  have h2 := len_ge hy
  have h3 := len_ge hz
  have h4 := (weight_range hy a).2
  have h5 := (weight_range hz b).2
  have h6 := area_sq a b c
  rw [sq_sym a c,← len_sq c a,← len_sq b c] at h6
  have hd : dot a b c = sq b c+sq c a-sq a b := by rw [dot,sq_sym a c,add_comm]
  by_cases h : dot a b c < -area a b c
  · have h7 : len b c + len c a - len a b ≤ area a b c := by
      apply heron h1 h2 h3 (Real.sqrt_le_sqrt hy') (Real.sqrt_le_sqrt hz') hp.le
      rw [hd] at h6
      simpa only [len_sq,mul_comm (sq c a) (sq b c),mul_left_comm,mul_assoc] using h6
    rw [weight]
    simp only [h,↓reduceIte]
    linarith
  have hl : dot a b c ≤ area a b c := by
    by_contra! ht
    have h7 : dot a b c ^ 2 ≤ (len c a)^2*(len b c)^2 := by
      rw [len_sq,len_sq,pow_two]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have ht : len b c * len c a ≤ area a b c := by
    have h7 : dot a b c ^ 2 ≤ area a b c ^ 2 := by nlinarith
    have : (len b c * len c a)^2 ≤ area a b c ^ 2 := by nlinarith only [h6,h7]
    nlinarith
  rw [weight]
  simp only [h,not_lt.mpr hl,↓reduceIte]
  nlinarith

theorem local_bound {a b c : Pt} (hp : 0 < area a b c)
    (hx : 1 ≤ sq a b) (hy : 1 ≤ sq b c) (hz : 1 ≤ sq c a) :
    1+weight a b c+weight b c a+weight c a b ≤ area a b c := by
  have h1 := area_rot a b c
  have h2 := area_rot b c a
  rcases le_total (sq a b) (sq b c) with h | h
  · rcases le_total (sq c a) (sq b c) with h' | h'
    · linarith [longest (by linarith) hy hz hx h' h]
    · linarith [longest (by linarith) hz hx hy (h.trans h') h']
  · rcases le_total (sq c a) (sq a b) with h' | h'
    · exact longest hp hx hy hz h h'
    · linarith [longest (by linarith) hz hx hy h' (h.trans h')]

end
end TrianglePacking.Oler
