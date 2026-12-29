import Bounds

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o b i j y z x : V}
  {S X : Finset V} {T : Bool → Finset V} {t : Table V} {u v : Bool}

structure Scene (S : Finset V) (R : Ranks V) (t : Table V)
    (o b : V) (X : Finset V) (T : Bool → Finset V) : Prop extends Strips S R o b X T where
  num : Numbered R S.card
  g : Chart R t
  ho : o ∈ S
  ob : o ≠ b

def ribbon (t : Table V) (o b : V) (u : Bool) : Sector V Vᵒᵈ where
  base i j := t o i j b
  link x y := if u then t o x b y else t o x y b
  r i j y := t o i j y
  t y z a := mirror (t o a z y)

theorem doubleMirror (a : Letter) : mirror (mirror a) = a := by cases a <;> rfl

theorem boxPanel :
    (ribbon t o b u).box i j y z = panel t o i j z y := by
  simp only [ribbon,Sector.box,doubleMirror,panel]

variable (s : Scene S R t o b X T)
include s

theorem Scene.disjoint (hx : x ∈ X) (hy : y ∈ T u) : x ≠ y := by
  have h := s.sep _ _ hx _ hy
  cases u
  · exact ne_of_apply_ne (R.pos S.card o b) (LT.lt.ne h)
  · exact (ne_of_apply_ne (R.pos S.card o b) (LT.lt.ne h)).symm

theorem Scene.pair (hi : i ∈ X) (hj : j ∈ X) (hy : y ∈ T u)
    (ij : up R S.card o b i j) : Tri R o i j y := by
  have oi := (s.row i hi).2.1
  have oj := (s.row j hj).2.1
  have oy := (s.col u y hy).2.1
  have a := s.sep _ _ hi _ hy
  have d := s.sep _ _ hj _ hy
  cases u
  · exact segment s.num oi oj oy ij d
  · exact (segment s.num oy oi oj a ij).spin

theorem Scene.triple (hx : x ∈ X) (hy : y ∈ T u) (hz : z ∈ T u)
    (zy : up R S.card o b z y) : Tri R o x z y := by
  have ox := (s.row x hx).2.1
  have oy := (s.col u y hy).2.1
  have oz := (s.col u z hz).2.1
  have a := s.sep _ _ hx _ hy
  have d := s.sep _ _ hx _ hz
  cases u
  · exact segment s.num ox oz oy d zy
  · exact (segment s.num oz oy ox zy a).spin.spin

theorem Scene.quad (hi : i ∈ X) (hj : j ∈ X) (hy : y ∈ T u) (hz : z ∈ T u)
    (ij : up R S.card o b i j) (zy : up R S.card o b z y) : Quad R o i j z y :=
  ⟨s.pair hi hj hz ij,s.pair hi hj hy ij,s.triple hi hy hz zy,s.triple hj hy hz zy⟩

theorem Scene.locality (u : Bool) :
    @Local V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b u) X (T u) u := by
  let _ := forward s.num o b
  refine @Local.mk V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b u) X (T u) u ?_ ?_ ?_
  · intro i hi j hj y hy ij h
    have oi := (s.row i hi).2.1
    have oj := (s.row j hj).2.1
    have oy := (s.col u y hy).2.1
    have bi := (s.row i hi).2.2.symm
    have bj := (s.row j hj).2.2.symm
    have ne := (s.col u y hy).2.2
    have a := s.sep _ _ hi _ hy
    have d := s.sep _ _ hj _ hy
    cases u
    · have f := (s.g.good s.num (quadfirst s.num s.ob oi oj oy bi bj ij d).spin).1
      change t o i j b = A at h
      rw [h] at f
      exact f
    · have f := (s.g.good s.num (quadfirst s.num s.ob oy oi oj ne bi a ij).spin.spin).1
      change t o i j b = M at h
      rw [h] at f
      exact f
  · intro a ha x hx y hy z hz zy v flank h
    unfold Sector.atRow
    cases v
    · have ax : a < x := flank
      rw [min_eq_right ax.le,max_eq_left ax.le]
      have f := (s.g.good s.num (s.quad ha hx hy hz ax zy)).2.1
      change mirror (t o a z y) = A at h
      rw [h] at f
      exact f
    · have xa : x < a := flank
      rw [min_eq_left xa.le,max_eq_right xa.le]
      have f := (s.g.good s.num (s.quad hx ha hy hz xa zy)).2.1
      change mirror (t o a z y) = M at h
      rw [h] at f
      exact f
  · intro i hi j hj y hy z hz ij zy
    simp only [Sector.box,ribbon,doubleMirror]
    exact (s.g.good s.num (s.quad hi hj hy hz ij zy)).1

theorem Scene.eligibility (hx : x ∈ X) (hy : y ∈ T u) (agree : R.agree o x b y) :
    (ribbon t o b u).eligible x y := by
  have ox := (s.row x hx).2.1
  have xb := (s.row x hx).2.2
  have oy := (s.col u y hy).2.1
  have by' := (s.col u y hy).2.2
  have d := s.sep _ _ hx _ hy
  have yes {a : Letter} (h : left a = true) : MZ a := by
    cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  unfold Ranks.agree at agree
  cases u
  · have f := (first s.num s.ob ox oy xb.symm d).spin
    apply yes (a := t o x y b)
    rw [(s.g.signs f).1,R.reverse x o by', ← agree, ← R.reverse o x by', f.dir]
  · have f := (first s.num s.ob oy ox by' d).spin.spin
    apply yes (a := t o x b y)
    rw [(s.g.signs f).1, ← agree, f.dir]

#print axioms Scene.locality
#print axioms Scene.eligibility
end TwoAnchors
