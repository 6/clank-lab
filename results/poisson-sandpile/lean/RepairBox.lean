import ReturnOrder
import Locality

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Packing
variable {D N R : Nat} {A M : Region d}

def Extremes (A : Region d) (i : Fin d) (I : Interval) :=
  (∀ x, A x → I.Contains (x i)) ∧
  (∃ x, A x ∧ x i = I.lo) ∧ (∃ x, A x ∧ x i = I.hi)

theorem bounds_exist {r : Nat} (h : Candidate M r R N A) (i : Fin d) :
    ∃ I, Extremes A i I := by
  induction h with
  | single p hp _ =>
    refine ⟨⟨p i,p i,Int.le_refl _⟩,?_,⟨p,rfl,rfl⟩,⟨p,rfl,rfl⟩⟩
    rintro x rfl
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | @merge U V _ _ _ _ ih ik =>
    obtain ⟨I,hi,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := ih
    obtain ⟨J,hj,⟨c,hc,ec⟩,⟨e,he,ee⟩⟩ := ik
    have := I.ordered
    refine ⟨⟨min I.lo J.lo,max I.hi J.hi,by omega⟩,?_,?_,?_⟩
    · rintro x (h|h)
      · have ⟨_,_⟩ := hi x h; unfold Interval.Contains; dsimp; omega
      · have ⟨_,_⟩ := hj x h; unfold Interval.Contains; dsimp; omega
    · by_cases h : I.lo ≤ J.lo
      · exact ⟨a,.inl ha,by dsimp; omega⟩
      · exact ⟨c,.inr hc,by dsimp; omega⟩
    · by_cases h : I.hi ≤ J.hi
      · exact ⟨e,.inr he,by dsimp; omega⟩
      · exact ⟨b,.inl hb,by dsimp; omega⟩

def rect (A : Region d) : Box (Fin d) := fun i =>
  if h : ∃ I, Extremes A i I then h.choose else ⟨0,0,Int.le_refl _⟩

theorem extrema {r : Nat} (h : Candidate M r R N A) (i : Fin d) :
    Extremes A i (rect A i) := by
  unfold rect; split
  · rename_i e; exact e.choose_spec
  · rename_i e; exact (e (bounds_exist h i)).elim

theorem hull {r : Nat} (h : Candidate M r R N A) {x : Site d} :
    Inside (rect A) x ↔ Hull A x := by
  constructor
  · intro f i
    obtain ⟨_,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := extrema h i
    have ⟨_,_⟩ := f i
    exact ⟨a,b,ha,hb,by omega,by omega⟩
  · intro f i
    obtain ⟨a,b,ha,hb,la,lb⟩ := f i
    exact ⟨Int.le_trans ((extrema h i).1 _ ha).1 la,
      Int.le_trans lb ((extrema h i).1 _ hb).2⟩

structure PassData where
  D : Nat
  N : Nat
  R : Nat
  n : Nat
  H : Int → Prop
  gap : Int
  scale : 10*D ≤ R
  large : 20 ≤ R
  cap : 0 < N
  unit : 0 < n
  spacing : Spaced H gap
  wide : (n:Int)*(2*(T N R:Int)+1) ≤ gap

namespace PassData
variable (p : PassData)

def Idx (M : Region d) := {A // Isolated M (10*p.D) p.R p.N A}
def boxes (M : Region d) (a : p.Idx M) :=
  expand (p.R/5) (p.n:Int) p.H (rect a.val)

theorem radius : p.R ≤ T p.N p.R := by
  have := Nat.mul_le_mul_right p.R (show 1 ≤ 3*p.N by have := p.cap; omega)
  unfold T; omega

theorem sep (M : Region d) : Boxes.Separated (p.boxes M) (p.R / 2 : Nat) := by
  apply repair_separated (F := fun a : p.Idx M => rect a.val) p.large
  intro a b ne u v hu hv
  apply byContradiction
  intro no
  apply ne
  apply Subtype.ext
  apply a.property.2 _ b.property.1
  refine ⟨u,v,(hull a.property.1.1).mp hu,(hull b.property.1.1).mp hv,?_⟩
  intro i
  have h : ¬ (u i + p.R < v i ∨ v i + p.R < u i) := fun h => no ⟨i,h⟩
  omega

theorem diam (M : Region d) (a : p.Idx M) (i : Fin d) :
    (p.boxes M a i).hi - (p.boxes M a i).lo ≤ (↑(2*T p.N p.R):Int) := by
  obtain ⟨_,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := extrema a.property.1.1 i
  have := pass_diameter p.scale a.property.1.1 (inHull hu) (inHull hv) i
  have e := ((rect a.val i).pad (p.R/5)).align_bounds (Hits p.n p.H)
  unfold boxes expand
  unfold Interval.pad at e ⊢
  dsimp only at e ⊢
  have := p.radius
  have := p.large
  omega

theorem width : 2 * (p.n:Int) ≤ p.gap := by
  have := p.radius
  have := p.large
  have hh := Int.mul_le_mul_of_nonneg_left (show (2:Int) ≤ 2*T p.N p.R+1 by omega)
    (Int.natCast_nonneg p.n)
  rw [Int.mul_comm _ 2] at hh
  exact Int.le_trans hh p.wide

def family (M : Region d) : Family d (Hits p.n p.H) where
  ι := p.Idx M
  B := p.boxes M
  D := 2*T p.N p.R
  bound := p.diam M
  sep := by
    intro a b ne u v hu hv
    obtain ⟨i,h⟩ := p.sep M ne hu hv
    have := p.large
    exact ⟨i,by omega⟩
  aligned := fun a i => expand_aligned (by have := p.unit; omega) p.spacing p.width _ _ i
  unique := by
    intro a i u v hu hv
    apply target_unique (by have := p.unit; omega) p.spacing _ hu hv
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (by have := p.diam M a i; omega) (Int.natCast_nonneg p.n)) p.wide

#print axioms family
end PassData
end
end Sandpile.Lattice
