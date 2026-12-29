import Five

namespace TwoAnchors
open Letter
open Finset
variable {V : Type} {R : Ranks V} {o b i j k l : V} {n : ℕ} {t : Table V}

abbrev up (R : Ranks V) (n : ℕ) (o b i j : V) :=
  R.pos n o b i < R.pos n o b j

def Mono (R : Ranks V) (t : Table V) (n : ℕ) (o b : V) (a : Letter) (X : Finset V) :=
  ∀ i ∈ X, ∀ j ∈ X, up R n o b i j → t o i j b = a

def AZ (a : Letter) := a = A ∨ a = Z

theorem allZ (a : Letter) (h : (fans a Z Z Z).ok) :
    AZ a ∧ (fans a Z Z Z).kind = a := by
  cases a <;> first | exact ⟨by unfold AZ; decide,rfl⟩ | exact absurd h (by decide)

theorem opposed {a b c d : Letter}
    (ha : AZ a) (hb : AZ b) (hc : AZ c) (hd : AZ d)
    (f : Allowed a b c d) (r : Allowed d c b a) : (fans a b c d).kind ≠ M := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  all_goals first | decide | exact (absurd f (by unfold Allowed; decide)) |
    exact (absurd r (by unfold Allowed; decide))

variable {S X : Finset V} {a : Letter}

structure Sheet (R : Ranks V) (t : Table V) (n : ℕ) (o b : V) (X : Finset V) : Prop where
  num : Numbered R n
  g : Chart R t
  ob : o ≠ b
  pts : ∀ i ∈ X, o ≠ i ∧ b ≠ i

theorem Sheet.cut (s : Sheet R t n o b X) (hi : i ∈ X) (hj : j ∈ X)
    (ij : up R n o b i j) : Tri R o i j b :=
  (first s.num s.ob (s.pts i hi).1 (s.pts j hj).1 (s.pts i hi).2 ij).spin

theorem Sheet.three (s : Sheet R t n o b X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) : Quad R o i j k b :=
  (quadfirst s.num s.ob (s.pts i hi).1 (s.pts j hj).1 (s.pts k hk).1
    (s.pts i hi).2 (s.pts j hj).2 ij jk).spin

theorem Sheet.four (s : Sheet R t n o b X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (hl : l ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) (kl : up R n o b k l) : Quad R o i j k l :=
  segfour s.num (s.pts i hi).1 (s.pts j hj).1 (s.pts k hk).1 (s.pts l hl).1 ij jk kl

theorem Sheet.agreeZ (s : Sheet R t n o b X) (h : Mono R t n o b Z X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) :
    AZ (t o i j k) ∧ t b k j i = t o i j k := by
  have q := s.three hi hj hk ij jk
  have w := (s.g.good s.num q).1
  have e := s.g.kind q
  unfold panel at e
  rw [h i hi j hj ij,h i hi k hk (ij.trans jk),h j hj k hk jk] at w e
  have d : Apart i j k b := ⟨q.1.ij,q.1.ik,q.2.1.ik,q.1.jk,q.2.1.jk,q.2.2.1.jk⟩
  exact ⟨(allZ _ w).1, (s.g.back d).trans (e.symm.trans (allZ _ w).2)⟩

theorem Sheet.altSafe (s : Sheet R t n o b X) (h : Mono R t n o b Z X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (hl : l ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) (kl : up R n o b k l) :
    ¬ Hit t i k j l := by
  have rev {x y : V} (hx : x ∈ X) (hy : y ∈ X) (xy : up R n o b x y) :
      up R n b o y x := by
    have q := s.cut hx hy xy
    rw [up,Ranks.cut s.num b o y x |>.symm,R.reverse b o q.ij,
      ← (s.g.signs q).2.2, h x hx y hy xy]
    rfl
  have q := s.four hi hj hk hl ij jk kl
  have p := segfour s.num (s.pts l hl).2 (s.pts k hk).2 (s.pts j hj).2 (s.pts i hi).2
    (rev hk hl kl) (rev hj hk jk) (rev hi hj ij)
  have r := s.g.good s.num p
  obtain ⟨a,ra⟩ := s.agreeZ h hi hj hk ij jk
  obtain ⟨c,rc⟩ := s.agreeZ h hi hj hl ij (jk.trans kl)
  obtain ⟨d,rd⟩ := s.agreeZ h hi hk hl (ij.trans jk) kl
  obtain ⟨e,re⟩ := s.agreeZ h hj hk hl jk kl
  rw [ra,rc,rd,re] at r
  have dis : Apart i j k l := ⟨q.1.ij,q.1.ik,q.2.1.ik,q.1.jk,q.2.1.jk,q.2.2.1.jk⟩
  rw [s.g.mHit dis, ← s.g.kind q]
  exact opposed a c d e (s.g.good s.num q) r

theorem Sheet.zero (s : Sheet R t n o b X) (h : Mono R t n o b O X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) : OM (t o i j k) := by
  have f := s.g.good s.num (s.three hi hj hk ij jk)
  exact (local_rules _ _ _ _ f.1).2.1 (h _ hi _ hj ij) (h _ hi _ hk (ij.trans jk)) (h _ hj _ hk jk)

theorem Sheet.gapSafe (s : Sheet R t n o b X) (h : Mono R t n o b O X)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (hl : l ∈ X)
    (ij : up R n o b i j) (jk : up R n o b j k) (kl : up R n o b k l) :
    ¬ Hit t i j k l := by
  have q := s.four hi hj hk hl ij jk kl
  have f := s.g.good s.num q
  have safe := (local_rules _ _ _ _ f.1).2.2.2.1
    (s.zero h hi hj hk ij jk) (s.zero h hi hj hl ij (jk.trans kl))
    (s.zero h hi hk hl (ij.trans jk) kl) (s.zero h hj hk hl jk kl)
  exact fun e => safe ((s.g.kind q).trans e.2)

#print axioms Sheet.altSafe
#print axioms Sheet.gapSafe
end TwoAnchors
