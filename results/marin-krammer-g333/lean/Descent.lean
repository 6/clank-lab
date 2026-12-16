import Based
import Meridian

/- Descent of equivariant open-path transport. -/
namespace Marin.Paths
open Rigidity
open Explicit (Mat)
noncomputable section
set_option maxHeartbeats 1200000

def closing (k : Type) [CommRing k] : DeckWord → Mat k
  | [] => 1
  | i :: w => closing k w * permutation k i

lemma closing_append (k : Type) [CommRing k] (u w : DeckWord) :
    closing k (u ++ w) = closing k w * closing k u := by
  induction u <;> simp [closing, *,mul_assoc]

variable {r : Root} {F K : Type} [Field F] [Field K]
local notation "Ser" => PowerSeries F

structure Flat (r : Root) (F : Type) [Field F] where
  τ : {x y : X} → Path x y → Mat (PowerSeries F)
  refl : τ (Path.refl base) = 1
  trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), τ (p.trans q) = τ q * τ p
  hom : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → τ p = τ q
  zero : ∀ {x y : X} (p : Path x y), (PowerSeries.constantCoeff F).mapMatrix (τ p) = 1
  equivariant : ∀ i {x y : X} (p : Path x y),
    τ p * permutation _ i = permutation _ i * τ (p.map (reflect r i).continuous)

namespace Flat
variable (T : Flat r F)

lemma cast {x y z : X} (p : Path x y) (e : z = y) : T.τ (p.cast rfl e) = T.τ p := by
  subst z; rfl

lemma equiv (w : DeckWord) {x y : X} (p : Path x y) :
    T.τ p * closing Ser w = closing Ser w * T.τ (p.map (move r w).continuous) := by
  induction w with
  | nil => rw [closing,mul_one,one_mul]; rfl
  | cons i w ih =>
    rw [closing, ← mul_assoc, ih, mul_assoc, T.equivariant, ← mul_assoc]
    rfl

def value (w) (p : Path base (move r w base)) : Mat Ser := closing Ser w * T.τ p

lemma value_join (u w) (p q) :
    T.value (u ++ w) (join r u w p q) = T.value w q * T.value u p := by
  unfold value join
  rw [T.cast, T.trans, closing_append, mul_assoc (closing Ser w) (T.τ q),
      ← mul_assoc (T.τ q),T.equiv]
  simp only [mul_assoc]

variable (cov : IsCoveringMap (proj r))
  (frame : ∀ u w, move r u base = move r w base → closing (PowerSeries F) u = closing (PowerSeries F) w)
include cov frame

lemma unique (u w : DeckWord) (p : Path base (move r u base)) (q : Path base (move r w base)) (h : close r u p = close r w q) : T.value u p = T.value w q := by
  obtain ⟨e,hh⟩ := Paths.compare r cov p q (invariant r u base) (invariant r w base) h
  exact congrArg₂ (· * ·) (frame u w e) ((T.cast p e.symm).symm.trans (T.hom hh))

theorem descend : ∃ M : Rep (B r) F, ∀ w p, M (close r w p) = T.value w p := by
  choose w p hp using represented r cov
  let D := fun b => T.value (w b) (p b)
  have spec (a q) : D (close r a q) = T.value a q := T.unique cov frame (w _) a (p _) q (hp (close r a q))
  have one : D 1 = 1 := by
    have h : close r [] (Path.refl base) = 1 := by apply CategoryTheory.Aut.ext; rfl
    rw [← h,spec,value,closing,T.refl,one_mul]
  have mul (a b) : D (a*b) = D a * D b := by
    obtain ⟨u,q,rfl⟩ := represented r cov a
    obtain ⟨v,s,rfl⟩ := represented r cov b
    rw [← close_join,spec,spec,spec,T.value_join]
  exact ⟨⟨⟨D,one⟩,mul⟩,spec⟩
end Flat

#print axioms Flat.descend
end
end Marin.Paths
