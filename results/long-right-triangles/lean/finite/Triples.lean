import Axes
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith


namespace Graham
open Axes

/-- The conditional atom table. Each pair has probability 1/4 of two
ones and each bit has mean 1/2. No triple independence is assumed. -/
theorem parity_table (p : Bool → Bool → Bool → ℝ)
    (total : p false false false + p false false true + p false true false + p false true true +
      p true false false + p true false true + p true true false + p true true true = 1)
    (a : p true false false + p true false true + p true true false + p true true true = 1/2)
    (b : p false true false + p false true true + p true true false + p true true true = 1/2)
    (c : p false false true + p false true true + p true false true + p true true true = 1/2)
    (ab : p true true false + p true true true = 1/4)
    (ac : p true false true + p true true true = 1/4)
    (bc : p false true true + p true true true = 1/4) (no : p true true true = 0) :
    ∀ x y z, p x y z = if (x.toNat + y.toNat + z.toNat) % 2 = 0 then 1/4 else 0 := by
  intro x y z
  cases x <;> cases y <;> cases z <;> norm_num <;> linarith

/-- Both signs give the four constraints, in order +,−,−,+. Apply
to forbidden equal labels or to forbidden simultaneous half marginals. -/
theorem corners {E : Subfield ℂ} (R : ℂ → ℂ → ℂ → Prop)
    {z x t : ℂ} (hz : z ∈ E) (hx : x ∈ E) (ht : UnitIn E t)
    (both : ∀ y ∈ E, ∀ s, UnitIn E s → ∀ w, w = z ∨ w = -z → R y (y+s) (y+w*s)) :
    let a := x
    let b := x+t
    let c := x+z*t
    let d := x+t+z*t
    R a b c ∧ R b a d ∧ R c d a ∧ R d c b := by
  have hn : UnitIn E (-t) := ⟨E.neg_mem ht.1,by rw [norm_neg,ht.2]⟩
  have b := E.add_mem hx ht.1
  have v := E.mul_mem hz ht.1
  refine ⟨both x hx t ht z (.inl rfl),?_,?_,?_⟩
  · convert both _ b _ hn _ (.inr rfl) using 1 <;> ring
  · convert both _ (E.add_mem hx v) _ ht _ (.inr rfl) using 1 <;> ring
  · convert both _ (E.add_mem b v) _ hn _ (.inl rfl) using 1 <;> ring

#print axioms parity_table
#print axioms corners
end Graham
