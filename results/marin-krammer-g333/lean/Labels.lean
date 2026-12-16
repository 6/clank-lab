import Witness

/- Code a monomial matrix by its action on
   ζ^j e_i. The permutation of the three axes is i ↦ t ± i.
   The last column phase is forced by product one. -/
namespace Marin.Rigidity
open Slot
namespace Labels
abbrev Code := Bool × Fin 3 × Fin 3 × Fin 3
def apply (c : Code) (x : Mirror) : Mirror :=
  let (b,t,u,w) := c
  (if b then t-x.1 else t+x.1, x.2 + if x.1 = 0 then u else if x.1 = 1 then w else -u-w)
def ref (p : Mirror) : Code :=
  (true, p.1, (swap p (0,0)).2, (swap p (1,0)).2)
def involution (c : Code) : Prop :=
  c ≠ (false,0,0,0) ∧ ∀ x, apply c (apply c x) = x
instance (c : Code) : Decidable (involution c) := by unfold involution; infer_instance
set_option maxHeartbeats 3000000

theorem decode : ∀ p x, apply (ref p) x = swap p x := by decide +kernel
theorem classify : ∀ c, involution c ↔ c = ref (c.2.1,
    (apply c (-c.2.1+1,0)).2) := by decide +kernel
theorem recover : ∀ p, ((ref p).2.1, (apply (ref p) (-(ref p).2.1+1,0)).2) = p := by
  decide +kernel

def reflections : Mirror ≃ {c : Code // involution c} where
  toFun p := ⟨ref p, (classify _).mpr (by rw [recover])⟩
  invFun c := (c.val.2.1, (apply c.val (-c.val.2.1+1,0)).2)
  left_inv := recover
  right_inv c := Subtype.ext ((classify _).mp c.property).symm

def lookup : Mirror → Slot
  | (0,0) => v | (0,1) => Q | (0,2) => Slot.P
  | (1,i) => A i
  | (2,i) => X (-i)

def labels : Slot ≃ Mirror where
  toFun := mirror
  invFun := lookup
  left_inv := by rintro (_|i|i|_|_) <;> first | rfl | revert i; decide
  right_inv := by intro p; revert p; decide

-- Corran–Picantin, p. 12. S swaps axes 1,2. T_i e₀ = ζ^i e₁.
def cp : Fin 4 → Code := Fin.cases (true,0,0,0) (fun i => (true,1,i,-i))
lemma projected : ∀ i, cp i = ref (gen i) := by decide +kernel

def permute (i : Fin 4) (a : Slot) : Slot :=
  let c := cp i
  let r := ref (mirror a)
  let d (x : Mirror) := apply c (apply r (apply c x))
  let t := (d (0,0)).1
  lookup (t, (d (-t+1,0)).2)

lemma action (i : Fin 4) (a : Slot) : mirror (permute i a) = conj (gen i) (mirror a) := by
  have h (x) : apply (cp i) (apply (ref (mirror a)) (apply (cp i) x)) =
      apply (ref (conj (gen i) (mirror a))) x := by
    rw [projected, decode, decode, decode, decode, mirrors.2.1]
  unfold permute
  simp only [h]
  refine (labels.right_inv _).trans ?_
  rw [show ∀ p, (apply (ref p) (0,0)).1 = (ref p).2.1 by decide]
  exact recover _

lemma square : ∀ i a, permute i (permute i a) = a := by
  intro i a
  apply labels.injective
  change mirror _ = mirror _
  rw [action, action]
  exact (show ∀ x y, conj x (conj x y) = y by decide) _ _

lemma move : ∀ i : Fin 3, permute 0 (permute i.succ v) = A i := by decide +kernel

end Labels
end Marin.Rigidity
