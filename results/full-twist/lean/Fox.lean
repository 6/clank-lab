/-
Fox pairing on the free group, evaluated on arbitrary integer-valued functions.
The implementation uses translations of the test function in place of
multiplication by monomials in the group ring.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Spokes

namespace Spokes
noncomputable section

abbrev F := FreeGroup ℕ
abbrev X : ℕ → F := FreeGroup.of
abbrev Test := F → ℤ
abbrev EndF := F →* F

/-- The lists in the interface and mathlib present the same free group. -/
theorem free_iff {a b : Word} : FreeEq a b ↔ FreeGroup.mk a = FreeGroup.mk b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ h g => exact h.trans g
    | ctxt _ _ _ ih => simp only [← FreeGroup.mul_mk, ih]
    | cancel i s => exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
    | step h => contradiction
  · have aux : ∀ {v w : Word}, FreeGroup.Red v w → FreeEq v w := by
      intro v w h
      induction h with
      | refl => exact .refl _
      | tail _ h ih =>
        cases h with
        | @not l r x b =>
          apply Cong.trans ih
          simpa only [List.append_assoc, List.nil_append, List.cons_append] using
            Cong.ctxt (moves := fun _ _ => False) l r (.cancel x b)
    intro h
    obtain ⟨_,u,v⟩ := FreeGroup.Red.exact.mp h
    exact .trans (aux u) (.symm (aux v))

private def aux (a : ℕ → Test → ℤ) : Word → Test → ℤ
| [], _ => 0
| (i,true)::w, f => a i f + aux a w (fun z => f (X i * z))
| (i,false)::w, f => -a i (fun z => f ((X i)⁻¹ * z)) + aux a w (fun z => f ((X i)⁻¹ * z))

private theorem aux_cons (a : ℕ → Test → ℤ) (w : Word) (i : ℕ) (b : Bool) (f : Test) :
    aux a ((i,b)::(i,!b)::w) f = aux a w f := by
  cases b <;> simp [aux, ← mul_assoc]

private theorem aux_sound (a : ℕ → Test → ℤ) {v w : Word} (h : FreeGroup.Red.Step v w) :
    aux a v = aux a w := by
  funext f
  cases h with
  | @not l r i b =>
    induction l generalizing f with
    | nil => exact aux_cons a r i b f
    | cons p l ih =>
      obtain ⟨j,s⟩ := p
      cases s <;> simp only [List.cons_append, aux, ih]

private def D (a : ℕ → Test → ℤ) (v : F) : Test → ℤ := Quot.lift (aux a) (fun _ _ => aux_sound a) v

private theorem D_mul (a : ℕ → Test → ℤ) (u v : F) (f : Test) :
    D a (u*v) f = D a u f + D a v (fun z => f (u*z)) := by
  obtain ⟨l⟩ := u
  obtain ⟨r⟩ := v
  change aux a (l ++ r) f = aux a l f + aux a r (fun z => f (FreeGroup.mk l*z))
  induction l generalizing f with
  | nil => simp [aux, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    obtain ⟨i,s⟩ := p
    have eq : FreeGroup.mk ((i,s)::l) = FreeGroup.mk [(i,s)] * FreeGroup.mk l := rfl
    rw [eq]
    cases s
    · change _ = _ + aux a r (fun z => f ((X i)⁻¹ * FreeGroup.mk l * z))
      simp only [List.cons_append, aux, ih, add_assoc, mul_assoc]
    · change _ = _ + aux a r (fun z => f (X i * FreeGroup.mk l * z))
      simp only [List.cons_append, aux, ih, add_assoc, mul_assoc]

private theorem D_inv (a : ℕ → Test → ℤ) (v : F) (f : Test) :
    D a v⁻¹ f = -D a v (fun z => f (v⁻¹*z)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D_mul, inv_mul_cancel]
  rfl

private theorem D_X (a : ℕ → Test → ℤ) (i : ℕ) (f : Test) :
    D a (X i) f = a i f := by
  change a i f + 0 = _
  simp

def entry (i j : ℕ) (f : Test) : ℤ :=
  if i = j then f 1 - f (X i)
  else if i < j then f 1 - f (X i) - f (X j) + f (X j * X i)
  else 0

private def coeff (v : F) (i : ℕ) (h : Test) : ℤ :=
  D (entry i) v (fun z => h (X i * z⁻¹))

def E (u v : F) (f : Test) : ℤ :=
  D (coeff v) u (fun z => f (z⁻¹ * u))

@[simp] theorem E_one (v : F) (f : Test) : E 1 v f = 0 := rfl

theorem E_mul (u v w : F) (f : Test) :
    E (u*v) w f = E u w (fun z => f (z*v)) + E v w f := by
  simp only [E, D_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem E_inv (u v : F) (f : Test) : E u⁻¹ v f = -E u v (fun z => f (z*u⁻¹)) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← E_mul, mul_inv_cancel, E_one]

private theorem E_X (i : ℕ) (v : F) (f : Test) : E (X i) v f = D (entry i) v f := by
  simp only [E, D_X, coeff, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

theorem E_XX (i j : ℕ) (f : Test) : E (X i) (X j) f = entry i j f := by rw [E_X, D_X]

theorem E_mul' (u v w : F) (f : Test) :
    E u (v*w) f = E u v f + E u w (fun z => f (v*z)) := by
  induction u using FreeGroup.induction_on generalizing f with
  | one => simp
  | of i => simp only [← show X i = FreeGroup.of i from rfl, E_X, D_mul]
  | inv_of i ih => simp only [E_inv, ih, mul_assoc, neg_add]
  | mul x y hx hy =>
    simp only [E_mul, hx, hy, mul_assoc]
    abel

@[simp] theorem E_one' (u : F) (f : Test) : E u 1 f = 0 := by
  have h := E_mul' u 1 1 f
  simp only [one_mul] at h
  exact (add_left_cancel (show E u 1 f + E u 1 f = E u 1 f + 0 by simpa only [add_zero] using h.symm))

theorem E_inv' (u v : F) (f : Test) : E u v⁻¹ f = -E u v (fun z => f (v⁻¹*z)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← E_mul', inv_mul_cancel, E_one']

def Z (u v : F) : Prop := ∀ f, E u v f = 0

end
end Spokes
