/- Translate the raw operations of Spokes into homomorphisms. -/
import Deletion

namespace Spokes
noncomputable section
open FreeGroup (mk)

@[simp] theorem mk_c (i : ℕ) : mk (c i) = X i := rfl
@[simp] theorem mk_nil : mk ([] : Word) = 1 := rfl
theorem mk_append (u v : Word) : mk (u ++ v) = mk u * mk v := rfl
@[simp] theorem mk_revInv (v : Word) : mk (revInv v) = (mk v)⁻¹ := by
  rw [FreeGroup.inv_mk]
  simp [revInv, FreeGroup.invRev, List.map_reverse]
@[simp] theorem mk_conj (v w : Word) : mk (conj v w) = mk v * mk w * (mk v)⁻¹ := by
  simp only [conj, mk_append, mk_revInv]

theorem mk_subst (g : EndF) (f : ℕ × Bool → Word)
    (hpos : ∀ i, mk (f (i,true)) = g (X i))
    (hneg : ∀ i, mk (f (i,false)) = (g (X i))⁻¹)
    (v : Word) : mk (v.flatMap f) = g (mk v) := by
  induction v with
  | nil => simp
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    rw [List.flatMap_cons, mk_append, ih]
    change _ = g (mk [(i,b)] * mk v)
    rw [map_mul]
    cases b
    · rw [hneg]
      change _ = g (X i)⁻¹ * _
      rw [map_inv]
    · rw [hpos]; rfl

theorem mk_forget (k : ℕ) (v : Word) : mk (forget k v) = del k (mk v) := by
  induction v with
  | nil => simp [forget]
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    change mk (forget k ((i,b)::v)) = del k (mk [(i,b)] * mk v)
    have h : mk [(i,b)] = if b then X i else (X i)⁻¹ := by cases b <;> rfl
    rw [map_mul, ← ih]
    by_cases hi : i = k
    · rw [h]
      simp [forget, hi, apply_ite (del k), del_X]
    · have he : forget k ((i,b)::v) = [(i,b)] ++ forget k v := by simp [forget, hi]
      rw [he, mk_append, h]
      simp [apply_ite (del k), del_X, hi]

theorem mk_H (k : ℕ) (v : Word) : mk (hLift k (forget k v)) = H k (mk v) := by
  let L := FreeGroup.lift fun i => if k < i then (X k)⁻¹ * X i * X k else X i
  have lift : ∀ v, mk (hLift k v) = L (mk v) := by
    intro w
    apply mk_subst
    · intro i
      change mk (if k < i then conj (revInv (c k)) (c i) else c i) = L (X i)
      simp [L, X, apply_ite mk]
    · intro i
      change mk (if k < i then conj (revInv (c k)) [(i,false)] else [(i,false)]) = (L (X i))⁻¹
      rw [apply_ite mk, mk_conj, mk_revInv, mk_c]
      change (if k < i then (X k)⁻¹ * (X i)⁻¹ * _ else (X i)⁻¹) = _
      split <;> simp [L, X, mul_assoc, *]
  have eq : L.comp (del k) = H k := by
    apply FreeGroup.ext_hom
    intro i
    change L (del k (X i)) = H k (X i)
    rw [del_X, H_X]
    by_cases hi : i = k <;> simp [hi, L, X]
  rw [lift, mk_forget]
  exact DFunLike.congr_fun eq _

def step (back : Bool) (e : Edge) : EndF :=
  FreeGroup.lift fun k => mk (byWord back e k) * X k * (mk (byWord back e k))⁻¹

theorem mk_move (back : Bool) (e : Edge) (v : Word) :
    mk (move back e v) = step back e (mk v) := by
  apply mk_subst
  · intro i
    rw [show step back e (X i) = _ from FreeGroup.lift_apply_of]
    rw [mk_conj]; rfl
  · intro i
    rw [show step back e (X i) = _ from FreeGroup.lift_apply_of, mk_conj]
    change _ * (X i)⁻¹ * _ = _
    simp [mul_assoc]

abbrev T (i j : ℕ) := step false (i,j)
abbrev B (i j : ℕ) := step true (i,j)

theorem T_X (i j k : ℕ) : T i j (X k) =
    if k < i ∨ j < k then X k
    else if k = i then X j * X k * (X j)⁻¹
    else if k = j then X j * X i * X k * (X i)⁻¹ * (X j)⁻¹
    else let d := X j * X i * (X j)⁻¹ * (X i)⁻¹
         d * X k * d⁻¹ := by
  rw [show T i j (X k) = _ from FreeGroup.lift_apply_of]
  simp only [byWord, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp only [mk_revInv, mk_append, mk_nil, mk_c] <;> simp [mul_assoc]

theorem B_X (i j k : ℕ) : B i j (X k) =
    if k < i ∨ j < k then X k
    else if k = i then (X i)⁻¹ * (X j)⁻¹ * X k * X j * X i
    else if k = j then (X i)⁻¹ * X k * X i
    else let d := (X i)⁻¹ * (X j)⁻¹ * X i * X j
         d * X k * d⁻¹ := by
  rw [show B i j (X k) = _ from FreeGroup.lift_apply_of]
  simp only [byWord, ↓reduceIte]
  split_ifs <;> simp only [mk_revInv, mk_append, mk_nil, mk_c] <;> simp [mul_assoc]

def go : Events → EndF
| [] => MonoidHom.id F
| e::s => (go s).comp (step false e)

def back : Events → EndF
| [] => MonoidHom.id F
| e::s => (step true e).comp (back s)

@[simp] theorem go_nil (u : F) : go [] u = u := rfl
@[simp] theorem back_nil (u : F) : back [] u = u := rfl
theorem go_cons (i j : ℕ) (s : Events) (u : F) :
    go ((i,j)::s) u = go s (T i j u) := rfl
theorem back_cons (i j : ℕ) (s : Events) (u : F) :
    back ((i,j)::s) u = B i j (back s u) := rfl

theorem go_append (l r : Events) (u : F) : go (l ++ r) u = go r (go l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons e l ih => obtain ⟨a,b⟩ := e; rw [List.cons_append, go_cons, ih, go_cons]
theorem back_append (l r : Events) (u : F) : back (l ++ r) u = back l (back r u) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨a,b⟩ := e; rw [List.cons_append, back_cons, ih, back_cons]

theorem mk_forward (s : Events) (i : ℕ) : mk (forward s i) = go s (X i) := by
  suffices h : ∀ v : Word, mk (s.foldl (fun v e => move false e v) v) = go s (mk v) from h (c i)
  intro v
  induction s generalizing v with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    rw [List.foldl_cons, ih, mk_move, go_cons]

theorem mk_backward (s : Events) (i : ℕ) : mk (backward s i) = back s (X i) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    change mk (move true (a,b) (backward s i)) = _
    rw [mk_move, ih, back_cons]

theorem good_iff (i j : ℕ) (s : Events) : Good i j s ↔ Z (X i) (back s (X j)) := by
  simp only [Good, free_iff, mk_H, mk_backward, Z_H]

end
end Spokes
