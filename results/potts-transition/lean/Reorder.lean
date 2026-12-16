import Flip

namespace Potts

open scoped Classical

private def put {d q : Nat} (y : V d) (a : Mark d q) (f : State d q) : State d q :=
  fun z => if (List.finRange d).all (fun j => z j == y j) then a else f z

private theorem put_apply {d q : Nat} (y : V d) (a : Mark d q)
    (f : State d q) (z : V d) :
    put y a f z = if z = y then a else f z := by
  have h : (List.finRange d).all (fun j => z j == y j) = true ↔ z = y := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    exact ⟨funext, fun e j => congrFun e j⟩
  simp only [put, h]

private theorem flatMap_perm {α β : Type} (xs : List α) {f g : α → List β}
    (h : ∀ a, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => simpa only [List.flatMap_cons] using (h a).append ih

private theorem fields_map_perm {d q : Nat} (marks : List (Mark d q))
    (base : State d q) (x : V d) (F : V d → Mark d q → Mark d q)
    (haway : ∀ z, z ≠ x → ∀ a, F z a = a)
    (hmarks : (marks.map (F x)).Perm marks)
    (xs : List (V d)) (hx : x ∈ xs) :
    ((fields marks base xs).map (fun f z => F z (f z))).Perm (fields marks base xs) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change ((marks.flatMap fun a => (fields marks base ys).map (put y a)).map
      (fun f z => F z (f z))).Perm (marks.flatMap fun a => (fields marks base ys).map (put y a))
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    by_cases hy : y = x
    · subst y
      have hput (a : Mark d q) (f : State d q) :
          (fun z => F z (put x a f z)) = put x (F x a) f := by
        funext z
        by_cases hz : z = x
        · simp [put_apply, hz]
        · simp [put_apply, hz, haway z hz]
      have hg (a : Mark d q) :
          (fun f z => F z (put x a f z)) = put x (F x a) := funext (hput a)
      simp only [hg]
      simpa only [List.flatMap_map] using
        hmarks.flatMap_right (fun a => (fields marks base ys).map (put x a))
    · have htail : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      have hput (a : Mark d q) (f : State d q) :
          (fun z => F z (put y a f z)) = put y a (fun z => F z (f z)) := by
        funext z
        by_cases hz : z = y
        · subst z
          simp [put_apply, haway y hy]
        · simp [put_apply, hz]
      apply flatMap_perm
      intro a
      have hg : (fun f z => F z (put y a f z)) =
          fun f => put y a (fun z => F z (f z)) := funext (hput a)
      rw [hg]
      simpa only [List.map_map, Function.comp_def] using (ih htail).map (put y a)

theorem flipPerm {d q N : Nat} {x : V d} (hx : x ∈ cube d N) (i : Fin d)
    (hv : ((vectors [true,false] d).map (flipVec i)).Perm (vectors [true,false] d)) :
    ((worlds d q N).map (flipBond N x i)).Perm (worlds d q N) := by
  unfold worlds
  split
  next hq =>
    let marks : List (Mark d q) := (List.finRange q).flatMap fun a =>
      (vectors [true,false] d).map fun b => (a, b)
    let base : State d q := fun _ => (⟨0, hq⟩, fun _ => false)
    let F (z : V d) (a : Mark d q) : Mark d q :=
      (a.1, if z = x then flipVec i a.2 else a.2)
    have haway (z : V d) (hz : z ≠ x) (a : Mark d q) : F z a = a := by
      simp [F, hz]
    have hmarks : (marks.map (F x)).Perm marks := by
      dsimp only [marks]
      simp [List.map_flatMap, Function.comp_def, F]
      apply flatMap_perm
      intro a
      simpa only [List.map_map, Function.comp_def] using hv.map (fun b => (a, b))
    change (((fields marks base (cube d N)).map (fun f y => f (wrap N y))).map
      (flipBond N x i)).Perm ((fields marks base (cube d N)).map (fun f y => f (wrap N y)))
    rw [List.map_map]
    have hp := (fields_map_perm marks base x F haway hmarks (cube d N) hx).map
      (fun (f : State d q) (y : V d) => f (wrap N y))
    rw [List.map_map] at hp
    exact hp
  next => exact .nil

end Potts
