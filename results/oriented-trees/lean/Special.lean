import Affine

/-! On an affine quotient, a weak near-unanimity operation has an
injective exceptional argument for each fixed common value. Specialness
therefore makes that binary trace the second projection. -/

namespace Triad.Affine
variable {V M : Type}

namespace Group
theorem cancel (g : Group M) (a b c : M) (e : g.add a c = g.add b c) : a = b := by
  have h := congrArg (fun x => g.add x (g.neg c)) e
  simpa only [g.assoc,g.inv,g.right] using h
end Group

def pulse {n : Nat} (j : Fin n) (x y : V) (i : Fin n) := if i = j then y else x

structure Special (o : Op V) where
  arity : 2 ≤ o.n
  trace : V → V → V
  wnu : ∀ x y j, o.f (pulse j x y) = trace x y
  special : ∀ x y, trace x (trace x y) = trace x y

namespace Domain
variable {D : Domain V M} {o : Op V}

theorem Action.idem (F : D.Action o) (x : M) : F.f (fun _ => x) = x := by
  have e := F.descends (fun _ => D.rep x) (fun _ => D.inside x)
  rw [o.idem,D.section_eq] at e
  simpa only [D.section_eq] using e.symm

/-- Equality of outputs at every single exception propagates to equality
on the diagonals. This avoids any assumption on the characteristic. -/
theorem Action.separate (F : D.Action o) (x y z : M)
    (eq : ∀ j, F.f (pulse j x y) = F.f (pulse j x z)) : y = z := by
  let fill := fun (k : Nat) (v : M) (i : Fin o.n) => if i.val < k then v else x
  have step (k : Nat) (hk : k < o.n) (v : M) :
      D.g.add (F.f (fill (k+1) v)) x =
      D.g.add (F.f (fill k v)) (F.f (pulse ⟨k,hk⟩ x v)) := by
    have e := F.additive (fill (k+1) v) (fun _ => x)
    rw [F.idem] at e
    rw [← e,← F.additive]
    apply congrArg F.f
    funext i
    by_cases a : i.val = k
    · have b : i = ⟨k,hk⟩ := Fin.ext a
      simp [fill,pulse,b,D.g.comm x v]
    · have b : i ≠ ⟨k,hk⟩ := fun t => a (congrArg Fin.val t)
      simp only [pulse,ite_eq_right b,fill]
      split <;> split <;> first | rfl | omega
  have same (k : Nat) (hk : k ≤ o.n) : F.f (fill k y) = F.f (fill k z) := by
    induction k with
    | zero => simp [fill]
    | succ k ih =>
      apply D.g.cancel _ _ x
      rw [step k hk,step k hk,ih (by omega),eq]
  have final (v : M) : fill o.n v = fun _ => v := funext fun i => ite_eq_left i.isLt
  simpa only [final,F.idem] using same o.n (Nat.le_refl _)

theorem Action.exception (F : D.Action o) (W : Special o) {x y : V} (hx : D.B x) (hy : D.B y)
    (j : Fin o.n) :
    D.B (W.trace x y) ∧ D.q (W.trace x y) = F.f (pulse j (D.q x) (D.q y)) := by
  have valid (i : Fin o.n) : D.B (pulse j x y i) := by
    unfold pulse
    split
    · exact hy
    · exact hx
  rw [← W.wnu x y j]
  refine ⟨F.closed _ valid,(F.descends _ valid).trans (congrArg F.f ?_)⟩
  funext i
  unfold pulse
  split <;> rfl

theorem Action.second (F : D.Action o) (W : Special o) {x y : V} (hx : D.B x) (hy : D.B y) :
    D.q (W.trace x y) = D.q y := by
  apply F.separate (D.q x)
  intro j
  obtain ⟨mem,e⟩ := F.exception W hx hy j
  rw [← (F.exception W hx mem j).2,W.special,e]

#print axioms Action.second
end Domain
end Triad.Affine
