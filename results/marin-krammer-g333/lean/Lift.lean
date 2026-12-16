import Reversing

namespace Marin

variable {G : Type} {m : Model G}

-- This copy of the canonical entries is checked definitionally against
-- Coverage.dualTriple. The membership check below is over 24 triples.
private def liftTriples : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0,4,6), (0,5,4), (0,6,5), (1,0,6), (1,3,0), (1,6,3),
   (2,0,4), (2,1,0), (2,4,1), (3,0,5), (3,2,0), (3,5,2),
   (4,1,6), (4,6,8), (4,8,1), (5,2,4), (5,4,8), (5,8,2),
   (6,3,5), (6,5,8), (6,8,3), (8,1,3), (8,2,1), (8,3,2)]

private theorem triple_membership (a b c : Fin 9) :
    dualTriple a b c ↔ (dualLabel a, dualLabel b, dualLabel c) ∈ liftTriples :=
  Iff.rfl

private theorem atm_alias (a : Fin 9) : atm (dualLabel a) = atm a := by
  unfold dualLabel
  split
  · rename_i ha
    subst a
    rfl
  · rfl

private theorem triple_closes :
    ∀ t ∈ liftTriples, reversalCloses (atm t.1 ++ atm t.2.1 ++ atm t.2.2) deltaWord := by
  decide +kernel

private theorem rotation_closes :
    ∀ a : Fin 9, reversalCloses (atm a ++ deltaWord) (deltaWord ++ atm (dualRotateLabel a)) := by
  decide +kernel

private theorem rotation_twice_word :
    ∀ a : Fin 9, atm (dualRotateLabel (dualRotateLabel a)) = atm a := by
  decide +kernel

private theorem positive_closes :
    ∀ g : Fin 4, reversalCloses [(g,true)] (atm (dualGenerator g)) := by
  decide +kernel

private theorem negative_closes :
    ∀ g : Fin 4, reversalCloses (deltaWord ++ [(g,false)])
      ((dualInverseSuffix g).flatMap (fun f => atm f.2)) := by
  decide +kernel

private theorem simple_triple (h : Presented m) (a b c : Fin 9) (ht : dualTriple a b c) :
    m.mul (m.mul (m.simple (false,a)) (m.simple (false,b))) (m.simple (false,c)) =
      m.delta 1 := by
  have eq := h.eq_of_reversal (triple_closes _ ((triple_membership a b c).mp ht))
  simpa only [m.eval_append, m.assoc, h.atom, atm_alias, h.delta] using eq

private theorem atom_atom (h : Presented m) (a b c : Fin 9) (ht : dualTriple a b c) :
    m.mul (m.simple (false,a)) (m.simple (false,b)) = m.simple (dualCoatom c) := by
  apply m.cancelRight (h.eval_mul_inverse (atm c))
  change m.mul (m.mul (m.simple (false,a)) (m.simple (false,b))) (m.eval (atm c)) =
    m.mul (m.simple (true,dualLabel c)) (m.eval (atm c))
  rw [h.coatom, atm_alias, m.eval_append, m.assoc (m.eval deltaWord), h.inverse_mul_eval,
    m.mul_one, ← h.delta, ← h.atom]
  exact simple_triple h a b c ht

private theorem coatom_atom (h : Presented m) (a b : Fin 9) (hl : dualLabel a = dualLabel b) :
    m.mul (m.simple (true,a)) (m.simple (false,b)) = m.delta 1 := by
  have eq : atm a = atm b := by
    rw [← atm_alias a, hl, atm_alias]
  rw [h.coatom, h.atom, m.eval_append, m.assoc, eq, h.inverse_mul_eval, m.mul_one, h.delta]

private theorem simple_alias (h : Presented m) (kind : Bool) (a : Fin 9) :
    m.simple (kind,a) = m.simple (kind,dualLabel a) := by
  cases kind
  · simp only [h.atom, atm_alias]
  · simp only [h.coatom, atm_alias]

private theorem delta_neg_mul_pos (m : Model G) : m.mul (m.delta (-1)) (m.delta 1) = m.one :=
  (m.power_add (-1) 1).symm.trans m.power_zero

private theorem delta_pos_mul_neg (m : Model G) : m.mul (m.delta 1) (m.delta (-1)) = m.one :=
  (m.power_add 1 (-1)).symm.trans m.power_zero

private theorem path_atoms (h : Presented m) (l : List Factor)
    (hl : ∀ x ∈ l, x.1 = false) :
    m.path l = m.eval (l.flatMap (fun f => atm f.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    have ht : ∀ f ∈ l, f.1 = false := fun f hf => hl f (List.mem_cons_of_mem x hf)
    obtain ⟨kind, a⟩ := x
    change kind = false at hx
    subst kind
    change m.mul (m.simple (false,a)) (m.path l) = m.eval (atm a ++ l.flatMap (fun f => atm f.2))
    rw [m.eval_append, h.atom, ih ht]

private theorem suffix_atoms (g : Fin 4) :
    ∀ x ∈ dualInverseSuffix g, x.1 = false := by
  simp [dualInverseSuffix, dualAtom, or_imp, forall_and]

private theorem letter_positive (h : Presented m) (g : Fin 4) :
    m.letter (g,true) = m.simple (dualAtom (dualGenerator g)) := by
  simpa only [m.eval_single, dualAtom, h.atom, atm_alias] using h.eq_of_reversal (positive_closes g)

private theorem letter_negative (h : Presented m) (g : Fin 4) :
    m.letter (g,false) = m.mul (m.delta (-1)) (m.path (dualInverseSuffix g)) := by
  have eq := h.eq_of_reversal (negative_closes g)
  rw [m.eval_append, m.eval_single, ← h.delta, ← path_atoms h _ (suffix_atoms g)] at eq
  apply m.cancelLeft (delta_neg_mul_pos m)
  rw [← m.assoc (m.delta 1) (m.delta (-1)), delta_pos_mul_neg, m.one_mul]
  exact eq

private theorem turn_atom_word (h : Presented m) (a : Fin 9) :
    m.mul (m.eval (atm a)) (m.delta 1) =
      m.mul (m.delta 1) (m.eval (atm (dualRotateLabel a))) := by
  simpa only [m.eval_append, h.delta] using h.eq_of_reversal (rotation_closes a)

private theorem turn_inverse_word (h : Presented m) (a : Fin 9) :
    m.mul (m.eval (inverseWord (atm a))) (m.delta 1) =
      m.mul (m.delta 1) (m.eval (inverseWord (atm (dualRotateLabel a)))) := by
  apply m.cancelLeft (h.inverse_mul_eval (atm a))
  apply m.cancelRight (h.eval_mul_inverse (atm (dualRotateLabel a)))
  rw [← m.assoc (m.eval (atm a)) (m.eval (inverseWord (atm a))),
    h.eval_mul_inverse, m.one_mul]
  rw [m.assoc (m.eval (atm a)) _ (m.eval (atm (dualRotateLabel a))),
    m.assoc (m.delta 1), h.inverse_mul_eval, m.mul_one, turn_atom_word h]

private theorem turn_simple (h : Presented m) (x : Factor) :
    m.mul (m.simple x) (m.delta 1) = m.mul (m.delta 1) (m.simple (dualRotate x)) := by
  obtain ⟨_ | _, a⟩ := x
  · simpa only [dualRotate, h.atom] using turn_atom_word h a
  · simp only [dualRotate, h.coatom, m.eval_append, ← h.delta, m.assoc,
      turn_inverse_word h]

private theorem rotate_twice_simple (h : Presented m) (x : Factor) :
    m.simple (dualRotate (dualRotate x)) = m.simple x := by
  obtain ⟨_ | _, a⟩ := x
  · simp only [dualRotate, h.atom, rotation_twice_word]
  · simp only [dualRotate, h.coatom, rotation_twice_word]

private theorem back_simple (h : Presented m) (x : Factor) :
    m.mul (m.simple x) (m.delta (-1)) =
      m.mul (m.delta (-1)) (m.simple (dualRotate x)) := by
  apply m.cancelLeft (delta_neg_mul_pos m)
  apply m.cancelRight (delta_pos_mul_neg m)
  rw [m.assoc (m.delta 1) _ (m.delta 1), m.assoc (m.simple x), delta_neg_mul_pos,
    m.mul_one, ← m.assoc (m.delta 1) (m.delta (-1)), delta_pos_mul_neg, m.one_mul]
  simpa only [rotate_twice_simple h] using (turn_simple h (dualRotate x)).symm

theorem local_of_presented {G : Type} {m : Model G} (h : Presented m) : Local m where
  pos := letter_positive h
  neg := letter_negative h
  atom := atom_atom h
  coatom := coatom_atom h
  alias := simple_alias h
  turn := turn_simple h
  back := back_simple h

end Marin
