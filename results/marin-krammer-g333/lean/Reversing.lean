import Presentation

namespace Marin

variable {G : Type} {m : Model G}

theorem Model.eval_append (m : Model G) (x y : Word) :
    m.eval (x ++ y) = m.mul (m.eval x) (m.eval y) := by
  induction x with
  | nil => exact (m.one_mul _).symm
  | cons a x ih =>
    change m.mul (m.letter a) (m.eval (x ++ y)) =
      m.mul (m.mul (m.letter a) (m.eval x)) (m.eval y)
    rw [ih, m.assoc]

@[simp] theorem Model.eval_single (m : Model G) (a : Letter) : m.eval [a] = m.letter a :=
  m.mul_one _

private def flip (a : Letter) : Letter := (a.1, !a.2)

private theorem inverse_cons (a : Letter) (w : Word) :
    inverseWord (a :: w) = inverseWord w ++ [flip a] := by
  simp [inverseWord, flip]

private theorem letter_inv (h : Presented m) (a : Letter) :
    m.mul (m.letter a) (m.letter (flip a)) = m.one := h.inv a.1 a.2

private theorem inv_letter (h : Presented m) (a : Letter) :
    m.mul (m.letter (flip a)) (m.letter a) = m.one := by
  have eq := h.inv a.1 (!a.2)
  simpa only [Bool.not_not] using eq

theorem Presented.eval_mul_inverse (h : Presented m) (w : Word) :
    m.mul (m.eval w) (m.eval (inverseWord w)) = m.one := by
  induction w with
  | nil => exact m.one_mul _
  | cons a w ih =>
    rw [inverse_cons, m.eval_append, m.eval_single]
    change m.mul (m.mul (m.letter a) (m.eval w))
        (m.mul (m.eval (inverseWord w)) (m.letter (flip a))) = m.one
    rw [m.assoc, ← m.assoc (m.eval w), ih, m.one_mul, letter_inv h]

theorem Presented.inverse_mul_eval (h : Presented m) (w : Word) :
    m.mul (m.eval (inverseWord w)) (m.eval w) = m.one := by
  induction w with
  | nil => exact m.one_mul _
  | cons a w ih =>
    rw [inverse_cons, m.eval_append, m.eval_single]
    change m.mul (m.mul (m.eval (inverseWord w)) (m.letter (flip a)))
        (m.mul (m.letter a) (m.eval w)) = m.one
    rw [m.assoc, ← m.assoc (m.letter (flip a)), inv_letter h, m.one_mul, ih]

theorem Model.cancelLeft (m : Model G) {x xi y z : G}
    (hinv : m.mul xi x = m.one) (eq : m.mul x y = m.mul x z) : y = z := by
  have eq' := congrArg (m.mul xi) eq
  simpa only [← m.assoc, hinv, m.one_mul] using eq'

theorem Model.cancelRight (m : Model G) {x xi y z : G}
    (hinv : m.mul x xi = m.one) (eq : m.mul y x = m.mul z x) : y = z := by
  have eq' := congrArg (fun t => m.mul t xi) eq
  simpa only [m.assoc, hinv, m.mul_one] using eq'

private theorem exchangeRight (h : Presented m) (x y : Fin 4) (a b : Word)
    (he : m.eval ((x,true) :: a) = m.eval ((y,true) :: b)) :
    m.eval [(x,false),(y,true)] = m.eval (a ++ inverseWord b) := by
  change m.mul (m.letter (x,true)) (m.eval a) =
    m.mul (m.letter (y,true)) (m.eval b) at he
  rw [m.eval_append]
  change m.mul (m.letter (x,false)) (m.eval [(y,true)]) = _
  rw [m.eval_single]
  apply m.cancelLeft (h.inv x false)
  apply m.cancelRight (h.eval_mul_inverse b)
  simp only [Bool.not_false]
  have hx : m.mul (m.letter (x,true)) (m.letter (x,false)) = m.one := h.inv x true
  rw [← m.assoc (m.letter (x,true)) (m.letter (x,false)), hx, m.one_mul]
  rw [m.assoc (m.letter (x,true)) _ (m.eval b), m.assoc (m.eval a),
    h.inverse_mul_eval, m.mul_one, he]

private theorem exchangeLeft (h : Presented m) (x y : Fin 4) (a b : Word)
    (he : m.eval (a ++ [(x,true)]) = m.eval (b ++ [(y,true)])) :
    m.eval [(x,true),(y,false)] = m.eval (inverseWord a ++ b) := by
  simp only [m.eval_append, m.eval_single] at he
  rw [m.eval_append]
  change m.mul (m.letter (x,true)) (m.eval [(y,false)]) = _
  rw [m.eval_single]
  apply m.cancelRight (h.inv y true)
  apply m.cancelLeft (h.inverse_mul_eval a)
  have hy : m.mul (m.letter (y,false)) (m.letter (y,true)) = m.one := h.inv y false
  rw [m.assoc (m.letter (x,true)) (m.letter (y,false)), hy, m.mul_one]
  rw [← m.assoc (m.eval a), ← m.assoc (m.eval a), h.eval_mul_inverse, m.one_mul, he]

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
  rcases hx with hx | hx | hx | hx
  · exact .inl (Fin.ext hx)
  · exact .inr (.inl (Fin.ext hx))
  · exact .inr (.inr (.inl (Fin.ext hx)))
  · exact .inr (.inr (.inr (Fin.ext hx)))

-- a^-1 b is replaced by A B^-1, where a A = b B.
private def rightTail (a b : Fin 4) : Word :=
  if a = 0 then [(b,true),(0,true)]
  else if b = 0 then [(0,true),(a,true)]
  else if a = 1 then [(3,true)]
  else if a = 2 then [(1,true)]
  else [(2,true)]

-- a b^-1 is replaced by A^-1 B, where A a = B b.
private def leftTail (a b : Fin 4) : Word :=
  if a = 0 then [(0,true),(b,true)]
  else if b = 0 then [(a,true),(0,true)]
  else if a = 1 then [(2,true)]
  else if a = 2 then [(3,true)]
  else [(1,true)]

private theorem rightTail_eq (h : Presented m) (a b : Fin 4) (hab : a ≠ b) :
    m.eval ((a,true) :: rightTail a b) = m.eval ((b,true) :: rightTail b a) := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (hab rfl)
    | exact h.braid _ (by decide)
    | exact (h.braid _ (by decide)).symm
    | exact h.eqVU
    | exact h.eqVU.symm
    | exact h.eqTV
    | exact h.eqTV.symm
    | exact h.eqTV.symm.trans h.eqVU
    | exact h.eqVU.symm.trans h.eqTV

private theorem leftTail_eq (h : Presented m) (a b : Fin 4) (hab : a ≠ b) :
    m.eval (leftTail a b ++ [(a,true)]) = m.eval (leftTail b a ++ [(b,true)]) := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (hab rfl)
    | exact h.braid _ (by decide)
    | exact (h.braid _ (by decide)).symm
    | exact h.eqVU
    | exact h.eqVU.symm
    | exact h.eqTV
    | exact h.eqTV.symm
    | exact h.eqTV.symm.trans h.eqVU
    | exact h.eqVU.symm.trans h.eqTV

private def replacement (right : Bool) (a b : Fin 4) : Word :=
  if a = b then []
  else if right then rightTail a b ++ inverseWord (rightTail b a)
  else inverseWord (leftTail a b) ++ leftTail b a

private theorem replacement_sound (h : Presented m) (right : Bool) (a b : Fin 4) :
    m.eval [(a,!right),(b,right)] = m.eval (replacement right a b) := by
  by_cases he : a = b
  · subst b
    rw [replacement, if_pos rfl]
    change m.mul (m.letter (a,!right)) (m.eval [(a,right)]) = m.one
    rw [m.eval_single]
    simpa only [Bool.not_not] using h.inv a (!right)
  · cases right
    · simpa only [replacement, if_neg he] using exchangeLeft h a b _ _ (leftTail_eq h a b he)
    · simpa only [replacement, if_neg he] using exchangeRight h a b _ _ (rightTail_eq h a b he)

private def reverseStep (right : Bool) : Word → Option Word
  | a :: b :: w =>
    if a.2 = !right ∧ b.2 = right then some (replacement right a.1 b.1 ++ w)
    else (reverseStep right (b :: w)).map (a :: ·)
  | _ => none

private theorem reverseStep_sound (h : Presented m) (right : Bool) (w : Word) :
    ∀ w', reverseStep right w = some w' → m.eval w = m.eval w' := by
  induction w with
  | nil => simp [reverseStep]
  | cons a w ih =>
    cases w with
    | nil => simp [reverseStep]
    | cons b w =>
      intro w' hs
      rw [reverseStep] at hs
      split at hs
      · obtain ⟨ha, hb⟩ := ‹a.2 = !right ∧ b.2 = right›
        obtain ⟨a, sa⟩ := a
        obtain ⟨b, sb⟩ := b
        change sa = !right at ha
        change sb = right at hb
        subst sa
        subst sb
        cases hs
        change m.eval ([(a,!right),(b,right)] ++ w) =
          m.eval (replacement right a b ++ w)
        rw [m.eval_append, m.eval_append, replacement_sound h]
      · cases hx : reverseStep right (b :: w) with
        | none => simp [hx] at hs
        | some tail =>
          rw [hx] at hs
          have he : a :: tail = w' := Option.some.inj hs
          subst w'
          change m.mul (m.letter a) (m.eval (b :: w)) = m.mul (m.letter a) (m.eval tail)
          rw [ih tail hx]

private def reversePass (right : Bool) : Nat → Word → Word
  | 0, w => w
  | n+1, w =>
    match reverseStep right w with
    | none => w
    | some w' => reversePass right n w'

private theorem reversePass_sound (h : Presented m) (right : Bool) (fuel : Nat) (w : Word) :
    m.eval (reversePass right fuel w) = m.eval w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [reversePass]
    split
    · rfl
    · rename_i w' he
      exact (ih w').trans (reverseStep_sound h right w w' he).symm

/-- Right reversing, then left reversing. Fuel only bounds the search.
    A timeout or an irreducible nonempty word supplies no equality. -/
def reversalCloses (left right : Word) : Prop :=
  reversePass false 256 (reversePass true 256 (inverseWord left ++ right)) = []

instance (left right : Word) : Decidable (reversalCloses left right) :=
  inferInstanceAs (Decidable (_ = ([] : Word)))

theorem Presented.eq_of_reversal (h : Presented m) {left right : Word}
    (closed : reversalCloses left right) : m.eval left = m.eval right := by
  have eq := congrArg m.eval closed
  rw [reversePass_sound h, reversePass_sound h, m.eval_append] at eq
  exact m.cancelLeft (h.eval_mul_inverse left) ((h.inverse_mul_eval left).trans eq.symm)

end Marin
