import HomFiniteControl

namespace HomHardness

/-- A pop loop really clears a tape, at one step per bit plus its empty test. -/
theorem Program.clear_run [DecidableEq T] (P : Program S T)
    (o : Word → Option ℕ) (clear done : S) (src : T)
    (hp : P clear = .pop src done clear clear)
    (w : Word) (t : T → Word) (hw : t src = w)
    (f : ℕ) (out : Word)
    (hcont : P.run o f done (Function.update t src []) = some out) :
    P.run o (w.length + 1 + f) clear t = some out := by
  induction w generalizing t with
  | nil =>
    have ht : Function.update t src [] = t := by
      rw [← hw]
      exact Function.update_eq_self _ _
    simpa [Program.run, hp, hw, ht, Nat.add_comm] using hcont
  | cons b bs ih =>
    have hi := ih (Function.update t src bs) (by simp) (by simpa using hcont)
    have he : (b :: bs).length + 1 + f = (bs.length + 1 + f) + 1 := by simp; omega
    rw [he, Program.run, hp]
    dsimp only
    rw [hw]
    cases b <;> simpa using hi

/-- A pop/push loop transfers a word in reverse, with exact 2*length+1 cost. -/
theorem Program.move_run [DecidableEq T] (P : Program S T)
    (o : Word → Option ℕ) (move zero one done : S) (src dst : T)
    (hne : src ≠ dst)
    (hm : P move = .pop src done zero one)
    (hz : P zero = .push dst false move)
    (ho : P one = .push dst true move)
    (w : Word) (t : T → Word) (hw : t src = w)
    (f : ℕ) (out : Word)
    (hcont : P.run o f done
      (Function.update (Function.update t src []) dst (w.reverse ++ t dst)) = some out) :
    P.run o (2 * w.length + 1 + f) move t = some out := by
  induction w generalizing t with
  | nil =>
    have ht : Function.update (Function.update t src []) dst (t dst) = t := by
      have hs : Function.update t src [] = t := by
        rw [← hw]
        exact Function.update_eq_self _ _
      rw [hs]
      exact Function.update_eq_self _ _
    rw [show 2 * [].length + 1 + f = f + 1 by simp; omega, Program.run, hm]
    dsimp only
    rw [hw]
    dsimp only
    simpa only [List.reverse_nil, List.nil_append, ht] using hcont
  | cons b bs ih =>
    let t' := Function.update (Function.update t src bs) dst (b :: t dst)
    have hs : t' src = bs := by simp [t', Function.update_of_ne hne]
    have hd : t' dst = b :: t dst := by simp [t']
    have heq : Function.update (Function.update t' src []) dst (bs.reverse ++ t' dst) =
        Function.update (Function.update t src []) dst ((b :: bs).reverse ++ t dst) := by
      funext k
      by_cases hk : k = dst
      · subst k; simp [hd, List.reverse_cons, List.append_assoc]
      · by_cases hk' : k = src
        · subst k; simp [Function.update_of_ne hk]
        · simp [Function.update_of_ne hk, Function.update_of_ne hk', t']
    have hi := ih t' hs (by simpa only [heq] using hcont)
    have he : 2 * (b :: bs).length + 1 + f = (2 * bs.length + 1 + f) + 1 + 1 := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    rw [he, Program.run, hm]
    dsimp only
    rw [hw]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [Program.run, hz]
      simpa [t', Function.update_of_ne hne.symm] using hi
    · simp only [if_true]
      rw [Program.run, ho]
      simpa [t', Function.update_of_ne hne.symm] using hi

end HomHardness

#print axioms HomHardness.Program.clear_run
#print axioms HomHardness.Program.move_run
