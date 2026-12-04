import HomTapeMacros

namespace HomHardness

/-- Consume exactly one unary prefix. The delimiter is consumed, the arbitrary
suffix survives verbatim, and n true bits are prepended to the separate tally. -/
theorem Program.parseUnary_run [DecidableEq T] (P : Program S T)
    (o : Word → Option ℕ) (scan emit done fail : S) (src tally : T)
    (hne : src ≠ tally)
    (hs : P scan = .pop src fail done emit)
    (he : P emit = .push tally true scan)
    (n : ℕ) (suffix : Word) (t : T → Word) (hw : t src = unary n ++ suffix)
    (f : ℕ) (out : Word)
    (hcont : P.run o f done (Function.update (Function.update t src suffix)
      tally (List.replicate n true ++ t tally)) = some out) :
    P.run o (2*n+1+f) scan t = some out := by
  induction n generalizing t with
  | zero =>
    have hu : Function.update (Function.update t src suffix) tally (t tally) =
        Function.update t src suffix := by
      apply Function.update_eq_self_iff.mpr
      simp [Function.update_of_ne hne.symm]
    rw [show 2*0+1+f=f+1 by omega, Program.run, hs]
    simp only [unary, List.replicate_zero, List.nil_append, List.singleton_append] at hw
    dsimp only
    rw [hw]
    simpa only [Bool.false_eq_true, if_false, List.replicate_zero, List.nil_append, hu] using hcont
  | succ n ih =>
    let t' := Function.update (Function.update t src (unary n ++ suffix)) tally (true :: t tally)
    have hsrc : t' src = unary n ++ suffix := by simp [t', Function.update_of_ne hne]
    have htally : t' tally = true :: t tally := by simp [t']
    have hfinal : Function.update (Function.update t' src suffix) tally
        (List.replicate n true ++ t' tally) =
        Function.update (Function.update t src suffix) tally
          (List.replicate (n+1) true ++ t tally) := by
      funext k
      by_cases hk : k = tally
      · subst k
        simp only [Function.update_self, htally]
        rw [List.replicate_succ', List.append_assoc]
        rfl
      · by_cases hk' : k = src
        · subst k; simp [Function.update_of_ne hk]
        · simp [Function.update_of_ne hk, Function.update_of_ne hk', t']
    have hi := ih t' hsrc (by simpa only [hfinal] using hcont)
    rw [show 2*(n+1)+1+f=(2*n+1+f)+1+1 by omega, Program.run, hs]
    have hword : t src = true :: (unary n ++ suffix) := by
      simpa [unary, List.replicate_succ, List.append_assoc] using hw
    dsimp only
    rw [hword]
    simp only [if_true]
    rw [Program.run, he]
    simpa [t', Function.update_of_ne hne.symm] using hi

/-- Drain a word while pushing each observed bit to two distinct destination tapes. -/
theorem Program.fork_run [DecidableEq T] (P : Program S T)
    (o : Word → Option ℕ) (scan zero one zero' one' done : S) (src left right : T)
    (hsl : src ≠ left) (hsr : src ≠ right) (hlr : left ≠ right)
    (hs : P scan = .pop src done zero one)
    (hz : P zero = .push left false zero') (ho : P one = .push left true one')
    (hz' : P zero' = .push right false scan) (ho' : P one' = .push right true scan)
    (w : Word) (t : T → Word) (hw : t src = w)
    (f : ℕ) (out : Word)
    (hcont : P.run o f done
      (Function.update (Function.update (Function.update t src []) left (w.reverse ++ t left))
        right (w.reverse ++ t right)) = some out) :
    P.run o (3*w.length+1+f) scan t = some out := by
  induction w generalizing t with
  | nil =>
    have ht : Function.update (Function.update (Function.update t src []) left (t left)) right (t right) = t := by
      funext k
      by_cases hk : k = right
      · subst k; simp
      · by_cases hk' : k = left
        · subst k; simp [Function.update_of_ne hk]
        · by_cases hk'' : k = src
          · subst k; simp [Function.update_of_ne hk, Function.update_of_ne hk', hw]
          · simp [Function.update_of_ne hk, Function.update_of_ne hk', Function.update_of_ne hk'']
    rw [show 3*[].length+1+f=f+1 by simp; omega, Program.run, hs]
    dsimp only
    rw [hw]
    simpa only [List.reverse_nil, List.nil_append, ht] using hcont
  | cons b bs ih =>
    let t' := Function.update (Function.update (Function.update t src bs) left (b :: t left)) right (b :: t right)
    have hsrc : t' src = bs := by simp [t', Function.update_of_ne hsl, Function.update_of_ne hsr]
    have hleft : t' left = b :: t left := by simp [t', Function.update_of_ne hlr]
    have hright : t' right = b :: t right := by simp [t']
    have ht : Function.update (Function.update (Function.update t' src []) left (bs.reverse ++ t' left))
        right (bs.reverse ++ t' right) =
        Function.update (Function.update (Function.update t src []) left ((b::bs).reverse ++ t left))
          right ((b::bs).reverse ++ t right) := by
      funext k
      by_cases hk : k = right
      · subst k; simp [hright, List.reverse_cons, List.append_assoc]
      · by_cases hk' : k = left
        · subst k; simp [Function.update_of_ne hk, hleft, List.reverse_cons, List.append_assoc]
        · by_cases hk'' : k = src
          · subst k; simp [Function.update_of_ne hk, Function.update_of_ne hk']
          · simp [Function.update_of_ne hk, Function.update_of_ne hk', Function.update_of_ne hk'', t']
    have hi := ih t' hsrc (by simpa only [ht] using hcont)
    rw [show 3*(b::bs).length+1+f=(3*bs.length+1+f)+1+1+1 by simp; omega, Program.run, hs]
    dsimp only
    rw [hw]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [Program.run, hz]
      dsimp only
      rw [Program.run, hz']
      simpa [t', Function.update_of_ne hsl.symm, Function.update_of_ne hsr.symm,
        Function.update_of_ne hlr.symm] using hi
    · simp only [if_true]
      rw [Program.run, ho]
      dsimp only
      rw [Program.run, ho']
      simpa [t', Function.update_of_ne hsl.symm, Function.update_of_ne hsr.symm,
        Function.update_of_ne hlr.symm] using hi

/-- Copy the entire input in its original order to dst, restoring input and the
initially empty scratch tape. Every other tape is untouched. -/
theorem Program.copyRestore_run [DecidableEq T] (P : Program S T)
    (o : Word → Option ℕ)
    (move mz mo fork fz fo fz' fo' done : S) (src scratch dst : T)
    (hss : src ≠ scratch) (hsd : src ≠ dst) (hsd' : scratch ≠ dst)
    (hm : P move = .pop src fork mz mo)
    (hmz : P mz = .push scratch false move) (hmo : P mo = .push scratch true move)
    (hf : P fork = .pop scratch done fz fo)
    (hfz : P fz = .push src false fz') (hfo : P fo = .push src true fo')
    (hfz' : P fz' = .push dst false fork) (hfo' : P fo' = .push dst true fork)
    (w : Word) (t : T → Word) (hw : t src = w) (htmp : t scratch = [])
    (f : ℕ) (out : Word)
    (hcont : P.run o f done (Function.update t dst (w ++ t dst)) = some out) :
    P.run o (5*w.length+2+f) move t = some out := by
  let t' := Function.update (Function.update t src []) scratch (w.reverse ++ t scratch)
  have htmp' : t' scratch = w.reverse := by simp [t', htmp]
  have ht : Function.update (Function.update (Function.update t' scratch []) src
      (w.reverse.reverse ++ t' src)) dst (w.reverse.reverse ++ t' dst) =
      Function.update t dst (w ++ t dst) := by
    funext k
    by_cases hk : k = dst
    · subst k
      simp [t', Function.update_of_ne hsd.symm, Function.update_of_ne hsd'.symm]
    · by_cases hk' : k = src
      · subst k
        simp [t', Function.update_of_ne hk, Function.update_of_ne hss, hw]
      · by_cases hk'' : k = scratch
        · subst k
          simp [Function.update_of_ne hk, Function.update_of_ne hk', htmp]
        · simp [t', Function.update_of_ne hk, Function.update_of_ne hk', Function.update_of_ne hk'']
  have hfork := P.fork_run o fork fz fo fz' fo' done scratch src dst
    hss.symm hsd' hsd hf hfz hfo hfz' hfo' w.reverse t' htmp' f out
    (by simpa only [ht] using hcont)
  have hmove := P.move_run o move mz mo fork src scratch hss hm hmz hmo w t hw
    (3*w.reverse.length+1+f) out hfork
  have hcost : 2*w.length+1+(3*w.reverse.length+1+f) = 5*w.length+2+f := by
    rw [List.length_reverse]
    omega
  rw [← hcost]
  exact hmove

/-- Four literal finite control states, including a separate malformed-input exit.
The successful parser uses only states 0,1,2. -/
def unaryProgram (output : Fin 2) : Program (Fin 4) (Fin 2) := fun q =>
  if q = 0 then .pop 0 3 2 1 else
  if q = 1 then .push 1 true 0 else .halt output

theorem unaryProgram_run (output : Fin 2) (o : Word → Option ℕ)
    (n : ℕ) (suffix : Word) (t : Fin 2 → Word) (hw : t 0 = unary n ++ suffix) :
    (unaryProgram output).run o (2*n+2) 0 t =
      some ((Function.update (Function.update t 0 suffix) 1
        (List.replicate n true ++ t 1)) output) := by
  have h := (unaryProgram output).parseUnary_run o 0 1 2 3 0 1 (by decide)
    (by simp [unaryProgram]) (by simp [unaryProgram]) n suffix t hw 1
    ((Function.update (Function.update t 0 suffix) 1
      (List.replicate n true ++ t 1)) output)
    (by simp [Program.run, unaryProgram])
  simpa only [Nat.add_assoc] using h

/-- A literal Machine realization, using the already verified finite-control
lowering. The exact final configuration is exposed by the continuation API above. -/
noncomputable def unaryMachine (output : Fin 2) : Machine :=
  (unaryProgram output).lower 0 0

theorem unaryMachine_run (output : Fin 2) (o : Word → Option ℕ)
    (n : ℕ) (suffix : Word) (t : Fin 2 → Word) (hw : t 0 = unary n ++ suffix) :
    (unaryMachine output).run o (2*n+2) 0 (t ∘ (indexAtZero (0 : Fin 2)).symm) =
      some ((Function.update (Function.update t 0 suffix) 1
        (List.replicate n true ++ t 1)) output) := by
  have hl := (unaryProgram output).lower_run 0 0 o (2*n+2) 0 t
  rw [indexAtZero_apply] at hl
  exact hl.trans (unaryProgram_run output o n suffix t hw)

/-- Nine literal states: reverse into scratch, then copy back into input and dst. -/
def copyProgram (output : Fin 3) : Program (Fin 9) (Fin 3) := fun q =>
  match q.val with
  | 0 => .pop 0 3 1 2
  | 1 => .push 1 false 0
  | 2 => .push 1 true 0
  | 3 => .pop 1 8 4 5
  | 4 => .push 0 false 6
  | 5 => .push 0 true 7
  | 6 => .push 2 false 3
  | 7 => .push 2 true 3
  | _ => .halt output

theorem copyProgram_run (output : Fin 3) (o : Word → Option ℕ)
    (w : Word) (t : Fin 3 → Word) (hw : t 0 = w) (htmp : t 1 = []) :
    (copyProgram output).run o (5*w.length+3) 0 t =
      some ((Function.update t 2 (w ++ t 2)) output) := by
  have h := (copyProgram output).copyRestore_run o 0 1 2 3 4 5 6 7 8 0 1 2
    (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl w t hw htmp 1 ((Function.update t 2 (w ++ t 2)) output)
    (by simp [Program.run, copyProgram])
  simpa only [Nat.add_assoc] using h

noncomputable def copyMachine (output : Fin 3) : Machine :=
  (copyProgram output).lower 0 0

theorem copyMachine_run (output : Fin 3) (o : Word → Option ℕ)
    (w : Word) (t : Fin 3 → Word) (hw : t 0 = w) (htmp : t 1 = []) :
    (copyMachine output).run o (5*w.length+3) 0 (t ∘ (indexAtZero (0 : Fin 3)).symm) =
      some ((Function.update t 2 (w ++ t 2)) output) := by
  have hl := (copyProgram output).lower_run 0 0 o (5*w.length+3) 0 t
  rw [indexAtZero_apply] at hl
  exact hl.trans (copyProgram_run output o w t hw htmp)

/-- A four-state literal reverse-transfer machine. Existing destination contents
are preserved as the suffix, and the source is emptied. -/
def reverseProgram (output : Fin 2) : Program (Fin 4) (Fin 2) := fun q =>
  if q = 0 then .pop 0 3 1 2 else
  if q = 1 then .push 1 false 0 else
  if q = 2 then .push 1 true 0 else .halt output

theorem reverseProgram_run (output : Fin 2) (o : Word → Option ℕ)
    (w : Word) (t : Fin 2 → Word) (hw : t 0 = w) :
    (reverseProgram output).run o (2*w.length+2) 0 t =
      some ((Function.update (Function.update t 0 []) 1
        (w.reverse ++ t 1)) output) := by
  have h := (reverseProgram output).move_run o 0 1 2 3 0 1 (by decide)
    (by simp [reverseProgram]) (by simp [reverseProgram])
    (by simp [reverseProgram]) w t hw 1
    ((Function.update (Function.update t 0 []) 1 (w.reverse ++ t 1)) output)
    (by simp [Program.run, reverseProgram])
  simpa only [Nat.add_assoc] using h

noncomputable def reverseMachine (output : Fin 2) : Machine :=
  (reverseProgram output).lower 0 0

theorem reverseMachine_run (output : Fin 2) (o : Word → Option ℕ)
    (w : Word) (t : Fin 2 → Word) (hw : t 0 = w) :
    (reverseMachine output).run o (2*w.length+2) 0
      (t ∘ (indexAtZero (0 : Fin 2)).symm) =
      some ((Function.update (Function.update t 0 []) 1
        (w.reverse ++ t 1)) output) := by
  have hl := (reverseProgram output).lower_run 0 0 o (2*w.length+2) 0 t
  rw [indexAtZero_apply] at hl
  exact hl.trans (reverseProgram_run output o w t hw)

end HomHardness

#print axioms HomHardness.Program.parseUnary_run
#print axioms HomHardness.Program.fork_run

#print axioms HomHardness.Program.copyRestore_run
#print axioms HomHardness.unaryMachine_run
#print axioms HomHardness.copyMachine_run

#print axioms HomHardness.reverseMachine_run
