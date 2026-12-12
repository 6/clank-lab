import HuovaSaarelaCounting.Euler
import HuovaSaarelaCounting.Probability
import Mathlib.Data.ZMod.Basic

namespace HuovaSaarela.ResidueWalk

open scoped BigOperators

abbrev Vertex (h q : ℕ) := Fin h → Fin q
abbrev FreeEdge (h q : ℕ) [NeZero q] := {e : Edge (Fin q) h // e (Fin.last h) ≠ 0}
abbrev Counters (h q p : ℕ) [NeZero q] := FreeEdge h q → ZMod p
abbrev State (h q p : ℕ) [NeZero q] := Vertex h q × Counters h q p

variable {h q p : ℕ} [NeZero q] [NeZero p]

noncomputable def increment (e : Edge (Fin q) h) : Counters h q p :=
  fun f => if f.val = e then 1 else 0

noncomputable def step (z : State h q p) (a : Fin q) : State h q p :=
  let e := Fin.snoc z.1 a
  (Fin.tail e, z.2 + increment e)

omit [NeZero p] in
@[simp] theorem increment_zero (v : Vertex h q) :
    (increment (p := p) (Fin.snoc v 0)) = 0 := by
  funext f
  have hn : f.val ≠ Fin.snoc v 0 := by
    intro he
    exact f.property (by rw [he, Fin.snoc_last])
  simp [increment, hn]

/-- Remembering the displaced letter makes a letter transition a permutation
on state-letter pairs. -/
noncomputable def route : State h q p × Fin q ≃ State h q p × Fin q where
  toFun z := (step z.1 z.2, (Fin.snoc z.1.1 z.2 : Edge (Fin q) h) 0)
  invFun z :=
    let e := Fin.cons z.2 z.1.1
    ((Fin.init e, z.1.2 - increment e), e (Fin.last h))
  left_inv := by
    rintro ⟨⟨v, r⟩, a⟩
    simp [step, Fin.cons_self_tail, Fin.init_snoc, Fin.snoc_last]
  right_inv := by
    rintro ⟨⟨v, r⟩, a⟩
    simp [step, Fin.snoc_init_self]

omit [NeZero q] in
theorem ofFn_snoc (v : Vertex h q) (a : Fin q) :
    List.ofFn (Fin.snoc v a : Edge (Fin q) h) = List.ofFn v ++ [a] := by
  have he : (Fin.append v (fun _ : Fin 1 => a)) = (Fin.snoc v a : Edge (Fin q) h) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, show Fin.last h = Fin.natAdd h (0 : Fin 1) from rfl, Fin.append_right]
    · rw [Fin.snoc_castSucc, show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]
  rw [← he, List.ofFn_fin_append]
  rfl

omit [NeZero q] in
theorem ofFn_tail_snoc (v : Vertex h q) (a : Fin q) :
    List.ofFn (Fin.tail (Fin.snoc v a : Edge (Fin q) h)) = suffix h (List.ofFn v ++ [a]) := by
  rw [← ofFn_snoc, suffix_ofFn_succ, edgeEnd, List.ofFn_succ]
  rfl

omit [NeZero q] in
theorem suffix_append_suffix (v l : List (Fin q)) (a : Fin q) :
    suffix h (suffix h (v ++ l) ++ [a]) = suffix h (v ++ l ++ [a]) := by
  cases h with
  | zero => simp [suffix]
  | succ h => simp [suffix, List.reverse_append, List.take_take]

omit [NeZero p] in
/-- The counters track the actual occurrences which end in the appended part. -/
theorem run_literal (v : Vertex h q) (r : Counters h q p) (l : List (Fin q)) :
    List.ofFn (run step (v, r) l).1 = suffix h (List.ofFn v ++ l) ∧
    ∀ f : FreeEdge h q, (run step (v, r) l).2 f =
      r f + (edgeCount (List.ofFn v ++ l) f.val : ZMod p) := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    have hz (e : Edge (Fin q) h) : edgeCount (List.ofFn v) e = 0 :=
      factorCount_eq_zero_of_lt (by simp)
    simp [run, suffix_eq_self, hz]
  | append_singleton l a ih =>
    rw [← List.append_assoc]
    let z := run step (v, r) l
    have hrun : run step (v, r) (l ++ [a]) = step z a := by simp [run, z]
    rw [hrun]
    have hz := ih.1
    change List.ofFn z.1 = _ at hz
    refine ⟨?_, ?_⟩
    · rw [step, ofFn_tail_snoc, hz, suffix_append_suffix]
    · intro f
      change (run step (v, r) l).2 f + increment (Fin.snoc z.1 a) f = _
      rw [ih.2 f]
      have he : List.ofFn (Fin.snoc z.1 a) = suffix (h + 1) (List.ofFn v ++ l ++ [a]) := by
        rw [ofFn_snoc, hz, suffix_succ_append]
      change r f + (factorCount (List.ofFn f.val) (List.ofFn v ++ l) : ZMod p) +
        increment (Fin.snoc z.1 a) f = r f + (factorCount (List.ofFn f.val)
          (List.ofFn v ++ l ++ [a]) : ZMod p)
      rw [ factorCount_append_singleton _ _ _ (by simp),
        List.length_ofFn, Nat.cast_add]
      simp only [increment, ← he, List.ofFn_inj]
      by_cases hfe : f.val = Fin.snoc z.1 a
      · simp only [hfe, ite_true, Nat.cast_one, add_assoc]
      · have hef : Fin.snoc z.1 a ≠ f.val := Ne.symm hfe
        simp only [hfe, hef, ite_false, Nat.cast_zero, add_zero]

omit [NeZero p] in
theorem run_translate (v : Vertex h q) (x y : Counters h q p) (l : List (Fin q)) :
    run step (v, x + y) l = ((run step (v, y) l).1, x + (run step (v, y) l).2) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    simp [step, add_assoc]

def root : Vertex h q := fun _ => 0

theorem root_word : List.ofFn (root (h := h) (q := q)) = List.replicate h 0 := by
  exact List.ofFn_const _ _

omit [NeZero p] in
theorem run_reset (v : Vertex h q) (r : Counters h q p) :
    run step (v, r) (List.replicate h 0) = (root, r) := by
  have hfirst := (run_literal v r (List.replicate h 0)).1
  rw [suffix_append_of_le _ (by simp), suffix_eq_self (by simp)] at hfirst
  apply Prod.ext (List.ofFn_inj.mp (hfirst.trans root_word.symm))
  have hsecond (n : ℕ) (z : State h q p) :
      (run step z (List.replicate n 0)).2 = z.2 := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (run step (step z 0) (List.replicate n 0)).2 = z.2
      rw [ih]
      simp [step]
  exact hsecond h (v, r)


omit [NeZero p] in
theorem run_append_word (z : State h q p) (u v : List (Fin q)) :
    run step z (u ++ v) = run step (run step z u) v := List.foldl_append

omit [NeZero p] in
theorem run_address (v : Vertex h q) (x : Counters h q p) :
    run step (root, x) (List.ofFn v) =
      (v, x + (run step (root, 0) (List.ofFn v)).2) := by
  rw [← add_zero x, run_translate]
  simp only [add_zero]
  have hv := (run_literal (h := h) (p := p) root 0 (List.ofFn v)).1
  rw [suffix_append_of_le _ (by simp), suffix_eq_self (by simp)] at hv
  rw [List.ofFn_inj.mp hv]

noncomputable def offset (e : FreeEdge h q) : Counters h q p :=
  (run step (root, 0) (List.ofFn (Fin.init e.val))).2

def marker (e : FreeEdge h q) (a : Fin q) : List (Fin q) :=
  List.ofFn (Fin.init e.val) ++ [a] ++ List.replicate h 0

@[simp] theorem length_marker (e : FreeEdge h q) (a : Fin q) :
    (marker e a).length = 2 * h + 1 := by simp [marker]; omega

omit [NeZero p] in
theorem run_marker (e : FreeEdge h q) (a : Fin q) (x : Counters h q p) :
    run step (root, x) (marker e a) = (root, x + (offset e + increment (Fin.snoc (Fin.init e.val) a))) := by
  rw [marker, run_append_word, run_append_word, run_address]
  change run step (step (Fin.init e.val, x + offset e) a) (List.replicate h 0) = _
  cases hs : step (Fin.init e.val, x + offset e) a with
  | mk v r =>
    rw [run_reset]
    have hr : r = (x + offset e) + increment (Fin.snoc (Fin.init e.val) a) :=
      (congrArg Prod.snd hs).symm
    rw [hr, add_assoc]

omit [NeZero p] in
theorem run_marker_copies (e : FreeEdge h q) (a : Fin q) (n : ℕ) (x : Counters h q p) :
    run step (root, x) (wordPower n (marker e a)) =
      (root, x + n • (offset e + increment (Fin.snoc (Fin.init e.val) a))) := by
  induction n generalizing x with
  | zero => simp [wordPower, run]
  | succ n ih =>
    rw [wordPower_succ, run_append_word, run_marker, ih, succ_nsmul]
    congr 1
    abel

/-- The active and inactive blocks have equal length. Repeating a total of
`p` blocks cancels all offset counts in `ZMod p`. -/
def generator (e : FreeEdge h q) (y : ZMod p) : List (Fin q) :=
  wordPower y.val (marker e (e.val (Fin.last h))) ++ wordPower (p - y.val) (marker e 0)

@[simp] theorem length_generator (e : FreeEdge h q) (y : ZMod p) :
    (generator e y).length = p * (2 * h + 1) := by
  simp only [generator, List.length_append, length_wordPower, length_marker, ← Nat.add_mul]
  rw [Nat.add_sub_of_le (ZMod.val_lt y).le]

theorem run_generator (e : FreeEdge h q) (y : ZMod p) (x : Counters h q p) :
    run step (root, x) (generator e y) = (root, x + y • (increment e.val : Counters h q p)) := by
  rw [generator, run_append_word, run_marker_copies, run_marker_copies, Fin.snoc_init_self,
    increment_zero, add_zero]
  congr 1
  simp only [nsmul_add, add_assoc]
  have hz : y.val • (offset e : Counters h q p) + (p - y.val) • offset e = 0 := by
    rw [← add_nsmul, Nat.add_sub_of_le (ZMod.val_lt y).le]
    funext f
    simp [nsmul_eq_mul]
  have hy : y.val • (increment e.val : Counters h q p) = y • increment e.val := by
    funext f
    simp [nsmul_eq_mul, smul_eq_mul]
  rw [← hy]
  calc
    _ = (y.val • offset e + (p - y.val) • offset e) +
        (x + y.val • (increment e.val : Counters h q p)) := by abel
    _ = _ := by rw [hz, zero_add]

def program (l : List (FreeEdge h q)) (y : Counters h q p) : List (Fin q) :=
  l.flatMap (fun e => generator e (y e))

theorem length_program (l : List (FreeEdge h q)) (y : Counters h q p) :
    (program l y).length = l.length * (p * (2 * h + 1)) := by
  induction l with
  | nil => simp [program]
  | cons e l ih =>
    change (generator e (y e) ++ program l y).length = _
    rw [List.length_append, length_generator, ih, List.length_cons]
    rw [Nat.succ_mul l.length]
    ac_rfl

theorem run_program (l : List (FreeEdge h q)) (y x : Counters h q p) :
    run step (root, x) (program l y) =
      (root, x + (l.map (fun e => y e • (increment e.val : Counters h q p))).sum) := by
  induction l generalizing x with
  | nil => simp [program, run]
  | cons e l ih =>
    rw [show program (e :: l) y = generator e (y e) ++ program l y from rfl,
      run_append_word, run_generator, ih, List.map_cons, List.sum_cons, add_assoc]

omit [NeZero p] in
theorem sum_increments (y : Counters h q p) :
    (∑ e : FreeEdge h q, y e • (increment e.val : Counters h q p)) = y := by
  classical
  funext f
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single f]
  · simp [increment]
  · intro e _ he
    have hf : f.val ≠ e.val := fun h => Ne.symm he (Subtype.ext h)
    simp [increment, hf]
  · simp

/-- One common word length suffices to go between any two states. -/
theorem uniform_reach :
    ∃ N > 0, ∀ i j : State h q p, ∃ w : List (Fin q), w.length = N ∧ run step i w = j := by
  classical
  let l := (Finset.univ : Finset (FreeEdge h q)).toList
  refine ⟨h + l.length * (p * (2 * h + 1)) + 1 + h, by omega, ?_⟩
  rintro ⟨u, x⟩ ⟨v, y⟩
  let tailOffset := (run step (root, (0 : Counters h q p)) (List.ofFn v)).2
  let t := y - tailOffset - x
  refine ⟨List.replicate h 0 ++ program l t ++ [0] ++ List.ofFn v, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, length_program,
      List.length_singleton, List.length_ofFn]
  · have hsum : (l.map (fun e => t e • (increment e.val : Counters h q p))).sum = t := by
      rw [Finset.sum_map_toList]
      exact sum_increments t
    have hloop : step (root, x + t) 0 = (root, x + t) := by
      have hs : (Fin.snoc (root (h := h) (q := q)) 0 : Edge (Fin q) h) = root := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [root]
        · simp [root]
      change (Fin.tail (Fin.snoc (root : Vertex h q) 0 : Edge (Fin q) h),
        (x + t) + increment (Fin.snoc (root : Vertex h q) 0 : Edge (Fin q) h)) = _
      rw [increment_zero, add_zero, hs]
      rfl
    simp only [run_append_word, run_reset, run_program, hsum]
    change run step (step (root, x + t) 0) (List.ofFn v) = (v, y)
    rw [hloop, run_address]
    congr 1
    change x + (y - tailOffset - x) + tailOffset = y
    abel

end HuovaSaarela.ResidueWalk
