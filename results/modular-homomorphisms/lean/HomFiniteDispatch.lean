import HomCommonInput

namespace HomHardness.CommonInput.FiniteDispatch

inductive State {k : ℕ} (ms : Fin k → Machine)
  | tag (seen : Fin (k+1))
  | run (i : Fin k) (pc : Fin ((ms i).states+1))
  | fail
  deriving DecidableEq, Fintype

abbrev Tape {k : ℕ} (ms : Fin k → Machine) := Option ((i : Fin k) × Fin (ms i).tapes)

def tape {k : ℕ} (ms : Fin k → Machine) (i : Fin k)
    (j : Fin ((ms i).tapes+1)) : Tape ms :=
  if h : j.val=0 then none else some ⟨i,⟨j.val-1,by omega⟩⟩

theorem tape_injective {k : ℕ} (ms : Fin k → Machine) (i : Fin k) :
    Function.Injective (tape ms i) := by
  intro a b hab
  by_cases ha : a.val=0 <;> by_cases hb : b.val=0
  · exact Fin.ext (ha.trans hb.symm)
  · simp [tape,ha,hb] at hab
  · simp [tape,ha,hb] at hab
  · have hv : a.val-1=b.val-1 := by
      simpa only [tape,ha,hb,↓reduceDIte,Option.some.injEq,Sigma.mk.inj_iff,
        heq_eq_eq,Fin.mk.injEq,true_and] using hab
    apply Fin.ext
    omega

theorem update_project {k : ℕ} (ms : Fin k → Machine) (i : Fin k)
    (t : Tape ms → Word) (j : Fin ((ms i).tapes+1)) (w : Word) :
    (Function.update t (tape ms i j) w) ∘ tape ms i =
      Function.update (t ∘ tape ms i) j w := by
  funext l
  by_cases h : l=j
  · subst l; simp
  · have hn : tape ms i l≠tape ms i j := fun he => h (tape_injective ms i he)
    simp [Function.comp_def,h,hn]

def start {k : ℕ} (ms : Fin k → Machine) (i : Fin k) : State ms := .run i 0

def program {k : ℕ} (ms : Fin k → Machine) : Program (State ms) (Tape ms)
  | .tag c => .pop none .fail
      (if h : c.val<k then start ms ⟨c.val,h⟩ else .fail)
      (if h : c.val<k then .tag ⟨c.val+1,by omega⟩ else .fail)
  | .run i q => ((ms i).program q).map (.run i) (tape ms i)
  | .fail => .halt none

theorem run_branch {k : ℕ} (ms : Fin k → Machine) (o : Word → Option ℕ)
    (i : Fin k) (f : ℕ) (q : Fin ((ms i).states+1)) (t : Tape ms → Word) :
    (program ms).run o f (.run i q) t =
      (ms i).run o f q (t ∘ tape ms i) := by
  induction f generalizing q t with
  | zero => rfl
  | succ f ih =>
    rw [Program.run,program,Machine.run]
    cases hp : (ms i).program q with
    | halt j => simp [Instruction.map]
    | push j b q =>
      simp only [Instruction.map]
      rw [ih,update_project]
      rfl
    | pop j qe qz qo =>
      simp only [Instruction.map,Function.comp_apply]
      cases ht : t (tape ms i j) with
      | nil => simpa only [ht] using ih qe t
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [ih,update_project]
    | ask j q =>
      simp only [Instruction.map,Function.comp_apply]
      cases ho : o (t (tape ms i j)) with
      | none => rfl
      | some n =>
        change (program ms).run o f (.run i q) (Function.update t (tape ms i j) (unary n)) =
          (ms i).run o f q (Function.update (t ∘ tape ms i) j (unary n))
        rw [ih,update_project]

theorem tag_run {k : ℕ} (ms : Fin k → Machine) (o : Word → Option ℕ)
    (r c : ℕ) (hcr : c+r<k) (w : Word) (t : Tape ms → Word)
    (ht : t none=unary r++w) (f : ℕ) (out : Word)
    (hcont : (program ms).run o f (start ms ⟨c+r,hcr⟩)
      (Function.update t none w)=some out) :
    (program ms).run o (r+1+f) (.tag ⟨c,by omega⟩) t=some out := by
  induction r generalizing c t with
  | zero =>
    rw [show 0+1+f=f+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_zero,List.nil_append,List.singleton_append,
      Bool.false_eq_true,↓reduceIte]
    rw [dif_pos (by omega)]
    simpa only [Nat.add_zero] using hcont
  | succ r ih =>
    rw [show r+1+1+f=(r+1+f)+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_succ,List.cons_append,↓reduceIte]
    rw [dif_pos (by omega)]
    apply ih (c+1) (by omega) (Function.update t none (unary r++w)) (by simp)
    have hc : c+1+r=c+(r+1) := by omega
    simpa only [Function.update_idem,hc] using hcont

noncomputable def machine {k : ℕ} (ms : Fin k → Machine) : Machine :=
  (program ms).lower (.tag 0) none

/-- Tag removal costs i+1 literal pops. Every branch transition then costs
exactly one dispatcher transition; tapes may have different cardinalities. -/
theorem machine_execute {k : ℕ} (ms : Fin k → Machine) (o : Word → Option ℕ)
    (i : Fin k) (f : ℕ) (w out : Word)
    (h : (ms i).execute o f w=some out) :
    (machine ms).execute o (i.val+1+f) (query i.val w)=some out := by
  let t : Tape ms → Word := Function.update (fun _ => []) none (query i.val w)
  let u := Function.update t none w
  have hp : u ∘ tape ms i=Function.update (fun _ => []) 0 w := by
    funext j
    by_cases hj : j=0
    · subst j; simp [u,t,tape]
    · have hn : j.val≠0 := by intro he; exact hj (Fin.ext he)
      simp [u,t,tape,hn,Function.comp_def,Function.update_of_ne,hj]
  have hb : (program ms).run o f (.run i 0) u=some out := by
    rw [run_branch,hp]
    exact h
  have hr := tag_run ms o i.val 0 (by omega) w t (by simp [t,query])
    f out (by change (program ms).run o f (start ms i) u=some out at hb; simpa only [u,Nat.zero_add,Fin.eta] using hb)
  have ht : t ∘ (indexAtZero (none : Tape ms)).symm =
      Function.update (fun _ => []) 0 (query i.val w) := by
    dsimp only [t]
    rw [← update_relabel]
    simp [Function.comp_def]
  have hl := (program ms).lower_run (.tag 0) (none : Tape ms) o
    (i.val+1+f) (.tag 0) t
  rw [indexAtZero_apply,ht] at hl
  exact hl.trans hr

end HomHardness.CommonInput.FiniteDispatch


namespace HomHardness.CommonInput

open scoped BigOperators

/-- Finite heterogeneous dispatcher, with oracle validity explicit so the
empty index family is sound too. No assumption on any source encoding. -/
theorem polyTuringLe_taggedFamily (A : CountingProblem) (B : Fin k → CountingProblem)
    (hA : GivesAnswers A (standardOracle A))
    (h : ∀ i,PolyTuringLe (B i) A) :
    PolyTuringLe (taggedFamily B) A := by
  classical
  choose ms cs ds hms using fun i => (h i).2
  refine ⟨hA,FiniteDispatch.machine ms,k+1+∑ i,cs i,∑ i,ds i,?_⟩
  intro x
  let w := (B x.1).encode x.2
  let z := query x.1.val w
  let f := cs x.1*(1+w.length)^ds x.1
  let C := k+1+∑ i,cs i
  let D := ∑ i,ds i
  have hr : (FiniteDispatch.machine ms).execute (standardOracle A)
      (x.1.val+1+f) z=some (unary ((B x.1).value x.2)) :=
    FiniteDispatch.machine_execute ms _ x.1 f w _ (hms x.1 x.2)
  have hc : cs x.1≤∑ i,cs i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hd : ds x.1≤D :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hz : 1+w.length≤1+z.length := by simp [z,query,unary]; omega
  have hp : (1+w.length)^ds x.1≤(1+z.length)^D :=
    (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right (by omega) hd)
  have hone : 1≤(1+z.length)^D := Nat.one_le_pow _ _ (by omega)
  have htag : x.1.val+1≤(k+1)*(1+z.length)^D := by
    calc
      x.1.val+1≤k+1 := by have := x.1.isLt; omega
      _=(k+1)*1 := by omega
      _≤(k+1)*(1+z.length)^D := Nat.mul_le_mul_left _ hone
  have hb : x.1.val+1+f≤C*(1+z.length)^D := by
    have hm := Nat.mul_le_mul hc hp
    dsimp only [f,C]
    simpa only [Nat.add_mul] using Nat.add_le_add htag hm
  have hpad := (FiniteDispatch.machine ms).execute_mono (standardOracle A)
    (x.1.val+1+f) (C*(1+z.length)^D-(x.1.val+1+f)) z _ hr
  rw [Nat.add_sub_of_le hb] at hpad
  exact hpad

/-- In a nonempty family, any coordinate already supplies target validity. -/
theorem polyTuringLe_taggedFamily_of_pos (A : CountingProblem)
    (B : Fin k → CountingProblem) (hk : 0<k) (h : ∀ i,PolyTuringLe (B i) A) :
    PolyTuringLe (taggedFamily B) A :=
  polyTuringLe_taggedFamily A B (h ⟨0,hk⟩).1 h

/-- Standard application: injective ordinary target codes discharge validity,
including when there are no coordinates. -/
theorem polyTuringLe_taggedFamily_of_injective (A : CountingProblem)
    (B : Fin k → CountingProblem) (hA : Function.Injective A.encode)
    (h : ∀ i,PolyTuringLe (B i) A) :
    PolyTuringLe (taggedFamily B) A :=
  polyTuringLe_taggedFamily A B (givesAnswers_of_injective A hA) h

/-- At the empty family the target-oracle conjunct is exactly what remains. -/
theorem polyTuringLe_taggedFamily_empty_iff (A : CountingProblem)
    (B : Fin 0 → CountingProblem) :
    PolyTuringLe (taggedFamily B) A ↔ GivesAnswers A (standardOracle A) := by
  constructor
  · exact And.left
  · intro hA
    exact polyTuringLe_taggedFamily A B hA (fun i => Fin.elim0 i)

def ambiguousTarget : CountingProblem :=
  ⟨Bool,fun _ => [],fun b => if b then 1 else 0⟩

theorem ambiguousTarget_no_oracle :
    ¬GivesAnswers ambiguousTarget (standardOracle ambiguousTarget) := by
  intro h
  have h0 : standardOracle ambiguousTarget []=some 0 :=
    (h [] 0).mpr ⟨false,rfl,rfl⟩
  have h1 : standardOracle ambiguousTarget []=some 1 :=
    (h [] 1).mpr ⟨true,rfl,rfl⟩
  rw [h0] at h1
  cases h1

/-- The completely unconditional empty-family dispatch statement is false
in this model; it would discard genuine target-oracle validity. -/
theorem empty_dispatch_obstruction :
    ¬PolyTuringLe (taggedFamily (fun i : Fin 0 => Fin.elim0 i)) ambiguousTarget := by
  intro h
  exact ambiguousTarget_no_oracle h.1

end HomHardness.CommonInput

#print axioms HomHardness.CommonInput.polyTuringLe_taggedFamily

#print axioms HomHardness.CommonInput.polyTuringLe_taggedFamily_empty_iff
