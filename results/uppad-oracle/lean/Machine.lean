import Universal

/-! Machines have arbitrary local computation between transitions. States
are natural numbers, including the work tapes and program counter. -/
namespace BlackBox
open Separation Separation.Batch Finset
open scoped Classical
noncomputable section

/-- Clocked evaluation of one output pointer on a supplied vertex.
State 0 is initial. Timeouts yield vertex zero. -/
abbrev Gate (w : ℕ) := Fin (w+1) → ℕ → Fin (w+1) ⊕ (Word × (Bool → ℕ))

variable {w k : ℕ}

def fire (P : Gate w) (O : Language) (v : Fin (w+1)) : ℕ → ℕ → Fin (w+1)
  | 0, _ => 0
  | t+1, s => match P v s with
    | .inl u => u
    | .inr (x,f) => fire P O v t (f (O x))

def unfoldGate (P : Gate w) (v : Fin (w+1)) : (t : ℕ) → ℕ → Bits Word (Fin (w+1)) t
  | 0, _ => .out 0
  | t+1, s => match P v s with
    | .inl u => .out u
    | .inr (x,f) => .ask x fun a => unfoldGate P v t (f a)

lemma gate_correct (P : Gate w) (O : Language) (v : Fin (w+1)) (t s) :
    (unfoldGate P v t s).run O = fire P O v t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [unfoldGate,fire]
    split
    · rfl
    · exact ih _

inductive Action (α : Type)
  | stop (v : Option α)
  | ask (x : Word) (f : Bool → ℕ)
  | call {w : ℕ} (P S : Gate w) (f : Fin (w+1) → ℕ)

variable {α : Type}

/-- The promise is checked at the point of call. Syntax errors can halt
with none. The decoder runs in the same transition system. -/
def execute (M : ℕ → Action α) (O : Language) (t : ℕ) : ℕ → ℕ → Option α
  | 0, _ => none
  | r+1, s => match M s with
    | .stop v => v
    | .ask x f => execute M O t r (f (O x))
    | .call P S f =>
      let a := fun v => (fire P O v t 0,fire S O v t 0)
      if h : Valid a then execute M O t r (f h.2.2.choose) else none

def pad {u : ℕ} (a : Tree Word α u) : (t : ℕ) → Tree Word α (u+t)
  | 0 => a
  | t+1 => .ask [] fun _ => pad a t

lemma pad_correct {u : ℕ} (a : Tree Word α u) (t) (O : Language) :
    (pad a t).run O = a.run O := by
  induction t with
  | zero => rfl
  | succ t ih => exact (show (pad a t).run O = _ from ih)

def cost (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => cost t r + (t+t) + 1

lemma cost_eq (t r) : cost t r = r * (2*t+1) := by
  induction r with
  | zero => simp [cost]
  | succ r ih => rw [cost,ih]; ring

def compile (M : ℕ → Action α) (t : ℕ) :
    (r : ℕ) → ℕ → Tree Word α (cost t r)
  | 0, _ => .halt none
  | r+1, s => match M s with
    | .stop v => .halt v
    | .ask x f => .ask x fun a => pad (compile M t r (f a)) (t+t)
    | .call P S f => pad (.call (fun v => unfoldGate P v t 0)
        (fun v => unfoldGate S v t 0) (fun a => compile M t r (f a))) 1

theorem simulation (M : ℕ → Action α) (O : Language) (t r s : ℕ) :
    (compile M t r s).run O = execute M O t r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [compile,execute]
    cases M s with
    | stop => rfl
    | ask => simp only [Tree.run,pad_correct,ih]
    | call P S f =>
      simp only [cost, pad, Tree.run, ih]
      have he : ptr (fun v => unfoldGate P v t 0) (fun v => unfoldGate S v t 0) O =
          fun v => (fire P O v t 0, fire S O v t 0) :=
        funext fun v => Prod.ext (gate_correct ..) (gate_correct ..)
      exact congrArg (fun a => if h : Valid a then execute M O t r (f h.2.2.choose) else none) he

structure Machine (k : ℕ) where
  step : ℕ → Action (Vertex k)
  ticks : ℕ
  gates : ℕ
  fits : ticks * (2*gates+1) ≤ q k

def Machine.run (a : Machine k) (O : Language) :=
  execute a.step O a.gates a.ticks 0

def Machine.tree (a : Machine k) : Tree Word (Vertex k) (q k) :=
  have he : cost a.gates a.ticks + (q k - cost a.gates a.ticks) = q k :=
    Nat.add_sub_of_le (by rw [cost_eq]; exact a.fits)
  he ▸ pad (compile a.step a.gates a.ticks 0) (q k - cost a.gates a.ticks)

theorem machine_correct (a : Machine k) (O : Language) : a.tree.run O = a.run O := by
  have shift {l j} (e : l = j) (t : Tree Word (Vertex k) l) :
      (e ▸ t : Tree Word (Vertex k) j).run O = t.run O := by subst j; rfl
  unfold Machine.tree Machine.run
  rw [shift,pad_correct,simulation]

abbrev Machines := ∀ k, Code k → Idx k → Machine k

def correct (O : Language) (i : Idx k) (a : Machine k) :=
  ∃ v, a.run O = some v ∧ Sol none (circuit O i) v

theorem deterministic (U : Machines) :
    ∃ O : Language, (∃ w, O = language (book w)) ∧
      ∀ k d, (∑ i, ind (correct O i (U k d i))) < 2*((L k:ℚ)+1) := by
  obtain ⟨w,hw⟩ := common fun k d i => (U k d i).tree
  refine ⟨language (book w),⟨w,rfl⟩,fun k d => ?_⟩
  simpa only [solved,Wins,machine_correct,correct,source] using hw k d

#print axioms simulation
#print axioms deterministic
end
end BlackBox
