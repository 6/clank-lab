import HomFixedTraversal

namespace HomHardness.Blocks.CounterScan
open Function
variable {T X : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- A concrete, checkable interface for one nesting level. These are equalities
of actual binary stack stores, not an abstract unit-cost register semantics. -/
structure LevelPlan (n : ℕ) (pairs : List X) (master pending coordinate tmp : T)
    (s t : Store T) where
  states : ℕ → Store T
  rows : ℕ → ℕ → Store T
  cost : ℕ → X → ℕ
  hmp : master≠pending
  hmc : master≠coordinate
  hmt : master≠tmp
  hpc : pending≠coordinate
  hpt : pending≠tmp
  hct : coordinate≠tmp
  hlength : (s coordinate).length≤n
  hm : s master=List.replicate n true
  hp₀ : s pending=[]
  ht : s tmp=[]
  hinit : states 0=update (update s coordinate []) pending (List.replicate n true)
  hp : ∀ i≤n, states i pending=List.replicate (n-i) true
  hc : ∀ i≤n, states i coordinate=List.replicate i true
  hstart : ∀ i<n, rows i 0=update (states i) pending (List.replicate (n-i-1) true)
  hend : ∀ i<n, rows i pairs.length=update (states (i+1)) coordinate (List.replicate i true)
  hfinal : t=states n

def LevelPlan.work {n : ℕ} {pairs : List X} {master pending coordinate tmp : T}
    {s t : Store T} (P : LevelPlan n pairs master pending coordinate tmp s t) : ℕ :=
  2*(s coordinate).length+1+(5*n+2+fuel (fun i => eachFuel pairs (P.cost i)) n)

/-- A certificate supplies only the store invariants and the leaf callback runs.
The compiled nest itself is fixed independently of n and these proof witnesses. -/
def Certified (o : Word → Option ℕ) (n C : ℕ) (pairs : List X) :
    (b : ℕ) → T → (Fin b → T) → (Fin b → T) → T →
      ((Fin b → X) → Block T) → Store T → ℕ → Store T → Prop
  | 0,_,_,_,_,callback,s,m,t => Executes o (callback Fin.elim0) s m t ∧ m≤C
  | b+1,master,pending,coordinate,tmp,callback,s,m,t =>
    ∃ P : LevelPlan n pairs master (pending 0) (coordinate 0) tmp s t,
      m=P.work ∧ ∀ i<n, ∀ j : Fin pairs.length,
        Certified o n C pairs b master (fun q => pending q.succ)
          (fun q => coordinate q.succ) tmp
          (fun rest => callback (Fin.cons pairs[j] rest))
          (P.rows i j.val) (P.cost i pairs[j]) (P.rows i (j.val+1))

/-- A certified fixed-depth traversal is a genuine literal-machine block
execution. Its polynomial degree is the fixed number of witness positions. -/
theorem certified_sound (n C : ℕ) (pairs : List X) (b : ℕ) (master : T)
    (pending coordinate : Fin b → T) (tmp : T) (callback : (Fin b → X) → Block T)
    (s : Store T) (m : ℕ) (t : Store T)
    (h : Certified o n C pairs b master pending coordinate tmp callback s m t) :
    Executes o (nested pairs b master pending coordinate tmp callback) s m t ∧
      m≤nestedBudget pairs n C b := by
  induction b generalizing master tmp s m t with
  | zero => exact h
  | succ b ih =>
    obtain ⟨P,hm,hr⟩ := h
    have hrec := fun i hi j => ih master (fun q => pending q.succ)
      (fun q => coordinate q.succ) tmp (fun rest => callback (Fin.cons pairs[j] rest))
      (P.rows i j.val) (P.cost i pairs[j]) (P.rows i (j.val+1)) (hr i hi j)
    have he := level_exec master (pending 0) (coordinate 0) tmp
      P.hmp P.hmc P.hmt P.hpc P.hpt P.hct pairs
      (fun x => nested pairs b master (fun q => pending q.succ)
        (fun q => coordinate q.succ) tmp (fun rest => callback (Fin.cons x rest)))
      n s P.states P.rows P.cost P.hm P.hp₀ P.ht P.hinit P.hp P.hc P.hstart P.hend
      (fun i hi j => (hrec i hi j).1)
    have hcost := level_cost pairs s (coordinate 0) P.cost n (nestedBudget pairs n C b)
      P.hlength (by
        intro i hi x hx
        obtain ⟨j,hj⟩ := List.get_of_mem hx
        have hh := (hrec i hi j).2
        simpa [List.get_eq_getElem] using (hj ▸ hh))
    constructor
    · change Executes o (level master (pending 0) (coordinate 0) tmp pairs _) s m t
      rw [hm]
      simpa only [LevelPlan.work,← P.hfinal] using he
    · rw [hm]
      exact hcost

theorem certified_polynomial (n C : ℕ) (pairs : List X) (b : ℕ) (master : T)
    (pending coordinate : Fin b → T) (tmp : T) (callback : (Fin b → X) → Block T)
    (s : Store T) (m : ℕ) (t : Store T)
    (h : Certified o n C pairs b master pending coordinate tmp callback s m t) :
    Executes o (nested pairs b master pending coordinate tmp callback) s m t ∧
      m≤(C+14)*(pairs.length+14)^b*(n+1)^b := by
  have hs := certified_sound n C pairs b master pending coordinate tmp callback s m t h
  exact ⟨hs.1,hs.2.trans (nestedBudget_bound pairs n C b)⟩

/-- Full literal Machine corollary. The machine reads the real unary vertex
header once, preserves the input suffix, then enters the fixed nested program.
The leaf certificate carries all oracle validity and callback costs. -/
theorem certified_machine [Fintype T] (n C : ℕ) (pairs : List X) (b : ℕ)
    (src master flag : T) (hsm : src≠master) (hsf : src≠flag) (hmf : master≠flag)
    (pending coordinate : Fin b → T) (tmp out : T)
    (callback : (Fin b → X) → Block T) (tail : Word) (m : ℕ) (t : Store T)
    (h : Certified o n C pairs b master pending coordinate tmp callback
      (update (update (update (fun _ => []) src (unary n++tail)) src tail)
        master (List.replicate n true)) m t) :
    ((Block.seq (.token src master flag)
      (nested pairs b master pending coordinate tmp callback)).machine src out).execute o
        (4*n+5+m+1) (unary n++tail)=some (t out) ∧
      4*n+5+m+1≤4*n+6+(C+14)*(pairs.length+14)^b*(n+1)^b := by
  have hs := certified_polynomial n C pairs b master pending coordinate tmp callback _ m t h
  have hp := header_exec (o := o) src master flag hsm hsf hmf n tail
    (update (fun _ => []) src (unary n++tail)) (by simp)
    (by simp [Ne.symm hsm]) (by simp [Ne.symm hsf])
  constructor
  · exact (Executes.seq hp hs.1).machine
  · omega

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.certified_sound
#print axioms HomHardness.Blocks.CounterScan.certified_polynomial

#print axioms HomHardness.Blocks.CounterScan.certified_machine
