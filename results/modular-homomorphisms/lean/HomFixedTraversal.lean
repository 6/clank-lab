import HomCounterScan
import HomBlockFrame
import Mathlib.Tactic

namespace HomHardness.Blocks.CounterScan
open Function
variable {T X : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- A fixed finite host table is unrolled at compile time. No input-dependent
control numbering or oracle dispatch is hidden in this combinator. -/
def each (xs : List X) (callback : X → Block T) : Block T :=
  match xs with
  | [] => .skip
  | x::xs => .seq (callback x) (each xs callback)

def eachFuel (xs : List X) (f : X → ℕ) : ℕ := (xs.map f).sum+1

theorem each_exec (xs : List X) (callback : X → Block T)
    (states : ℕ → Store T) (f : X → ℕ)
    (h : ∀ i : Fin xs.length, Executes o (callback xs[i]) (states i.val)
      (f xs[i]) (states (i.val+1))) :
    Executes o (each xs callback) (states 0) (eachFuel xs f) (states xs.length) := by
  induction xs generalizing states with
  | nil => exact Executes.skip _
  | cons x xs ih =>
    have h₀ := h ⟨0,by simp⟩
    have h₁ := ih (fun i => states (i+1)) (by
      intro i
      simpa [Nat.add_assoc] using h i.succ)
    simpa only [each,eachFuel,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_assoc] using Executes.seq h₀ h₁

theorem each_fuel_bound (xs : List X) (f : X → ℕ) (c : ℕ)
    (h : ∀ x∈xs,f x≤c) : eachFuel xs f≤xs.length*c+1 := by
  induction xs with
  | nil => simp [eachFuel]
  | cons x xs ih =>
    have h₀ := h x (by simp)
    have h₁ := ih (fun y hy => h y (by simp [hy]))
    simp only [eachFuel,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- One physical witness level: visit every vertex in increasing tally order,
and for each vertex visit the given fixed host pair table in its list order. -/
def level (master pending coordinate tmp : T) (pairs : List X)
    (callback : X → Block T) : Block T :=
  reset master pending coordinate tmp (each pairs callback)

/-- Complete single-level callback interface. rows i j is the store before
host-pair callback j at source coordinate i; the pending pop has already happened.
All source row, coordinate and oracle work is charged to the supplied callbacks. -/
theorem level_exec (master pending coordinate tmp : T)
    (hmp : master≠pending) (hmc : master≠coordinate) (hmt : master≠tmp)
    (hpc : pending≠coordinate) (hpt : pending≠tmp) (hct : coordinate≠tmp)
    (pairs : List X) (callback : X → Block T) (n : ℕ)
    (s : Store T) (states : ℕ → Store T) (rows : ℕ → ℕ → Store T) (f : ℕ → X → ℕ)
    (hm : s master=List.replicate n true) (hp₀ : s pending=[]) (ht : s tmp=[])
    (hinit : states 0=update (update s coordinate []) pending (List.replicate n true))
    (hp : ∀ i≤n, states i pending=List.replicate (n-i) true)
    (hc : ∀ i≤n, states i coordinate=List.replicate i true)
    (hstart : ∀ i<n, rows i 0=update (states i) pending (List.replicate (n-i-1) true))
    (hend : ∀ i<n, rows i pairs.length=update (states (i+1)) coordinate (List.replicate i true))
    (hcall : ∀ i<n, ∀ j : Fin pairs.length,
      Executes o (callback pairs[j]) (rows i j.val) (f i pairs[j]) (rows i (j.val+1))) :
    Executes o (level master pending coordinate tmp pairs callback) s
      (2*(s coordinate).length+1+(5*n+2+fuel (fun i => eachFuel pairs (f i)) n)) (states n) := by
  apply reset_exec master pending coordinate tmp hmp hmc hmt hpc hpt hct
    (each pairs callback) n s states _ hm hp₀ ht hinit hp hc
  intro i hi
  rw [← hstart i hi,← hend i hi]
  exact each_exec pairs callback (rows i) (f i) (hcall i hi)

omit [DecidableEq T] in
theorem level_cost (pairs : List X) (s : Store T) (coordinate : T)
    (f : ℕ → X → ℕ) (n C : ℕ) (hs : (s coordinate).length≤n)
    (hf : ∀ i<n, ∀ x∈pairs,f i x≤C) :
    2*(s coordinate).length+1+(5*n+2+fuel (fun i => eachFuel pairs (f i)) n)≤
      (pairs.length*C+10)*n+4 := by
  have h := reset_cost s coordinate (fun i => eachFuel pairs (f i)) n (pairs.length*C+1)
    hs (fun i hi => each_fuel_bound pairs (f i) C (hf i hi))
  simpa [Nat.add_assoc] using h

/-- The complete fixed-depth nest is a finite program, even though the actual
vertex count is read from the input. The callback depends only on the fixed
host pair choices; source coordinates are read from the live coordinate tapes.
At depth zero the callback is invoked exactly once. -/
def nested (pairs : List X) : (b : ℕ) → T → (Fin b → T) →
    (Fin b → T) → T → ((Fin b → X) → Block T) → Block T
  | 0,_,_,_,_,callback => callback Fin.elim0
  | b+1,master,pending,coordinate,tmp,callback =>
    level master (pending 0) (coordinate 0) tmp pairs (fun x =>
      nested pairs b master (fun i => pending i.succ) (fun i => coordinate i.succ) tmp
        (fun rest => callback (Fin.cons x rest)))

/-- With no source vertices, a positive-depth nest performs no callback.
The four literal steps are reset, two empty copy-loop tests and the scan test. -/
theorem nested_empty_exec (pairs : List X) (b : ℕ) (master : T)
    (pending coordinate : Fin (b+1) → T) (tmp : T)
    (callback : (Fin (b+1) → X) → Block T) (s : Store T)
    (hmp : master≠pending 0) (hmc : master≠coordinate 0) (hmt : master≠tmp)
    (hpc : pending 0≠coordinate 0) (hpt : pending 0≠tmp) (hct : coordinate 0≠tmp)
    (hm : s master=[]) (hp : s (pending 0)=[]) (hc : s (coordinate 0)=[]) (ht : s tmp=[]) :
    Executes o (nested pairs (b+1) master pending coordinate tmp callback) s 4 s := by
  have hec : update s (coordinate 0) [] = s := by
    rw [← hc]
    exact Function.update_eq_self _ _
  have hep : update s (pending 0) [] = s := by
    rw [← hp]
    exact Function.update_eq_self _ _
  have hs : s=update (update s (coordinate 0) []) (pending 0) (List.replicate 0 true) := by
    simp only [hec,List.replicate_zero,hep]

  have h := reset_exec (o := o) master (pending 0) (coordinate 0) tmp hmp hmc hmt hpc hpt hct
    (each pairs (fun x => nested pairs b master (fun q => pending q.succ)
      (fun q => coordinate q.succ) tmp (fun rest => callback (Fin.cons x rest))))
    0 s (fun _ => s) (fun _ => 0) hm hp ht hs
    (by
      intro i hi
      have he : i=0 := by omega
      subst i
      simpa using hp)
    (by
      intro i hi
      have he : i=0 := by omega
      subst i
      simpa using hc)
    (by intro i hi; omega)
  simpa only [nested,level,fuel,hc,List.length_nil,Nat.mul_zero,Nat.zero_add] using h

/-- The polynomial recurrence paid by a fixed nest. C is the leaf callback
bound. A host-table traversal contributes |pairs|*inner+1 at each coordinate. -/
def nestedBudget (pairs : List X) (n C : ℕ) : ℕ → ℕ
  | 0 => C
  | b+1 => (pairs.length*nestedBudget pairs n C b+10)*n+4

theorem nestedBudget_bound (pairs : List X) (n C b : ℕ) :
    nestedBudget pairs n C b≤(C+14)*(pairs.length+14)^b*(n+1)^b := by
  induction b with
  | zero => simp [nestedBudget]
  | succ b ih =>
    simp only [nestedBudget,pow_succ]
    calc
      (pairs.length*nestedBudget pairs n C b+10)*n+4
        ≤ ((pairs.length+14)*((C+14)*(pairs.length+14)^b*(n+1)^b))*(n+1) := by
          have hbase : 1≤(C+14)*(pairs.length+14)^b*(n+1)^b := by
            exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          let B := (C+14)*(pairs.length+14)^b*(n+1)^b
          have hscale : pairs.length*nestedBudget pairs n C b≤pairs.length*B :=
            Nat.mul_le_mul_left _ ih
          have hk : pairs.length*nestedBudget pairs n C b+10≤(pairs.length+14)*B := by
            dsimp [B] at *
            nlinarith
          have hlarge : 4≤(pairs.length+14)*B := by
            dsimp [B] at *
            nlinarith
          have hs := Nat.mul_le_mul_right n hk
          change (pairs.length*nestedBudget pairs n C b+10)*n+4≤
            (pairs.length+14)*B*(n+1)
          rw [Nat.mul_add,Nat.mul_one]
          omega
      _ = (C+14)*((pairs.length+14)^b*(pairs.length+14))*((n+1)^b*(n+1)) := by ring

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.each_exec
#print axioms HomHardness.Blocks.CounterScan.nestedBudget_bound

#print axioms HomHardness.Blocks.CounterScan.level_exec
#print axioms HomHardness.Blocks.CounterScan.level_cost

#print axioms HomHardness.Blocks.CounterScan.nested_empty_exec
