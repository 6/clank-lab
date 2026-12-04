import HomBlockToken

namespace HomHardness.Blocks.CounterScan
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- The callback reads the current coordinate before its tally is incremented.
The pending counter is tested with a literal pop on every iteration. -/
def scan (pending coordinate : T) (callback : Block T) : Block T :=
  .loop pending .skip (.seq callback (.push coordinate true))

def fuel (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + ((f 0+1) + fuel (fun i => f (i+1)) n)

theorem fuel_bound (f : ℕ → ℕ) (n c : ℕ) (hf : ∀ i<n, f i≤c) :
    fuel f n≤(c+2)*n+1 := by
  induction n generalizing f with
  | zero => simp [fuel]
  | succ n ih =>
    have h₀ := hf 0 (by omega)
    have h₁ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    simp only [fuel]
    rw [Nat.mul_add,Nat.mul_one]
    omega

/-- A callback can change all payload stacks. Its exact interface preserves the
live tally and leaves the next store's pending counter in place. No input-sized
control states are compiled into the program. -/
theorem scan_exec (pending coordinate : T) (callback : Block T)
    (n start : ℕ) (states : ℕ → Store T) (f : ℕ → ℕ)
    (hp : ∀ i≤n, states i pending=List.replicate (n-i) true)
    (hc : ∀ i≤n, states i coordinate=List.replicate (start+i) true)
    (hb : ∀ i<n, Executes o callback
      (update (states i) pending (List.replicate (n-i-1) true)) (f i)
      (update (states (i+1)) coordinate (List.replicate (start+i) true))) :
    Executes o (scan pending coordinate callback) (states 0) (fuel f n) (states n) := by
  induction n generalizing start states f with
  | zero =>
    exact Executes.done (by simpa using hp 0 (by omega))
  | succ n ih =>
    have hs : states 0 pending=true :: List.replicate n true := by
      simpa [List.replicate_succ] using hp 0 (by omega)
    have hbody := hb 0 (by omega)
    simp only [Nat.sub_zero,Nat.add_zero,Nat.add_sub_cancel] at hbody
    have hpush := Executes.push (o := o) coordinate true
      (update (states 1) coordinate (List.replicate start true))
    have he : update (update (states 1) coordinate (List.replicate start true))
        coordinate (true :: (update (states 1) coordinate (List.replicate start true)) coordinate)
        = states 1 := by
      simp only [update_self,update_idem]
      rw [← List.replicate_succ,← hc 1 (by omega)]
      exact update_eq_self _ _
    rw [he] at hpush
    have hnext := ih (start+1) (fun i => states (i+1)) (fun i => f (i+1))
      (by intro i hi; simpa [Nat.add_sub_add_right] using hp (i+1) (by omega))
      (by intro i hi; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hc (i+1) (by omega))
      (by
        intro i hi
        have h := hb (i+1) (by omega)
        simpa [Nat.add_sub_add_right,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
    exact Executes.loopOne hs (Executes.seq hbody hpush) hnext

/-- Exact physical traversal, with a uniform callback budget. It includes the
zero-vertex case and charges the terminating empty-counter test. -/
theorem scan_polynomial (pending coordinate : T) (callback : Block T)
    (n start c : ℕ) (states : ℕ → Store T) (f : ℕ → ℕ)
    (hp : ∀ i≤n, states i pending=List.replicate (n-i) true)
    (hc : ∀ i≤n, states i coordinate=List.replicate (start+i) true)
    (hb : ∀ i<n, Executes o callback
      (update (states i) pending (List.replicate (n-i-1) true)) (f i)
      (update (states (i+1)) coordinate (List.replicate (start+i) true)))
    (hf : ∀ i<n, f i≤c) :
    ∃ m≤(c+2)*n+1, Executes o (scan pending coordinate callback) (states 0) m (states n) :=
  ⟨fuel f n,fuel_bound f n c hf,scan_exec pending coordinate callback n start states f hp hc hb⟩

/-- Copy the preserved vertex tally afresh for this level and reset the live
coordinate. This is reusable inside a fixed nest of witness loops. -/
def reset (master pending coordinate tmp : T) (callback : Block T) : Block T :=
  .seq (.erase coordinate) (.seq (.copy master pending tmp) (scan pending coordinate callback))

theorem reset_exec (master pending coordinate tmp : T)
    (hmp : master≠pending) (hmc : master≠coordinate) (hmt : master≠tmp)
    (hpc : pending≠coordinate) (hpt : pending≠tmp) (hct : coordinate≠tmp)
    (callback : Block T) (n : ℕ) (s : Store T) (states : ℕ → Store T) (f : ℕ → ℕ)
    (hm : s master=List.replicate n true) (hp₀ : s pending=[]) (ht : s tmp=[])
    (hinit : states 0=update (update s coordinate []) pending (List.replicate n true))
    (hp : ∀ i≤n, states i pending=List.replicate (n-i) true)
    (hc : ∀ i≤n, states i coordinate=List.replicate i true)
    (hb : ∀ i<n, Executes o callback
      (update (states i) pending (List.replicate (n-i-1) true)) (f i)
      (update (states (i+1)) coordinate (List.replicate i true))) :
    Executes o (reset master pending coordinate tmp callback) s
      (2*(s coordinate).length+1+(5*n+2+fuel f n)) (states n) := by
  have h₁ := erase_exec (o := o) coordinate (s coordinate) s rfl
  have h₂ := copy_exec (o := o) master pending tmp hmp hmt hpt
    (update s coordinate []) (by simp [Ne.symm hct,ht])
  have hm' : (update s coordinate []) master=List.replicate n true := by simp [hmc,hm]
  have hp' : (update s coordinate []) pending=[] := by simp [hpc,hp₀]
  rw [hm',hp',List.append_nil,List.length_replicate,← hinit] at h₂
  have h₃ := scan_exec pending coordinate callback n 0 states f hp (by simpa using hc)
    (by simpa using hb)
  exact Executes.seq h₁ (Executes.seq h₂ h₃)

omit [DecidableEq T] in
theorem reset_cost (s : Store T) (coordinate : T) (f : ℕ → ℕ) (n c : ℕ)
    (hs : (s coordinate).length≤n) (hf : ∀ i<n,f i≤c) :
    2*(s coordinate).length+1+(5*n+2+fuel f n)≤(c+9)*n+4 := by
  have h := fuel_bound f n c hf
  simp only [Nat.add_mul] at h ⊢
  omega

/-- Header consumption happens once. It preserves the arbitrary suffix exactly
and gives the nested loops their unary vertex counter, including n=0. -/
theorem header_exec (src master flag : T) (hsm : src≠master) (hsf : src≠flag)
    (hmf : master≠flag) (n : ℕ) (tail : Word) (s : Store T)
    (hs : s src=unary n++tail) (hm : s master=[]) (hf : s flag=[]) :
    Executes o (.token src master flag) s (4*n+5)
      (update (update s src tail) master (List.replicate n true)) := by
  simpa [hm] using token_exec (o := o) src master flag hsm hsf hmf n tail s hs hf

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.scan_exec
#print axioms HomHardness.Blocks.CounterScan.scan_polynomial

#print axioms HomHardness.Blocks.CounterScan.reset_exec
#print axioms HomHardness.Blocks.CounterScan.header_exec
