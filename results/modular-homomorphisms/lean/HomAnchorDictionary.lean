import HomBlockToken
import HomRelCode
import Mathlib.Tactic.Linarith

/-! The anchor quotient lists host classes first and gives a new rank to each unpinned
source vertex in input order. This tape pass computes the whole source rank dictionary. -/
namespace HomAnchorMachine
open HomHardness HomHardness.Blocks Function
inductive Tape | source | rank | output | tmp deriving DecidableEq, Fintype
def ones (n : ℕ) : Word := List.replicate n true
def state (s : Word) (r : ℕ) (w : Word) : Store Tape
  | .source => s | .rank => ones r | .output => w | .tmp => []

@[simp] theorem write_src (s s' w : Word) (r : ℕ) :
    update (state s r w) .source s'=state s' r w := by funext a; cases a <;> rfl
@[simp] theorem write_rank (s w : Word) (r r' : ℕ) :
    update (state s r w) .rank (ones r')=state s r' w := by funext a; cases a <;> rfl
@[simp] theorem write_output (s w w' : Word) (r : ℕ) :
    update (state s r w) .output w'=state s r w' := by funext a; cases a <;> rfl

variable {o : Word → Option ℕ}

def selector : ℕ → (ℕ → ℕ) → Block Tape
  | 0, _ => .skip
  | k+1, f => .branch .source .skip (.literal .output (unary (f 0)).reverse)
      (selector k (fun j => f (j+1)))

theorem selector_exec (k j : ℕ) (hj : j<k) (f : ℕ → ℕ) (tail w : Word) (r : ℕ) :
    Executes o (selector k f) (state (unary j ++ tail) r w) (j+f j+3)
      (state tail r ((unary (f j)).reverse ++ w)) := by
  induction k generalizing j f with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      have h := literal_exec (o := o) (state tail r w) .output (unary (f 0)).reverse
      change Executes _ _ _ _ (update _ Tape.output ((unary (f 0)).reverse ++ w)) at h
      rw [write_output,List.length_reverse] at h
      have z := Executes.zero (o := o) (t := Tape.source)
        (a := .skip) (c := selector k (fun j => f (j+1)))
        (s := state (unary 0 ++ tail) r w) (w := tail) rfl
        (by simpa only [write_src] using h)
      simpa [selector,unary,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z
    | succ j =>
      have h := ih j (by omega) (fun i => f (i+1))
      have z := Executes.one (o := o) (t := Tape.source) (a := .skip)
        (b := .literal .output (unary (f 0)).reverse)
        (s := state (unary (j+1) ++ tail) r w) (w := unary j ++ tail)
        (by simp [state,unary,List.replicate_succ])
        (by simpa only [write_src] using h)
      simpa [selector,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z

def freeStep : Block Tape := .seq (.copy .rank .output .tmp)
  (.seq (.push .output false) (.push .rank true))

theorem free_exec (tail w : Word) (r : ℕ) :
    Executes o freeStep (state tail r w) (5*r+4)
      (state tail (r+1) ((unary r).reverse ++ w)) := by
  have h₁ := copy_exec (o := o) Tape.rank Tape.output Tape.tmp (by decide) (by decide) (by decide)
    (state tail r w) rfl
  change Executes _ _ _ (5*(ones r).length+2) (update _ Tape.output (ones r++w)) at h₁
  rw [write_output] at h₁
  have h₂ := Executes.push (o := o) Tape.output false (state tail r (ones r++w))
  change Executes _ _ _ _ (update _ Tape.output (false::(ones r++w))) at h₂
  rw [write_output] at h₂
  have h₃ := Executes.push (o := o) Tape.rank true (state tail r (false::(ones r++w)))
  change Executes _ _ _ _ (update _ Tape.rank (ones (r+1))) at h₃
  rw [write_rank] at h₃
  simpa [freeStep,ones,unary,Nat.add_assoc] using Executes.seq h₁ (Executes.seq h₂ h₃)

def dictionary (h : ℕ) (f : ℕ → ℕ) : Block Tape := .loop .source freeStep (selector h f)

def opt : Option ℕ → Word
  | none => [false]
  | some j => true :: unary j

def labels (f : ℕ → ℕ) : ℕ → List (Option ℕ) → List ℕ
  | _, [] => []
  | r, none::ts => r :: labels f (r+1) ts
  | r, some j::ts => f j :: labels f r ts

def freeCount (ts : List (Option ℕ)) := ts.count none

def cost (f : ℕ → ℕ) : ℕ → List (Option ℕ) → ℕ
  | _, [] => 1
  | r, none::ts => 1+(5*r+4)+cost f (r+1) ts
  | r, some j::ts => 1+(j+f j+3)+cost f r ts

theorem dict_exec (h : ℕ) (f : ℕ → ℕ) (ts : List (Option ℕ))
    (hv : ∀ j,some j∈ts → j<h) (r : ℕ) (w : Word) :
    Executes o (dictionary h f) (state (ts.flatMap opt) r w) (cost f r ts)
      (state [] (r+freeCount ts) (((labels f r ts).flatMap unary).reverse ++ w)) := by
  induction ts generalizing r w with
  | nil => simpa [dictionary,cost,labels,freeCount] using
      (Executes.done (o := o) (t := Tape.source) (a := freeStep) (b := selector h f)
        (s := state [] r w) rfl)
  | cons a ts ih =>
    cases a with
    | none =>
      have h₁ := free_exec (o := o) (ts.flatMap opt) w r
      have h₂ := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)) (r+1) ((unary r).reverse ++ w)
      have z := Executes.loopZero (t := Tape.source) (b := selector h f)
        (s := state ((none::ts).flatMap opt) r w) (w := ts.flatMap opt) rfl
        (by simpa only [write_src] using h₁) h₂
      simpa [dictionary,labels,freeCount,cost,List.append_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using z
    | some j =>
      have h₁ := selector_exec (o := o) h j (hv j (by simp)) f (ts.flatMap opt) w r
      have h₂ := ih (fun k hk => hv k (List.mem_cons_of_mem _ hk)) r ((unary (f j)).reverse ++ w)
      have z := Executes.loopOne (t := Tape.source) (a := freeStep)
        (s := state ((some j::ts).flatMap opt) r w) (w := unary j ++ ts.flatMap opt)
        rfl (by simpa only [write_src] using h₁) h₂
      simpa [dictionary,labels,freeCount,cost,List.append_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using z

theorem cost_le (f : ℕ → ℕ) (h M : ℕ) (hf : ∀ j<h, f j≤M)
    (ts : List (Option ℕ)) (hv : ∀ j,some j∈ts → j<h) (r N : ℕ) (hr : r+ts.length≤N) :
    cost f r ts≤ts.length*(5*N+h+M+6)+1 := by
  induction ts generalizing r with
  | nil => simp [cost]
  | cons a ts ih =>
    have he := fun j (hj : some j∈ts) => hv j (List.mem_cons_of_mem _ hj)
    simp only [List.length_cons] at hr ⊢
    rw [Nat.succ_mul]
    cases a with
    | none =>
      have hz := ih he (r+1) (by omega)
      simp only [cost]
      omega
    | some j =>
      have hj := hv j (by simp)
      have hf' := hf j hj
      have hz := ih he r (by omega)
      simp only [cost]
      omega

end HomAnchorMachine

#print axioms HomAnchorMachine.dict_exec
#print axioms HomAnchorMachine.cost_le
