import HomOracleCompose
import HomTokenMacros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HomHardness
namespace BoundedEmitter

inductive Tape
| input | scan | counter | index | scratch | rev | output | saved
  deriving DecidableEq, Fintype

inductive State (m : ℕ)
| outer | header (j : Fin (m+1))
| lit (j : Fin (m+1)) | mz (j : Fin (m+1)) | mo (j : Fin (m+1))
| fork (j : Fin (m+1)) | fz (j : Fin (m+1)) | fo (j : Fin (m+1))
| fz' (j : Fin (m+1)) | fo' (j : Fin (m+1))
| sep (j : Fin (m+1)) | sign (j : Fin (m+1)) | inc (j : Fin (m+1))
| copy (stage : Fin 4) (step : Fin 8)
| parse | parseEmit | revz | revo | headN | headI | halt
| finish | fail
  deriving DecidableEq, Fintype

open Tape State

def pred (j : Fin (m+1)) : Fin (m+1) := ⟨j.val-1, by omega⟩

def copySrc (stage : Fin 4) : Tape :=
  if stage = 0 then input else if stage = 1 then counter else if stage = 2 then saved else index

def copyDst (stage : Fin 4) : Tape :=
  if stage = 0 then scan else if stage = 1 then saved else output

def copyDone (stage : Fin 4) : State m :=
  if stage = 0 then parse else if stage = 1 then outer else if stage = 2 then headI else halt

def program (m : ℕ) : Program (State m) Tape
| outer => .pop counter finish fail (header ⟨m, by omega⟩)
| header j => if h : j.val = 0 then .push rev false (lit ⟨m, by omega⟩)
  else .push rev true (header (pred j))
| lit j => if j.val = 0 then .pop scratch outer fail fail
  else .pop index (fork j) (mz j) (mo j)
| mz j => .push scratch false (lit j)
| mo j => .push scratch true (lit j)
| fork j => .pop scratch (sep j) (fz j) (fo j)
| fz j => .push index false (fz' j)
| fo j => .push index true (fo' j)
| fz' j => .push rev false (fork j)
| fo' j => .push rev true (fork j)
| sep j => .push rev false (sign j)
| sign j => .push rev true (inc j)
| inc j => .push index true (lit (pred j))
| copy stage step => match step.val with
  | 0 => .pop (copySrc stage) (copy stage 3) (copy stage 1) (copy stage 2)
  | 1 => .push scratch false (copy stage 0)
  | 2 => .push scratch true (copy stage 0)
  | 3 => .pop scratch (copyDone stage) (copy stage 4) (copy stage 5)
  | 4 => .push (copySrc stage) false (copy stage 6)
  | 5 => .push (copySrc stage) true (copy stage 7)
  | 6 => .push (copyDst stage) false (copy stage 3)
  | _ => .push (copyDst stage) true (copy stage 3)
| parse => .pop scan fail (copy 1 0) parseEmit
| parseEmit => .push counter true parse
| finish => .pop rev headN revz revo
| revz => .push output false finish
| revo => .push output true finish
| headN => .push output false (copy 2 0)
| headI => .push output false (copy 3 0)
| halt => .halt output
| fail => .halt scratch

/-- A configuration family exposing every preserved tape and clean scratch. -/
def store (a b c d e f g : Word) : Tape → Word
| input => a | scan => b | counter => c | index => d
| scratch => [] | rev => e | output => f | saved => g

@[simp] theorem update_input (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) input z = store z b c d e f g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_scan (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) scan z = store a z c d e f g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_counter (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) counter z = store a b z d e f g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_index (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) index z = store a b c z e f g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_rev (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) rev z = store a b c d z f g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_output (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) output z = store a b c d e z g := by
  funext t; cases t <;> simp [store]

@[simp] theorem update_saved (a b c d e f g z : Word) :
    Function.update (store a b c d e f g) saved z = store a b c d e f z := by
  funext t; cases t <;> simp [store]

/-- Concrete encoded positive literals, in increasing variable order. -/
def literals (k : ℕ) : ℕ → Word
| 0 => []
| j+1 => unary k ++ [true] ++ literals (k+1) j

/-- Actual step count of the unrolled literal emitter, including its final jump. -/
def literalCost (k : ℕ) : ℕ → ℕ
| 0 => 1
| j+1 => 5*k+5+literalCost (k+1) j

private theorem store_copy (a b c e f g : Word) (k : ℕ) :
    Function.update (store a b c (List.replicate k true) e f g) rev
      (List.replicate k true ++ e) =
      store a b c (List.replicate k true) (List.replicate k true ++ e) f g := by
  funext t; cases t <;> simp [store]

theorem literals_run (m j : ℕ) (hj : j ≤ m) (k : ℕ)
    (a b c e f g : Word) (o : Word → Option ℕ) (fuel : ℕ) (out : Word)
    (hc : (program m).run o fuel outer
      (store a b c (List.replicate (k+j) true) ((literals k j).reverse ++ e) f g) = some out) :
    (program m).run o (literalCost k j + fuel) (lit ⟨j, by omega⟩)
      (store a b c (List.replicate k true) e f g) = some out := by
  induction j generalizing k e with
  | zero =>
    simpa [literalCost, literals, Program.run, program, store, Nat.add_comm] using hc
  | succ j ih =>
    have hi := ih (by omega) (k+1)
      (true :: false :: (List.replicate k true ++ e)) (by
        convert hc using 1;
          simp [literals, unary, List.reverse_append, List.append_assoc,
            List.reverse_replicate, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
    have hs : (program m).run o (3 + (literalCost (k+1) j + fuel))
        (sep ⟨j+1, by omega⟩)
        (store a b c (List.replicate k true) (List.replicate k true ++ e) f g) = some out := by
      rw [show 3 + (literalCost (k+1) j + fuel) =
        (literalCost (k+1) j + fuel)+1+1+1 by omega]
      simp only [Program.run, program]
      convert hi using 1
      congr 1
      funext t; cases t <;> simp [store, List.replicate_succ]
    have hcopy := (program m).copyRestore_run o
      (lit ⟨j+1, by omega⟩) (mz ⟨j+1, by omega⟩) (mo ⟨j+1, by omega⟩)
      (fork ⟨j+1, by omega⟩) (fz ⟨j+1, by omega⟩) (fo ⟨j+1, by omega⟩)
      (fz' ⟨j+1, by omega⟩) (fo' ⟨j+1, by omega⟩) (sep ⟨j+1, by omega⟩)
      index scratch rev (by decide) (by decide) (by decide)
      (by simp [program]) rfl rfl rfl rfl rfl rfl rfl
      (List.replicate k true) (store a b c (List.replicate k true) e f g)
      rfl rfl (3 + (literalCost (k+1) j + fuel)) out
      (by simpa only [show store a b c (List.replicate k true) e f g rev = e from rfl, store_copy] using hs)
    convert hcopy using 1
    congr 1
    simp only [literalCost, List.length_replicate]
    omega

/-- The fixed-width header is emitted by m+1 literal push instructions. -/
theorem header_run (m j : ℕ) (hj : j ≤ m) (a b c d e f g : Word)
    (o : Word → Option ℕ) (fuel : ℕ) (out : Word)
    (hc : (program m).run o fuel (lit ⟨m, by omega⟩)
      (store a b c d ((unary j).reverse ++ e) f g) = some out) :
    (program m).run o (j+1+fuel) (header ⟨j, by omega⟩)
      (store a b c d e f g) = some out := by
  induction j generalizing e with
  | zero =>
    simpa [unary, Program.run, program, store, Nat.add_comm] using hc
  | succ j ih =>
    have hrep : List.replicate j true ++ true :: e =
        true :: (List.replicate j true ++ e) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rfl
    have hi := ih (by omega) (true :: e) (by
      simpa [unary, List.reverse_append, List.reverse_replicate, hrep,
        List.replicate_succ, List.append_assoc] using hc)
    rw [show j+1+1+fuel=(j+1+fuel)+1 by omega, Program.run]
    simp only [program, Fin.val_mk, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, dite_false]
    simpa only [pred, store, update_rev] using hi

def rows (m k : ℕ) : ℕ → Word
| 0 => []
| n+1 => unary m ++ literals k m ++ rows m (k+m) n

def rowsCost (m k : ℕ) : ℕ → ℕ
| 0 => 1
| n+1 => 1+(m+1)+literalCost k m+rowsCost m (k+m) n

/-- A genuine data-dependent outer loop. It consumes n unary counter bits,
advances the index by n*m, and emits every positive one-hot clause in order.
The input, undecoded suffix, saved data and output tapes are preserved. -/
theorem rows_run (m n k : ℕ) (a b e f g : Word)
    (o : Word → Option ℕ) (fuel : ℕ) (out : Word)
    (hc : (program m).run o fuel finish
      (store a b [] (List.replicate (k+n*m) true)
        ((rows m k n).reverse ++ e) f g) = some out) :
    (program m).run o (rowsCost m k n+fuel) outer
      (store a b (List.replicate n true) (List.replicate k true) e f g) = some out := by
  induction n generalizing k e with
  | zero =>
    simpa [rowsCost, rows, Program.run, program, store, Nat.add_comm] using hc
  | succ n ih =>
    have hi := ih (k+m) ((literals k m).reverse ++ ((unary m).reverse ++ e)) (by
      have he : k+m+n*m=k+(n+1)*m := by simp only [Nat.add_mul, Nat.one_mul]; omega
      simpa only [he, rows, List.reverse_append, List.append_assoc] using hc)
    have hl := literals_run m m (by omega) k a b (List.replicate n true)
      ((unary m).reverse ++ e) f g o (rowsCost m (k+m) n+fuel) out hi
    have hh := header_run m m (by omega) a b (List.replicate n true)
      (List.replicate k true) e f g o
      (literalCost k m+(rowsCost m (k+m) n+fuel)) out hl
    rw [show rowsCost m k (n+1)+fuel=
      (m+1+(literalCost k m+(rowsCost m (k+m) n+fuel)))+1 by
        simp only [rowsCost]; omega, Program.run]
    simpa [program, store, List.replicate_succ] using hh

/-- One shared restoring-copy subroutine, specialized by four finite control tags. -/
theorem copy_run (m : ℕ) (stage : Fin 4) (o : Word → Option ℕ)
    (t : Tape → Word) (w : Word) (hw : t (copySrc stage) = w)
    (ht : t scratch = []) (fuel : ℕ) (out : Word)
    (hc : (program m).run o fuel (copyDone stage)
      (Function.update t (copyDst stage) (w ++ t (copyDst stage))) = some out) :
    (program m).run o (5*w.length+2+fuel) (copy stage 0) t = some out := by
  have hs : copySrc stage ≠ scratch := by
    simp only [copySrc]; split <;> (try split) <;> (try split) <;> decide
  have hd : copySrc stage ≠ copyDst stage := by
    simp only [copySrc, copyDst]; split <;> (try split) <;> (try split) <;> decide
  have hsd : scratch ≠ copyDst stage := by
    simp only [copyDst]; split <;> (try split) <;> decide
  exact (program m).copyRestore_run o
    (copy stage 0) (copy stage 1) (copy stage 2) (copy stage 3)
    (copy stage 4) (copy stage 5) (copy stage 6) (copy stage 7) (copyDone stage)
    (copySrc stage) scratch (copyDst stage) hs hd hsd
    rfl rfl rfl rfl rfl rfl rfl rfl w t hw ht fuel out hc

/-- The reverse transfer and two restoring copies add the literal CNF headers. -/
theorem finish_run (m n k : ℕ) (a b r : Word) (o : Word → Option ℕ) :
    (program m).run o (2*r.length+5*n+5*k+8) finish
      (store a b [] (List.replicate k true) r.reverse [] (List.replicate n true)) =
      some (unary k ++ unary n ++ r) := by
  let out := unary k ++ unary n ++ r
  have hc3 := copy_run m 3 o
    (store a b [] (List.replicate k true) [] (false :: (unary n ++ r)) (List.replicate n true))
    (List.replicate k true) rfl rfl 1 out (by
      simp [copyDone, copyDst, Program.run, program, store, out, unary, List.append_assoc])
  have hhI : (program m).run o (1+(5*k+2+1)) headI
      (store a b [] (List.replicate k true) [] (unary n ++ r) (List.replicate n true)) = some out := by
    rw [show 1+(5*k+2+1)=(5*k+2+1)+1 by omega, Program.run]
    simpa [program, store] using hc3
  have hc2 := copy_run m 2 o
    (store a b [] (List.replicate k true) [] (false :: r) (List.replicate n true))
    (List.replicate n true) rfl rfl (1+(5*k+2+1)) out (by
      simpa [copyDone, copyDst, unary, List.append_assoc] using hhI)
  have hhN : (program m).run o (1+(5*n+2+(1+(5*k+2+1)))) headN
      (store a b [] (List.replicate k true) [] r (List.replicate n true)) = some out := by
    rw [show 1+(5*n+2+(1+(5*k+2+1)))=(5*n+2+(1+(5*k+2+1)))+1 by omega, Program.run]
    simpa [program, store] using hc2
  have hr := (program m).move_run o finish revz revo headN rev output
    (by decide) rfl rfl rfl r.reverse
    (store a b [] (List.replicate k true) r.reverse [] (List.replicate n true)) rfl
    (1+(5*n+2+(1+(5*k+2+1)))) out (by
      simpa [store] using hhN)
  convert hr using 1
  congr 1
  simp only [List.length_reverse]
  omega

def totalCost (m n inputLength : ℕ) : ℕ :=
  5*inputLength+2+(2*n+1)+(5*n+2)+rowsCost m 0 n+
    (2*(rows m 0 n).length+5*n+5*(n*m)+8)

/-- A whole physical finite-control computation: the unary vertex prefix is read
from a copied input, the original input is restored, every positive one-hot clause
is emitted, and the result has the exact two-header CNF wire format. -/
theorem start_run (m n : ℕ) (suffix : Word) (o : Word → Option ℕ) :
    (program m).run o (totalCost m n (unary n ++ suffix).length) (copy 0 0)
      (store (unary n ++ suffix) [] [] [] [] [] []) =
      some (unary (n*m) ++ unary n ++ rows m 0 n) := by
  let a := unary n ++ suffix
  let tailCost := 2*(rows m 0 n).length+5*n+5*(n*m)+8
  have hf := finish_run m n (n*m) a suffix (rows m 0 n) o
  have hr := rows_run m n 0 a suffix [] [] (List.replicate n true)
    o tailCost (unary (n*m) ++ unary n ++ rows m 0 n) (by simpa [tailCost] using hf)
  have hs := copy_run m 1 o
    (store a suffix (List.replicate n true) [] [] [] [])
    (List.replicate n true) rfl rfl (rowsCost m 0 n+tailCost) _ (by
      simpa [copyDone, copyDst, store] using hr)
  have hp := (program m).parseUnary_run o parse parseEmit (copy 1 0) fail scan counter
    (by decide) rfl rfl n suffix (store a a [] [] [] [] []) rfl
    (5*n+2+(rowsCost m 0 n+tailCost)) _ (by simpa [store] using hs)
  have hb := copy_run m 0 o (store a [] [] [] [] [] []) a rfl rfl
    (2*n+1+(5*n+2+(rowsCost m 0 n+tailCost))) _ (by
      simpa [copyDone, copyDst, store] using hp)
  have heq : totalCost m n (unary n ++ suffix).length =
      5*a.length+2+(2*n+1+(5*n+2+(rowsCost m 0 n+tailCost))) := by
    dsimp only [totalCost, tailCost, a]
    omega
  rw [heq]
  simpa only [List.append_assoc] using hb

theorem literalCost_le (k j : ℕ) :
    literalCost k j ≤ j*(5*(k+j)+5)+1 := by
  induction j generalizing k with
  | zero => simp [literalCost]
  | succ j ih =>
    have h := ih (k+1)
    rw [literalCost]
    nlinarith

theorem literals_length_le (k j : ℕ) :
    (literals k j).length ≤ j*(k+j+2) := by
  induction j generalizing k with
  | zero => simp [literals]
  | succ j ih =>
    have h := ih (k+1)
    simp only [literals, List.length_append, List.length_singleton, unary,
      List.length_replicate]
    nlinarith

theorem rowsCost_le (m k n : ℕ) :
    rowsCost m k n ≤ n*(m+3+m*(5*(k+n*m+m)+5))+1 := by
  induction n generalizing k with
  | zero => simp [rowsCost]
  | succ n ih =>
    have h := ih (k+m)
    have hl := literalCost_le k m
    have hn : m*(5*(k+m)+5) ≤ m*(5*(k+(n+1)*m+m)+5) := by
      apply Nat.mul_le_mul_left
      omega
    have he : k+m+n*m+m=k+(n+1)*m+m := by ring
    rw [he] at h
    simp only [rowsCost]
    nlinarith

theorem rows_length_le (m k n : ℕ) :
    (rows m k n).length ≤ n*(m+1+m*(k+n*m+m+2)) := by
  induction n generalizing k with
  | zero => simp [rows]
  | succ n ih =>
    have h := ih (k+m)
    have hl := literals_length_le k m
    have hn : m*(k+m+2) ≤ m*(k+(n+1)*m+m+2) := by
      apply Nat.mul_le_mul_left
      omega
    have he : k+m+n*m+m+2=k+(n+1)*m+m+2 := by ring
    rw [he] at h
    simp only [rows, List.length_append, unary, List.length_replicate,
      List.length_singleton]
    nlinarith

/-- A polynomial bound on actual machine instructions, uniform in the suffix.
The target width m is fixed finite control; only input length varies. -/
theorem totalCost_le (m n : ℕ) (suffix : Word) :
    totalCost m n (unary n ++ suffix).length ≤
      (7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2 := by
  have hc := rowsCost_le m 0 n
  have hl := rows_length_le m 0 n
  have hn : n ≤ (unary n ++ suffix).length := by simp [unary]
  simp only [Nat.zero_add] at hc hl
  have hp : totalCost m n (unary n ++ suffix).length ≤
      5*(unary n ++ suffix).length+(7*m*m+17*m+40)*(1+n)^2 := by
    unfold totalCost
    nlinarith [Nat.zero_le (m*m*n), Nat.zero_le (m*n*n), Nat.zero_le (n*n)]
  have hs : (1+n)^2 ≤ (1+(unary n ++ suffix).length)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have hm := Nat.mul_le_mul_left (7*m*m+17*m+40) hs
  have hL : (unary n ++ suffix).length ≤ (1+(unary n ++ suffix).length)^2 := by
    nlinarith
  nlinarith

noncomputable def machine (m : ℕ) : Machine :=
  (program m).lower (copy 0 0) input

theorem machine_execute (m n : ℕ) (suffix : Word) (o : Word → Option ℕ) :
    (machine m).execute o ((7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2)
      (unary n ++ suffix) = some (unary (n*m) ++ unary n ++ rows m 0 n) := by
  rw [machine, Program.lower_execute]
  have hi : Function.update (fun _ : Tape => []) input (unary n ++ suffix) =
      store (unary n ++ suffix) [] [] [] [] [] [] := by
    funext t; cases t <;> simp [store]
  rw [hi]
  have hle := totalCost_le m n suffix
  have h := (program m).run_mono o (totalCost m n (unary n ++ suffix).length)
    ((7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2-
      totalCost m n (unary n ++ suffix).length) (copy 0 0)
    (store (unary n ++ suffix) [] [] [] [] [] [])
    (unary (n*m) ++ unary n ++ rows m 0 n) (start_run m n suffix o)
  have he : totalCost m n (unary n ++ suffix).length+
      ((7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2-
        totalCost m n (unary n ++ suffix).length) =
      (7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2 := by omega
  simpa only [he] using h

end BoundedEmitter
end HomHardness
