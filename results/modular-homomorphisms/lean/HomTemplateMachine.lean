import HomBlockToken
import Mathlib.Tactic.Linarith

namespace HomHardness.TemplateMachine
open Function Blocks

inductive Tape | input | count | base | tmp | rev | out | clauses | flag
  deriving DecidableEq, Fintype
open Tape

abbrev Template := List (List (ℕ × Bool))
def ones (n : ℕ) : Word := List.replicate n true

def store (i c b r o h : Word) : Store Tape
  | input => i | count => c | base => b | tmp => []
  | rev => r | out => o | clauses => h | flag => []

@[simp] theorem store_input (i c b r o h : Word) : store i c b r o h input=i := rfl
@[simp] theorem store_count (i c b r o h : Word) : store i c b r o h count=c := rfl
@[simp] theorem store_base (i c b r o h : Word) : store i c b r o h base=b := rfl
@[simp] theorem store_tmp (i c b r o h : Word) : store i c b r o h tmp=[] := rfl
@[simp] theorem store_rev (i c b r o h : Word) : store i c b r o h rev=r := rfl
@[simp] theorem store_out (i c b r o h : Word) : store i c b r o h out=o := rfl
@[simp] theorem store_clauses (i c b r o h : Word) : store i c b r o h clauses=h := rfl
@[simp] theorem store_flag (i c b r o h : Word) : store i c b r o h flag=[] := rfl

@[simp] theorem upd_input (i c b r o h w : Word) : update (store i c b r o h) input w = store w c b r o h := by funext t; cases t <;> simp [store]
@[simp] theorem upd_count (i c b r o h w : Word) : update (store i c b r o h) count w = store i w b r o h := by funext t; cases t <;> simp [store]
@[simp] theorem upd_base (i c b r o h w : Word) : update (store i c b r o h) base w = store i c w r o h := by funext t; cases t <;> simp [store]
@[simp] theorem upd_rev (i c b r o h w : Word) : update (store i c b r o h) rev w = store i c b w o h := by funext t; cases t <;> simp [store]
@[simp] theorem upd_out (i c b r o h w : Word) : update (store i c b r o h) out w = store i c b r w h := by funext t; cases t <;> simp [store]
@[simp] theorem upd_clauses (i c b r o h w : Word) : update (store i c b r o h) clauses w = store i c b r o w := by funext t; cases t <;> simp [store]

@[simp] theorem ones_len (n : ℕ) : (ones n).length=n := by simp [ones]
@[simp] theorem ones_add (a b : ℕ) : ones a ++ ones b=ones (a+b) := by exact (List.replicate_add a b true).symm
@[simp] theorem ones_rev (a : ℕ) : (ones a).reverse=ones a := by simp [ones]
@[simp] theorem ones_zero : ones 0=[] := rfl
theorem ones_succ (n : ℕ) : ones (n+1)=true::ones n := by exact List.replicate_succ

def litWord (k : ℕ) (a : ℕ × Bool) : Word := unary (k+a.1) ++ [a.2]
def litBlock (a : ℕ × Bool) : Block Tape :=
  .seq (.copy base rev tmp) (.seq (.literal rev (ones a.1))
    (.seq (.push rev false) (.push rev a.2)))

theorem lit_exec (a : ℕ × Bool) (k : ℕ) (i c r o h : Word) (oracle : Word → Option ℕ) :
    Executes oracle (litBlock a) (store i c (ones k) r o h) (5*k+a.1+5)
      (store i c (ones k) ((litWord k a).reverse ++ r) o h) := by
  have h₁ := copy_exec (o := oracle) base rev tmp (by decide) (by decide) (by decide)
    (store i c (ones k) r o h) rfl
  simp only [store_base,ones_len,store_rev,upd_rev] at h₁
  have h₂ := literal_exec (o := oracle) (store i c (ones k) (ones k ++ r) o h) rev (ones a.1)
  simp only [ones_len,store_rev,upd_rev] at h₂
  have h₃ := Executes.push (o := oracle) rev false (store i c (ones k) (ones a.1 ++ (ones k ++ r)) o h)
  simp only [store_rev,upd_rev] at h₃
  have h₄ := Executes.push (o := oracle) rev a.2 (store i c (ones k) (false::(ones a.1 ++ (ones k ++ r))) o h)
  simp only [store_rev,upd_rev] at h₄
  have he := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))
  convert he using 1
  · omega
  · simp only [litWord,unary,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.reverse_replicate,List.append_assoc]
    have hw : ones a.1 ++ (ones k ++ r) = ones (k+a.1) ++ r := by
      rw [← List.append_assoc,ones_add,Nat.add_comm a.1 k]
    rw [hw]
    rfl

def litsWord (k : ℕ) (xs : List (ℕ × Bool)) : Word := xs.flatMap (litWord k)
def litsBlock : List (ℕ × Bool) → Block Tape
  | [] => .skip
  | a::as => .seq (litBlock a) (litsBlock as)
def litsCost (k : ℕ) : List (ℕ × Bool) → ℕ
  | [] => 1
  | a::as => 5*k+a.1+5+litsCost k as

theorem lits_exec (xs : List (ℕ × Bool)) (k : ℕ) (i c r o h : Word) (oracle : Word → Option ℕ) :
    Executes oracle (litsBlock xs) (store i c (ones k) r o h) (litsCost k xs)
      (store i c (ones k) ((litsWord k xs).reverse ++ r) o h) := by
  induction xs generalizing r with
  | nil => simpa [litsBlock,litsCost,litsWord] using Executes.skip (o := oracle) (store i c (ones k) r o h)
  | cons a as ih =>
    have he := Executes.seq (lit_exec a k i c r o h oracle)
      (ih ((litWord k a).reverse ++ r))
    simpa [litsBlock,litsCost,litsWord,List.reverse_append,List.append_assoc] using he

def clauseWord (k : ℕ) (xs : List (ℕ × Bool)) : Word := unary xs.length ++ litsWord k xs
def clauseBlock (xs : List (ℕ × Bool)) : Block Tape :=
  .seq (.literal rev (unary xs.length).reverse) (litsBlock xs)
def clauseCost (k : ℕ) (xs : List (ℕ × Bool)) : ℕ := xs.length+2+litsCost k xs

theorem clause_exec (xs : List (ℕ × Bool)) (k : ℕ) (i c r o h : Word) (oracle : Word → Option ℕ) :
    Executes oracle (clauseBlock xs) (store i c (ones k) r o h) (clauseCost k xs)
      (store i c (ones k) ((clauseWord k xs).reverse ++ r) o h) := by
  have hh := literal_exec (o := oracle) (store i c (ones k) r o h) rev (unary xs.length).reverse
  simp only [List.length_reverse,List.length_append, List.length_replicate, List.length_singleton,store_rev,upd_rev] at hh
  have he := Executes.seq hh (lits_exec xs k i c ((unary xs.length).reverse ++ r) o h oracle)
  simpa [clauseBlock,clauseCost,clauseWord,unary,List.reverse_append,List.append_assoc,Nat.add_assoc] using he

def templateWord (k : ℕ) (xs : Template) : Word := xs.flatMap (clauseWord k)
def templateBlock : Template → Block Tape
  | [] => .skip
  | a::as => .seq (clauseBlock a) (templateBlock as)
def templateCost (k : ℕ) : Template → ℕ
  | [] => 1
  | a::as => clauseCost k a + templateCost k as

theorem template_exec (xs : Template) (k : ℕ) (i c r o h : Word) (oracle : Word → Option ℕ) :
    Executes oracle (templateBlock xs) (store i c (ones k) r o h) (templateCost k xs)
      (store i c (ones k) ((templateWord k xs).reverse ++ r) o h) := by
  induction xs generalizing r with
  | nil => simpa [templateBlock,templateCost,templateWord] using Executes.skip (o := oracle) (store i c (ones k) r o h)
  | cons a as ih =>
    have he := Executes.seq (clause_exec a k i c r o h oracle)
      (ih ((clauseWord k a).reverse ++ r))
    simpa [templateBlock,templateCost,templateWord,List.reverse_append,List.append_assoc] using he


def vertexBlock (m : ℕ) (xs : Template) : Block Tape :=
  .seq (templateBlock xs) (.seq (.literal base (ones m)) (.literal clauses (ones xs.length)))
def vertexCost (m k : ℕ) (xs : Template) : ℕ := templateCost k xs + (m+1+(xs.length+1))

theorem vertex_exec (m k : ℕ) (xs : Template) (i c r o : Word) (h : ℕ) (oracle : Word → Option ℕ) :
    Executes oracle (vertexBlock m xs) (store i c (ones k) r o (ones h)) (vertexCost m k xs)
      (store i c (ones (k+m)) ((templateWord k xs).reverse ++ r) o (ones (h+xs.length))) := by
  have ht := template_exec xs k i c r o (ones h) oracle
  have hb := literal_exec (o := oracle)
    (store i c (ones k) ((templateWord k xs).reverse ++ r) o (ones h)) base (ones m)
  simp only [ones_len,store_base,upd_base,ones_add] at hb
  have hc := literal_exec (o := oracle)
    (store i c (ones (m+k)) ((templateWord k xs).reverse ++ r) o (ones h)) clauses (ones xs.length)
  simp only [ones_len,store_clauses,upd_clauses,ones_add] at hc
  simpa [vertexBlock,vertexCost,Nat.add_comm] using Executes.seq ht (Executes.seq hb hc)

def loopBlock (m : ℕ) (xs : Template) : Block Tape := .loop count .skip (vertexBlock m xs)
def rowsWord (m : ℕ) (xs : Template) : ℕ → ℕ → Word
  | _,0 => []
  | k,n+1 => templateWord k xs ++ rowsWord m xs (k+m) n
def rowsCost (m : ℕ) (xs : Template) : ℕ → ℕ → ℕ
  | _,0 => 1
  | k,n+1 => 1+(vertexCost m k xs+rowsCost m xs (k+m) n)

theorem rows_exec (m : ℕ) (xs : Template) (n k h : ℕ) (i r o : Word) (oracle : Word → Option ℕ) :
    Executes oracle (loopBlock m xs) (store i (ones n) (ones k) r o (ones h)) (rowsCost m xs k n)
      (store i [] (ones (k+n*m)) ((rowsWord m xs k n).reverse ++ r) o (ones (h+n*xs.length))) := by
  induction n generalizing k h r with
  | zero =>
    have he := Executes.done (o := oracle) (a := Block.skip) (b := vertexBlock m xs)
      (s := store i [] (ones k) r o (ones h)) (t := count) rfl
    simpa [loopBlock,rowsCost,rowsWord] using he
  | succ n ih =>
    have hh := vertex_exec m k xs i (ones n) r o h oracle
    have hr := ih (k+m) (h+xs.length) ((templateWord k xs).reverse ++ r)
    have he := Executes.loopOne (o := oracle) (a := Block.skip)
      (t := count) (s := store i (ones (n+1)) (ones k) r o (ones h))
      (w := ones n) (by simp only [store_count,ones_succ]) (by simpa only [upd_count] using hh) hr
    convert he using 1
    simp [loopBlock,rowsCost,rowsWord,List.reverse_append,List.append_assoc,
        Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


def finishBlock : Block Tape :=
  .seq (.move rev out) (.seq (.push out false)
    (.seq (.move clauses out) (.seq (.push out false) (.move base out))))
def finishCost (b h : ℕ) (w : Word) : ℕ := 2*w.length+1+(1+(2*h+1+(1+(2*b+1))))

theorem finish_exec (b h : ℕ) (i w : Word) (oracle : Word → Option ℕ) :
    Executes oracle finishBlock (store i [] (ones b) w.reverse [] (ones h)) (finishCost b h w)
      (store i [] [] [] (unary b ++ unary h ++ w) []) := by
  have h₁ := move_exec (o := oracle) rev out (by decide) w.reverse
    (store i [] (ones b) w.reverse [] (ones h)) rfl
  simp only [List.length_reverse,store_out,upd_rev,upd_out,List.reverse_reverse,List.append_nil] at h₁
  have h₂ := Executes.push (o := oracle) out false (store i [] (ones b) [] w (ones h))
  simp only [store_out,upd_out] at h₂
  have h₃ := move_exec (o := oracle) clauses out (by decide) (ones h)
    (store i [] (ones b) [] (false::w) (ones h)) rfl
  simp only [ones_len,ones_rev,store_out,upd_clauses,upd_out] at h₃
  have h₄ := Executes.push (o := oracle) out false (store i [] (ones b) [] (ones h ++ false::w) [])
  simp only [store_out,upd_out] at h₄
  have h₅ := move_exec (o := oracle) base out (by decide) (ones b)
    (store i [] (ones b) [] (false::(ones h ++ false::w)) []) rfl
  simp only [ones_len,ones_rev,store_out,upd_base,upd_out] at h₅
  have he := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ h₅)))
  simpa only [finishBlock,finishCost,unary,ones,List.append_assoc,List.singleton_append,List.cons_append] using he

def generator (m : ℕ) (xs : Template) : Block Tape :=
  .seq (.token input count flag) (.seq (loopBlock m xs) finishBlock)
def resultWord (m : ℕ) (xs : Template) (n : ℕ) : Word :=
  unary (n*m) ++ unary (n*xs.length) ++ rowsWord m xs 0 n
def generatorCost (m : ℕ) (xs : Template) (n : ℕ) : ℕ :=
  4*n+5+(rowsCost m xs 0 n+finishCost (n*m) (n*xs.length) (rowsWord m xs 0 n))

theorem generator_exec (m : ℕ) (xs : Template) (n : ℕ) (tail : Word) (oracle : Word → Option ℕ) :
    Executes oracle (generator m xs) (store (unary n ++ tail) [] [] [] [] []) (generatorCost m xs n)
      (store tail [] [] [] (resultWord m xs n) []) := by
  have h₁ := token_exec (o := oracle) input count flag (by decide) (by decide) (by decide)
    n tail (store (unary n ++ tail) [] [] [] [] []) rfl rfl
  simp only [upd_input,store_count,List.append_nil,upd_count] at h₁
  have h₂ := rows_exec m xs n 0 0 tail [] [] oracle
  simp only [ones_zero,Nat.zero_add,List.append_nil] at h₂
  have h₃ := finish_exec (n*m) (n*xs.length) tail (rowsWord m xs 0 n) oracle
  exact Executes.seq h₁ (Executes.seq h₂ h₃)

noncomputable def machine (m : ℕ) (xs : Template) : Machine := (generator m xs).machine input out

theorem machine_execute (m : ℕ) (xs : Template) (n : ℕ) (tail : Word) (oracle : Word → Option ℕ) :
    (machine m xs).execute oracle (generatorCost m xs n+1) (unary n ++ tail) =
      some (resultWord m xs n) := by
  have hs : store (unary n ++ tail) [] [] [] [] [] =
      update (fun _ => []) input (unary n ++ tail) := by
    funext t; cases t <;> simp [store]
  have he := generator_exec m xs n tail oracle
  rw [hs] at he
  exact he.machine


theorem litsCost_bound (xs : List (ℕ × Bool)) (k : ℕ) :
    litsCost k xs ≤ (k+1)*litsCost 0 xs := by
  induction xs with
  | nil => simp [litsCost]
  | cons a as ih =>
    simp only [litsCost] at *
    nlinarith

theorem templateCost_bound (xs : Template) (k : ℕ) :
    templateCost k xs ≤ (k+1)*templateCost 0 xs := by
  induction xs with
  | nil => simp [templateCost]
  | cons a as ih =>
    have hl := litsCost_bound a k
    simp only [templateCost,clauseCost] at *
    nlinarith

def rowBound (m : ℕ) (xs : Template) : ℕ := (m+1)*templateCost 0 xs+m+xs.length+3

theorem rowsCost_bound (m : ℕ) (xs : Template) (n k : ℕ) :
    rowsCost m xs k n ≤ (n+1)*(templateCost 0 xs*(k+n*m+1)+m+xs.length+3) := by
  induction n generalizing k with
  | zero => simp [rowsCost]
  | succ n ih =>
    have hi := ih (k+m)
    have ht := templateCost_bound xs k
    have ht' : templateCost k xs ≤ templateCost 0 xs*(k+(n+1)*m+1) := by
      calc
        _ ≤ templateCost 0 xs*(k+1) := by simpa only [Nat.mul_comm] using ht
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    simp only [rowsCost,vertexCost,Nat.succ_mul] at *
    nlinarith only [hi,ht']

theorem litsWord_length (xs : List (ℕ × Bool)) (k : ℕ) :
    (litsWord k xs).length ≤ litsCost k xs := by
  induction xs with
  | nil => simp [litsWord,litsCost]
  | cons a as ih =>
    simp only [litsWord,List.flatMap_cons,List.length_append,litWord,unary,
      List.length_replicate,List.length_singleton,litsCost] at *
    omega

theorem templateWord_length (xs : Template) (k : ℕ) :
    (templateWord k xs).length ≤ templateCost k xs := by
  induction xs with
  | nil => simp [templateWord,templateCost]
  | cons a as ih =>
    have hl := litsWord_length a k
    simp only [templateWord,List.flatMap_cons,List.length_append,clauseWord,unary,
      List.length_replicate,List.length_singleton,templateCost,clauseCost] at *
    omega

theorem rowsWord_length (m : ℕ) (xs : Template) (n k : ℕ) :
    (rowsWord m xs k n).length ≤ rowsCost m xs k n := by
  induction n generalizing k with
  | zero => simp [rowsWord,rowsCost]
  | succ n ih =>
    have hi := ih (k+m)
    have ht := templateWord_length xs k
    simp only [rowsWord,List.length_append,rowsCost,vertexCost]
    omega

def quadraticConstant (m : ℕ) (xs : Template) : ℕ :=
  3*rowBound m xs+2*m+2*xs.length+11

theorem generatorCost_bound (m : ℕ) (xs : Template) (n : ℕ) :
    generatorCost m xs n+1 ≤ quadraticConstant m xs*(n+1)^2 := by
  have hr := rowsCost_bound m xs n 0
  have hl := rowsWord_length m xs n 0
  have hb : rowsCost m xs 0 n ≤ rowBound m xs*(n+1)^2 := by
    have hm : n*m+1 ≤ (m+1)*(n+1) := by nlinarith
    have hm' := Nat.mul_le_mul_left (templateCost 0 xs) hm
    have hz : m+xs.length+3 ≤ (m+xs.length+3)*(n+1) := by nlinarith
    have hc : templateCost 0 xs*(n*m+1)+m+xs.length+3 ≤ rowBound m xs*(n+1) := by
      unfold rowBound
      nlinarith only [hm',hz]
    have hmul := Nat.mul_le_mul_left (n+1) hc
    nlinarith only [hr,hmul]
  have hn : n ≤ (n+1)^2 := by nlinarith
  have h1 : 1 ≤ (n+1)^2 := by nlinarith
  have hm := Nat.mul_le_mul_left (2*m) hn
  have ht := Nat.mul_le_mul_left (2*xs.length) hn
  have h4 := Nat.mul_le_mul_left 4 hn
  have h11 := Nat.mul_le_mul_left 11 h1
  unfold generatorCost finishCost quadraticConstant
  nlinarith only [hb,hl,hm,ht,h4,h11]

end HomHardness.TemplateMachine
