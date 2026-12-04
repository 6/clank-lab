import HomBlockToken
import Mathlib.Tactic.DeriveFintype

/-! A primitive word-stack scan for diagonal entries of a graph's adjacency list. -/
namespace HomLoopScan
open HomHardness HomHardness.Blocks Function

inductive R | src | rows | left | right | flag | found | saved
  deriving DecidableEq, Fintype
open R

abbrev ones (n : ℕ) : Word := List.replicate n true

def st (w : Word) (r x : ℕ) (y : Word) (f : ℕ) (orig : Word) : Store R
  | src => w | rows => ones r | left => ones x | right => y
  | flag => [] | found => ones f | saved => orig

private theorem st_eq {u v : Store R}
    (h₀ : u src=v src) (h₁ : u rows=v rows) (h₂ : u left=v left)
    (h₃ : u right=v right) (h₄ : u flag=v flag) (h₅ : u found=v found)
    (h₆ : u saved=v saved) : u=v := by
  funext j; cases j <;> assumption

def eat : Word → Word
  | [] => [false]
  | false :: t => false :: t
  | true :: t => t

def cancel : ℕ → Word → Word
  | 0, y => y
  | x+1, y => cancel x (eat y)

theorem cancel_false (x : ℕ) : cancel x [false]=[false] := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem cancel_eq_nil (x y : ℕ) : cancel x (ones y)=[] ↔ x=y := by
  induction x generalizing y with
  | zero => cases y <;> simp [cancel,ones,List.replicate_succ]
  | succ x ih =>
    cases y with
    | zero => simp [cancel,ones,eat,cancel_false]
    | succ y => simpa [cancel,ones,List.replicate_succ,eat] using ih y

theorem cancel_len (x : ℕ) (y : Word) : (cancel x y).length ≤ x+y.length := by
  induction x generalizing y with
  | zero => simp [cancel]
  | succ x ih =>
    have he : (eat y).length ≤ y.length+1 := by
      cases y with
      | nil => decide
      | cons b t =>
        cases b <;> simp [eat]
        omega
    have hi := ih (eat y)
    change (cancel x (eat y)).length ≤ x+1+y.length
    omega

def consume : Block R := .branch right (.push right false) (.push right false) .skip

def sweep : Block R := .loop left .skip consume

def finish : Block R := .branch right (.push found true) (.erase right) (.erase right)

def check : Block R := .seq sweep finish

variable {o : Word → Option ℕ}

theorem consume_exec (w : Word) (r x : ℕ) (y : Word) (f : ℕ) (orig : Word) :
    Executes o consume (st w r x y f orig) 2 (st w r x (eat y) f orig) := by
  cases y with
  | nil =>
    refine Executes.empty (t:=right) (f:=1) rfl ?_
    convert Executes.push (o:=o) right false (st w r x [] f orig) using 1
    apply st_eq <;> rfl
  | cons b t =>
    cases b with
    | false =>
      refine Executes.zero (t:=right) (f:=1) rfl ?_
      convert Executes.push (o:=o) right false (update (st w r x (false::t) f orig) right t) using 1
      apply st_eq <;> rfl
    | true =>
      refine Executes.one (t:=right) (f:=1) rfl ?_
      convert Executes.skip (o:=o) (update (st w r x (true::t) f orig) right t) using 1
      apply st_eq <;> rfl

theorem sweep_exec (w : Word) (r x : ℕ) (y : Word) (f : ℕ) (orig : Word) :
    Executes o sweep (st w r x y f orig) (3*x+1) (st w r 0 (cancel x y) f orig) := by
  induction x generalizing y with
  | zero => exact Executes.done rfl
  | succ x ih =>
    have hs : (st w r (x+1) y f orig) left = true :: ones x := List.replicate_succ ..
    have hu : update (st w r (x+1) y f orig) left (ones x)=st w r x y f orig := by
      apply st_eq <;> rfl
    have hb := consume_exec (o:=o) w r x y f orig
    rw [← hu] at hb
    have he := Executes.loopOne (a:=Block.skip) hs hb (ih (eat y))
    convert he using 1
    omega

def finishCost : Word → ℕ
  | [] => 2 | _::t => 2+2*t.length

theorem finish_exec (w : Word) (r : ℕ) (y : Word) (f : ℕ) (orig : Word) :
    Executes o finish (st w r 0 y f orig) (finishCost y)
      (st w r 0 [] (if y=[] then f+1 else f) orig) := by
  cases y with
  | nil =>
    refine Executes.empty (t:=right) (f:=1) rfl ?_
    convert Executes.push (o:=o) found true (st w r 0 [] f orig) using 1
    apply st_eq <;> try rfl
  | cons b t =>
    have hs := erase_exec (o:=o) right t (update (st w r 0 (b::t) f orig) right t) (by simp)
    have hu : update (update (st w r 0 (b::t) f orig) right t) right []=st w r 0 [] f orig := by
      apply st_eq <;> rfl
    rw [hu] at hs
    cases b with
    | false =>
      have he := Executes.zero (a:=Block.push found true) (c:=Block.erase right)
        (show st w r 0 (false::t) f orig right=false::t from rfl) hs
      convert he using 1
      simp [finishCost]
      omega
    | true =>
      have he := Executes.one (a:=Block.push found true) (b:=Block.erase right)
        (show st w r 0 (true::t) f orig right=true::t from rfl) hs
      convert he using 1
      simp [finishCost]
      omega

def mark (x y : ℕ) := if x=y then 1 else 0

def cost (x y : ℕ) := 4*x+5+(4*y+5)+(3*x+1+finishCost (cancel x (ones y)))

def pair : Block R := .seq (.seq (.token src left flag) (.token src right flag)) check

def entry (e : ℕ × ℕ) := unary e.1 ++ unary e.2

theorem pair_exec (w : Word) (r x y f : ℕ) (orig : Word) :
    Executes o pair (st (entry (x,y)++w) r 0 [] f orig) (cost x y)
      (st w r 0 [] (f+mark x y) orig) := by
  let s := st (entry (x,y)++w) r 0 [] f orig
  have ha := token_exec (o:=o) src left flag (by decide) (by decide) (by decide) x (unary y++w) s
    (by simp [s,st,entry,List.append_assoc]) rfl
  have hua : update (update s src (unary y++w)) left (ones x ++ s left)=st (unary y++w) r x [] f orig := by
    apply st_eq <;> simp [s,st,Function.update]
  rw [hua] at ha
  let u := st (unary y++w) r x [] f orig
  have hb := token_exec (o:=o) src right flag (by decide) (by decide) (by decide) y w u rfl rfl
  have hub : update (update u src w) right (ones y ++ u right)=st w r x (ones y) f orig := by
    apply st_eq <;> simp [u,st,Function.update]
  rw [hub] at hb
  have hc := sweep_exec (o:=o) w r x (ones y) f orig
  have hd := finish_exec (o:=o) w r (cancel x (ones y)) f orig
  have hh : (if cancel x (ones y)=[] then f+1 else f)=f+mark x y := by
    rw [if_congr (cancel_eq_nil x y) rfl rfl]
    split <;> simp_all [mark]
  rw [hh] at hd
  exact Executes.seq (Executes.seq ha hb) (Executes.seq hc hd)

theorem cost_le (x y : ℕ) : cost x y ≤ 10*(x+y+2) := by
  have h := cancel_len x (ones y)
  simp only [ones,List.length_replicate] at h
  have hf : ∀ w : Word, finishCost w ≤ 2+2*w.length := by
    intro w; cases w <;> simp [finishCost]
  have hh := hf (cancel x (ones y))
  unfold cost
  simp only [ones] at hh ⊢
  omega

def count : List (ℕ × ℕ) → ℕ
  | [] => 0 | e::es => mark e.1 e.2 + count es

def scanCost : List (ℕ × ℕ) → ℕ
  | [] => 1 | e::es => 1+(cost e.1 e.2+scanCost es)

def scan : Block R := .loop rows .skip pair

theorem scan_exec (es : List (ℕ × ℕ)) (f : ℕ) (orig : Word) :
    Executes o scan (st (es.flatMap entry) es.length 0 [] f orig) (scanCost es)
      (st [] 0 0 [] (f+count es) orig) := by
  induction es generalizing f with
  | nil => simpa [count,scanCost] using (Executes.done (o:=o) (a:=Block.skip) (b:=pair)
      (show st [] 0 0 [] f orig rows=[] from rfl))
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have hr : st (((x,y)::es).flatMap entry) ((x,y)::es).length 0 [] f orig rows=
        true :: ones es.length := List.replicate_succ ..
    have hu : update (st (((x,y)::es).flatMap entry) ((x,y)::es).length 0 [] f orig) rows
        (ones es.length)=st (entry (x,y)++es.flatMap entry) es.length 0 [] f orig := by
      apply st_eq <;> rfl
    have hb := pair_exec (o:=o) (es.flatMap entry) es.length x y f orig
    rw [←hu] at hb
    simpa [scanCost,count,Nat.add_assoc] using Executes.loopOne (a:=Block.skip) hr hb (ih (f+mark x y))

theorem scanCost_le (es : List (ℕ × ℕ)) : scanCost es ≤ 11*(es.flatMap entry).length+1 := by
  induction es with
  | nil => simp [scanCost]
  | cons e es ih =>
    have h := cost_le e.1 e.2
    simp [scanCost,entry,unary] at *
    omega

end HomLoopScan
#print axioms HomLoopScan.scan_exec
#print axioms HomLoopScan.scanCost_le
