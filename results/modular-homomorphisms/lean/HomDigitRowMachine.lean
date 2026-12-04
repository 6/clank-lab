import HomLabelProgram
import HomBlockFrame
import HomBlockToken
import HomRelCode

namespace HomDigitLabels.RowMachine
open HomHardness HomHardness.Blocks Function
open HomDigitLabels.Physical (Tape ones fuel)

inductive ControlTape
  | source | flag | remaining
  deriving DecidableEq, Fintype

abbrev Bank (b : ℕ) := Tape b ⊕ ControlTape

def embed {b : ℕ} : Tape b → Bank b := Sum.inl

def store {b : ℕ} (x : ℕ) (c : Fin b → ℕ) (w src : Word) (r : ℕ) : Store (Bank b)
  | .inl t => HomDigitLabels.Physical.state x c w 0 0 t
  | .inr .source => src
  | .inr .flag => []
  | .inr .remaining => ones r

def one {b : ℕ} (i : Fin (b+1)) : Block (Bank b) :=
  .seq (.token (.inr .source) (embed .x) (.inr .flag))
    (.seq ((HomDigitLabels.Physical.program i).reindex embed)
       (.seq (.erase (embed .x)) (.push (embed .output) false)))

def tokenFuel (c : ℕ → ℕ) (b i x : ℕ) :=
  (4*x+5)+(fuel c x b i+((2*x+1)+1))

theorem one_exec {b : ℕ} {o : Word → Option ℕ} (i : Fin (b+1)) (x : ℕ)
    (c : ℕ → ℕ) (w tail : Word) (r : ℕ) :
    Executes o (one i) (store 0 (fun j : Fin b => c j) w (unary x ++ tail) r)
      (tokenFuel c b i x) (store 0 (fun j : Fin b => c j)
        ((unary (base c b x+cuts c x i)).reverse ++ w) tail r) := by
  let u : Fin b → ℕ := fun j => c j
  let val := base c b x+cuts c x i
  have ht := token_exec (o := o) (Sum.inr ControlTape.source : Bank b) (embed Tape.x)
    (.inr .flag) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    x tail (store 0 u w (unary x ++ tail) r) rfl rfl
  have h₁ : Executes o (.token (.inr .source) (embed .x) (.inr .flag))
      (store 0 u w (unary x ++ tail) r) (4*x+5) (store x u w tail r) := by
    convert ht using 1
    funext t; rcases t with t|t <;> cases t <;> simp [embed,store,HomDigitLabels.Physical.state,ones]
  let frame := store x u w tail r
  have hp := (HomDigitLabels.Physical.program_exec (o := o) c x i w).reindex
    embed Sum.inl_injective frame
  have expand (v : Word) : extend embed (HomDigitLabels.Physical.state x u v 0 0) frame =
      store x u v tail r := by
    funext t
    cases t with
    | inl a => exact Sum.inl_injective.extend_apply _ _ a
    | inr a =>
      have hn : ¬∃ t : Tape b, embed t = Sum.inr a := by simp [embed]
      rw [extend_apply' _ _ _ hn]
      cases a <;> rfl
  have h₂ : Executes o ((HomDigitLabels.Physical.program i).reindex embed) (store x u w tail r)
      (fuel c x b i) (store x u (ones val ++ w) tail r) := by
    change Executes _ _ (extend embed (HomDigitLabels.Physical.state x u w 0 0) frame) _
      (extend embed (HomDigitLabels.Physical.state x u (ones val ++ w) 0 0) frame) at hp
    simpa only [expand] using hp
  have he := erase_exec (o := o) (embed (Tape.x : Tape b)) (ones x)
    (store x u (ones val ++ w) tail r) rfl
  have h₃ : Executes o (.erase (embed .x)) (store x u (ones val ++ w) tail r) (2*x+1)
      (store 0 u (ones val ++ w) tail r) := by
    rw [HomDigitLabels.Physical.ones_length] at he
    convert he using 1
    funext t; rcases t with t|t <;> cases t <;> simp [embed,store,HomDigitLabels.Physical.state,ones]
  have hb := Executes.push (o := o) (embed (Tape.output : Tape b)) false
    (store 0 u (ones val ++ w) tail r)
  have h₄ : Executes o (.push (embed .output) false) (store 0 u (ones val ++ w) tail r) 1
      (store 0 u ((unary val).reverse ++ w) tail r) := by
    convert hb using 1
    funext t; rcases t with t|t <;> cases t <;>
      simp [embed,store,HomDigitLabels.Physical.state,ones,unary]
  exact Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

def copiesOf {T : Type} (P : Block T) : ℕ → Block T
  | 0 => .skip
  | k+1 => .seq P (copiesOf P k)

def sourceWord (xs : List ℕ) : Word := xs.flatMap unary
def imageWord (c : ℕ → ℕ) (b i : ℕ) (xs : List ℕ) : Word :=
  xs.flatMap fun x => unary (base c b x+cuts c x i)

theorem row_exec {b : ℕ} {o : Word → Option ℕ} (i : Fin (b+1)) (c : ℕ → ℕ)
    (xs : List ℕ) (w tail : Word) (r : ℕ) :
    Executes o (copiesOf (one i) xs.length)
      (store 0 (fun j : Fin b => c j) w (sourceWord xs ++ tail) r)
      ((xs.map (tokenFuel c b i)).sum+1)
      (store 0 (fun j : Fin b => c j) ((imageWord c b i xs).reverse ++ w) tail r) := by
  induction xs generalizing w with
  | nil => simpa [copiesOf,sourceWord,imageWord] using
      (Executes.skip (o := o) (store 0 (fun j : Fin b => c j) w tail r))
  | cons x xs ih =>
    have h₁ := one_exec (o := o) i x c w (sourceWord xs ++ tail) r
    have h₂ := ih ((unary (base c b x+cuts c x i)).reverse ++ w)
    simpa [copiesOf,sourceWord,imageWord,List.append_assoc,Nat.add_assoc] using Executes.seq h₁ h₂

theorem row_cost (c : ℕ → ℕ) (b i n : ℕ) (hi : i≤b) (hc : ∀ j<b, c j≤n)
    (xs : List ℕ) (hx : ∀ x∈xs, x≤n) :
    (xs.map (tokenFuel c b i)).sum+1 ≤ xs.length*((40*b+13)*(n+1))+1 := by
  have he (x : ℕ) (h : x≤n) : tokenFuel c b i x ≤ (40*b+13)*(n+1) := by
    have := HomDigitLabels.Physical.fuel_bound c b x i n hi h hc
    unfold tokenFuel
    nlinarith
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := he x (hx x (by simp))
    have h₂ := ih (fun y hy => hx y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul xs.length]
    omega

end HomDigitLabels.RowMachine

#print axioms HomDigitLabels.RowMachine.one_exec
#print axioms HomDigitLabels.RowMachine.row_exec
#print axioms HomDigitLabels.RowMachine.row_cost
