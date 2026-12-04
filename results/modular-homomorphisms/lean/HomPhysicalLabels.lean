import HomBlockUnary
import HomDigitLabels

namespace HomDigitLabels.Physical

open HomHardness HomHardness.Blocks Function
variable {b : ℕ} {o : Word → Option ℕ}

inductive Tape (b : ℕ)
  | x | boundary (j : Fin b) | output | left | right | temp
  deriving DecidableEq, Fintype

def ones (n : ℕ) : Word := List.replicate n true

@[simp] theorem ones_length (n : ℕ) : (ones n).length=n := by simp [ones]
@[simp] theorem ones_reverse (n : ℕ) : (ones n).reverse=ones n := by simp [ones]
@[simp] theorem ones_drop (x y : ℕ) : (ones x).drop y=ones (x-y) := by simp [ones]

/-- Working counters are destroyed and restored to empty by every summand. -/
def state (x : ℕ) (c : Fin b → ℕ) (w : Word) (l r : ℕ) : Store (Tape b)
  | .x => ones x
  | .boundary j => ones (c j)
  | .output => w
  | .left => ones l
  | .right => ones r
  | .temp => []

def diff (sourceA sourceB : Tape b) : Block (Tape b) :=
  .seq (.copy sourceA .left .temp) (.seq (.copy sourceB .right .temp) (.dropBy .right .left))

theorem diff_exec (x : ℕ) (c : Fin b → ℕ) (w : Word) (j : Fin b)
    (a d : Tape b) (m n : ℕ) (ha : a=.x ∨ a=.boundary j)
    (hd : d=.x ∨ d=.boundary j)
    (hm : state x c w 0 0 a=ones m) (hn : state x c w 0 0 d=ones n) :
    Executes o (diff a d) (state x c w 0 0) ((5*m+2)+((5*n+2)+(3*n+1)))
      (state x c w (m-n) 0) := by
  let s := state x c w 0 0
  have hcopy₁ := copy_exec (o := o) a Tape.left Tape.temp
    (by rcases ha with rfl|rfl <;> simp) (by rcases ha with rfl|rfl <;> simp)
    (by intro he; cases he) s (by rfl)
  have h₁ : Executes o (.copy a .left .temp) s (5*m+2) (state x c w m 0) := by
    change s a=ones m at hm
    rw [hm, ones_length] at hcopy₁
    convert hcopy₁ using 1
    funext k; cases k <;> simp [s,state,ones]
  have hn' : state x c w m 0 d=ones n := by
    rcases hd with rfl|rfl <;> exact hn
  have hcopy₂ := copy_exec (o := o) d Tape.right Tape.temp
    (by rcases hd with rfl|rfl <;> simp) (by rcases hd with rfl|rfl <;> simp)
    (by intro he; cases he) (state x c w m 0) (by rfl)
  have h₂ : Executes o (.copy d .right .temp) (state x c w m 0) (5*n+2)
      (state x c w m n) := by
    rw [hn',ones_length] at hcopy₂
    convert hcopy₂ using 1
    funext k; cases k <;> simp [state,ones]
  have hdrop := dropBy_exec (o := o) (Tape.right : Tape b) Tape.left (by intro he; cases he)
    (ones n) (state x c w m n) rfl
  have h₃ : Executes o (.dropBy .right .left) (state x c w m n) (3*n+1)
      (state x c w (m-n) 0) := by
    rw [ones_length] at hdrop
    convert hdrop using 1
    funext k; cases k <;> simp [state,ones]
  exact Executes.seq h₁ (Executes.seq h₂ h₃)

def positiveTerm (j : Fin b) : Block (Tape b) :=
  .seq (diff .x (.boundary j)) (.move .left .output)

def cutTerm (j : Fin b) : Block (Tape b) :=
  .seq (diff (.boundary j) .x)
    (.branch .left (.push .output true) (.erase .left) (.erase .left))

def termFuel (x y : ℕ) := (5*x+2)+((5*y+2)+(3*y+1))

def posFuel (x y : ℕ) := termFuel x y + (2*(x-y)+1)
def cutFuel (x y : ℕ) := termFuel y x + if y≤x then 2 else 2*((y-x)-1)+2

theorem positiveTerm_exec (x : ℕ) (c : Fin b → ℕ) (w : Word) (j : Fin b) :
    Executes o (positiveTerm j) (state x c w 0 0) (posFuel x (c j))
      (state x c (ones (x-c j) ++ w) 0 0) := by
  have hd := diff_exec (o := o) x c w j .x (.boundary j) x (c j)
    (.inl rfl) (.inr rfl) rfl rfl
  have hmove := move_exec (o := o) (Tape.left : Tape b) Tape.output (by intro he; cases he)
    (ones (x-c j)) (state x c w (x-c j) 0) rfl
  have hm : Executes o (.move .left .output) (state x c w (x-c j) 0)
      (2*(x-c j)+1) (state x c (ones (x-c j) ++ w) 0 0) := by
    rw [ones_length,ones_reverse] at hmove
    convert hmove using 1
    funext k; cases k <;> simp [state,ones]
  exact Executes.seq hd hm

theorem cutTerm_exec (x : ℕ) (c : Fin b → ℕ) (w : Word) (j : Fin b) :
    Executes o (cutTerm j) (state x c w 0 0) (cutFuel x (c j))
      (state x c (ones (if c j≤x then 1 else 0) ++ w) 0 0) := by
  have hd := diff_exec (o := o) x c w j (.boundary j) .x (c j) x
    (.inr rfl) (.inl rfl) rfl rfl
  by_cases h : c j≤x
  · have hz : c j-x=0 := by omega
    rw [hz] at hd
    have hp := Executes.push (o := o) Tape.output true (state x c w 0 0)
    have he : Executes o (.push .output true) (state x c w 0 0) 1
        (state x c (true::w) 0 0) := by
      convert hp using 1
      funext k; cases k <;> simp [state,ones]
    have hb := Executes.empty (t := Tape.left) (b := Block.erase .left)
      (c := Block.erase .left) (show state x c w 0 0 .left=[] by rfl) he
    simpa only [cutTerm,cutFuel,termFuel,if_pos h,ones,List.replicate_one,List.singleton_append]
      using Executes.seq hd hb
  · have hz : c j-x=(c j-x-1)+1 := by omega
    let n := c j-x-1
    have hs : state x c w (c j-x) 0 .left = true::ones n := by
      change ones (c j-x)=_
      conv_lhs => rw [hz]
      simp [ones,n,List.replicate_succ]
    let s := update (state x c w (c j-x) 0) Tape.left (ones n)
    have herase := erase_exec (o := o) (Tape.left : Tape b) (ones n) s (by simp [s])
    have he : Executes o (.erase .left) s (2*n+1) (state x c w 0 0) := by
      rw [ones_length] at herase
      convert herase using 1
      funext k; cases k <;> simp [s,state,ones]
    have hb := Executes.one (a := Block.push .output true) (b := Block.erase .left) hs he
    have hf : 1+(2*n+1)=2*n+2 := by omega
    rw [hf] at hb
    simpa only [cutTerm,cutFuel,termFuel,if_neg h,ones,List.replicate_zero,List.nil_append,n]
      using Executes.seq hd hb

end HomDigitLabels.Physical

#print axioms HomDigitLabels.Physical.positiveTerm_exec
#print axioms HomDigitLabels.Physical.cutTerm_exec
