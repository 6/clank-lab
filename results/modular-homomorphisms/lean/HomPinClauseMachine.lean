import HomRelationTableCode

namespace HomHardness.PinMachine
open Function Blocks HomHardness.TemplateMachine
abbrev Tape := Fin 8

def store (input output : Word) (base clauses remaining : ℕ) : Store Tape :=
  fun j => if j=0 then input else if j=4 then output else if j=5 then ones base
    else if j=6 then ones clauses else if j=7 then ones remaining else []
@[simp] theorem store_input (i o : Word) (b h n : ℕ) : store i o b h n 0=i := by simp [store]
@[simp] theorem store_output (i o : Word) (b h n : ℕ) : store i o b h n 4=o := by simp [store]
@[simp] theorem store_base (i o : Word) (b h n : ℕ) : store i o b h n 5=ones b := by simp [store]
@[simp] theorem store_clauses (i o : Word) (b h n : ℕ) : store i o b h n 6=ones h := by simp [store]
@[simp] theorem store_remaining (i o : Word) (b h n : ℕ) : store i o b h n 7=ones n := by simp [store]
@[simp] theorem store_counter (i o : Word) (b h n : ℕ) : store i o b h n 1=[] := by simp [store]
@[simp] theorem store_flag (i o : Word) (b h n : ℕ) : store i o b h n 2=[] := by simp [store]
@[simp] theorem store_tmp (i o : Word) (b h n : ℕ) : store i o b h n 3=[] := by simp [store]

@[simp] theorem update_input (i o w : Word) (b h n : ℕ) : update (store i o b h n) 0 w=store w o b h n := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_output (i o w : Word) (b h n : ℕ) : update (store i o b h n) 4 w=store i w b h n := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_base (i o : Word) (b h n b' : ℕ) : update (store i o b h n) 5 (ones b')=store i o b' h n := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_clauses (i o : Word) (b h n h' : ℕ) : update (store i o b h n) 6 (ones h')=store i o b h' n := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_remaining (i o : Word) (b h n n' : ℕ) : update (store i o b h n) 7 (ones n')=store i o b h n' := by
  funext j; fin_cases j <;> simp [store,Function.update]

def someBlock : Block Tape :=
  .seq (.literal 4 (unary 1).reverse) (.seq (.token 0 1 2) (.seq (.move 1 4)
    (.seq (.copy 5 4 3) (.seq (.push 4 false) (.seq (.push 4 true) (.push 6 true))))))

def clauseWord (base c : ℕ) : Word := unary 1++unary (base+c)++[true]

theorem some_exec (o : Word → Option ℕ) (c base h n : ℕ) (tail output : Word) :
    Executes o someBlock (store (unary c++tail) output base h n) (6*c+5*base+14)
      (store tail ((clauseWord base c).reverse++output) base (h+1) n) := by
  have h₁ := literal_exec (o := o) (store (unary c++tail) output base h n) (4 : Tape) (unary 1).reverse
  rw [store_output,update_output] at h₁
  let out₁ := (unary 1).reverse++output
  have h₂ := token_exec (o := o) (0 : Tape) 1 2 (by decide) (by decide) (by decide) c tail
    (store (unary c++tail) out₁ base h n) (by simp) (by simp)
  simp only [update_input,store_counter,List.append_nil] at h₂
  let s₂ := update (store tail out₁ base h n) (1 : Tape) (ones c)
  have h₃ := move_exec (o := o) (1 : Tape) 4 (by decide) (ones c) s₂ (by simp [s₂])
  have hu₃ : update (update s₂ 1 []) 4 ((ones c).reverse++s₂ 4)=store tail (ones c++out₁) base h n := by
    funext j; fin_cases j <;> simp [s₂,store,Function.update,ones]
  rw [hu₃] at h₃
  let out₂ := ones c++out₁
  have h₄ := copy_exec (o := o) (5 : Tape) 4 3 (by decide) (by decide) (by decide)
    (store tail out₂ base h n) (by simp)
  simp only [store_base,store_output,update_output] at h₄
  have h₅ := Executes.push (o := o) (4 : Tape) false (store tail (ones base++out₂) base h n)
  simp only [store_output,update_output] at h₅
  have h₆ := Executes.push (o := o) (4 : Tape) true (store tail (false::(ones base++out₂)) base h n)
  simp only [store_output,update_output] at h₆
  have h₇ := Executes.push (o := o) (6 : Tape) true (store tail (true::false::(ones base++out₂)) base h n)
  have hu₇ : update (store tail (true::false::(ones base++out₂)) base h n) 6
      (true::store tail (true::false::(ones base++out₂)) base h n 6)=
      store tail ((clauseWord base c).reverse++output) base (h+1) n := by
    simp only [store_clauses]
    have hh : true::ones h=ones (h+1) := by simp [ones,List.replicate_succ]
    rw [hh,update_clauses]
    simp only [clauseWord,List.reverse_append,List.reverse_singleton,List.singleton_append,
      unary,List.reverse_cons,List.reverse_nil,List.reverse_replicate,List.nil_append,List.append_assoc,
      List.replicate_add,out₂,out₁,ones,List.cons_append]
    have hcomm : List.replicate base true++List.replicate c true=
        List.replicate c true++List.replicate base true := by
      rw [←List.replicate_add,←List.replicate_add,Nat.add_comm]
    simp only [←List.append_assoc,hcomm]
  rw [hu₇] at h₇
  have he := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq h₄ (Executes.seq h₅ (Executes.seq h₆ h₇)))))
  convert he using 1; simp [someBlock,s₂,out₁,out₂,ones,unary]; omega

def pinWord : Option ℕ → Word
  | none => [false]
  | some c => true::unary c

def pinClause (base : ℕ) : Option ℕ → Word
  | none => []
  | some c => clauseWord base c

def pinCount : Option ℕ → ℕ
  | none => 0
  | some _ => 1

def pinCost (base : ℕ) : Option ℕ → ℕ
  | none => 2
  | some c => 1+(6*c+5*base+14)

def stepBlock (m : ℕ) : Block Tape :=
  .seq (.branch 0 .skip .skip someBlock) (.literal 5 (ones m))

theorem step_exec (o : Word → Option ℕ) (m base h n : ℕ) (c : Option ℕ) (tail output : Word) :
    Executes o (stepBlock m) (store (pinWord c++tail) output base h n)
      (pinCost base c+(m+1))
      (store tail ((pinClause base c).reverse++output) (base+m) (h+pinCount c) n) := by
  have h₁ : Executes o (.branch (0 : Tape) .skip .skip someBlock)
      (store (pinWord c++tail) output base h n) (pinCost base c)
      (store tail ((pinClause base c).reverse++output) base (h+pinCount c) n) := by
    cases c with
    | none =>
      have he := Executes.zero (o := o) (t := (0 : Tape)) (a := Block.skip) (c := someBlock)
        (s := store (pinWord none++tail) output base h n) (w := tail) (by simp [pinWord])
        (by simpa only [update_input] using Executes.skip (o := o) (store tail output base h n))
      simpa [pinCost,pinClause,pinCount] using he
    | some c =>
      apply Executes.one (w := unary c++tail) (by simp [pinWord])
      simpa [pinClause,pinCount,update_input] using some_exec o c base h n tail output
  have h₂ := literal_exec (o := o)
    (store tail ((pinClause base c).reverse++output) base (h+pinCount c) n) (5 : Tape) (ones m)
  rw [store_base,ones_add,update_base] at h₂
  rw [Nat.add_comm m base] at h₂
  simpa [stepBlock,ones] using Executes.seq h₁ h₂

def pinsWord (pins : List (Option ℕ)) : Word := pins.flatMap pinWord

def pinsBody (m : ℕ) : ℕ → List (Option ℕ) → Word
  | _,[] => []
  | base,c::cs => pinClause base c++pinsBody m (base+m) cs

def pinsCost (m : ℕ) : ℕ → List (Option ℕ) → ℕ
  | _,[] => 1
  | base,c::cs => 1+(pinCost base c+(m+1)+pinsCost m (base+m) cs)

def loopBlock (m : ℕ) : Block Tape := .loop 7 .skip (stepBlock m)

theorem loop_exec (o : Word → Option ℕ) (m base h : ℕ) (pins : List (Option ℕ)) (tail output : Word) :
    Executes o (loopBlock m) (store (pinsWord pins++tail) output base h pins.length)
      (pinsCost m base pins)
      (store tail ((pinsBody m base pins).reverse++output) (base+pins.length*m)
        (h+(pins.map pinCount).sum) 0) := by
  induction pins generalizing base h output with
  | nil => simpa [loopBlock,pinsWord,pinsBody,pinsCost] using (Executes.done
      (o := o) (a := (Block.skip : Block Tape)) (b := stepBlock m) (s := store tail output base h 0) (by simp [ones]))
  | cons c cs ih =>
    have h₁ := step_exec o m base h cs.length c (pinsWord cs++tail) output
    have h₂ := ih (base+m) (h+pinCount c) ((pinClause base c).reverse++output)
    have he := Executes.loopOne (a := Block.skip) (t := (7 : Tape))
      (s := store (pinsWord (c::cs)++tail) output base h (c::cs).length)
      (w := ones cs.length) (by simp [ones,List.replicate_succ])
      (by simpa [pinsWord,List.append_assoc] using h₁) h₂
    simpa [loopBlock,pinsCost,pinsBody,List.reverse_append,List.append_assoc,Nat.add_mul,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using he

end HomHardness.PinMachine
#print axioms HomHardness.PinMachine.loop_exec
