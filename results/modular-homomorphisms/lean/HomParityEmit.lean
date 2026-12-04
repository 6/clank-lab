import HomUndirectedReach
set_option maxRecDepth 4096
namespace HomPhysicalParity
open HomHardness HomHardness.Blocks Function

def doubleDrain : Block (Fin 16) := .loop 12 .skip (.seq (.push 6 true) (.push 6 true))

theorem doubleDrain_exec (o:Word→Option ℕ) (k:ℕ) (s:Store (Fin 16))
    (hc:s 12=List.replicate k true) :
    Executes o doubleDrain s (3*k+1)
      (update (update s 12 []) 6 (List.replicate (2*k) true++s 6)) := by
  induction k generalizing s with
  | zero =>
    have hout:update (update s 12 []) 6 (s 6)=s := by simp only [List.replicate_zero] at hc; rw [←hc]; simp
    simpa [doubleDrain,hout] using (Executes.done (o:=o)
      (a:=Block.skip) (b:=Block.seq (.push 6 true) (.push 6 true)) hc)
  | succ k ih =>
    let a:=update s 12 (List.replicate k true)
    let b:=update a 6 (true::s 6)
    let c:=update b 6 (true::true::s 6)
    have h₁:Executes o (.push (6:Fin 16) true) a 1 b := by
      simpa [b,a] using Executes.push (o:=o) (6:Fin 16) true a
    have h₂:Executes o (.push (6:Fin 16) true) b 1 c := by
      simpa [c,b] using Executes.push (o:=o) (6:Fin 16) true b
    have hr:=ih c (by simp [c,b,a])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.replicate_succ] using hc) (Executes.seq h₁ h₂) hr
    have hout:update (update c 12 []) 6 (List.replicate (2*k) true++c 6)=
        update (update s 12 []) 6 (List.replicate (2*(k+1)) true++s 6) := by
      funext j
      fin_cases j <;> simp [c,b,a,Nat.mul_add,List.replicate_add,List.append_assoc]
    rw [hout] at he
    convert he using 1; omega

def doubleCopy (a:Fin 16) : Block (Fin 16) :=
  .seq (.copy a 12 14) doubleDrain

theorem doubleCopy_exec (o:Word→Option ℕ) (a:Fin 16) (k:ℕ) (s:Store (Fin 16))
    (ha12:a≠12) (ha14:a≠14)
    (hc:s a=List.replicate k true) (h12:s 12=[]) (h14:s 14=[]) :
    Executes o (doubleCopy a) s (8*k+3)
      (update s 6 (List.replicate (2*k) true++s 6)) := by
  let b:=update s 12 (List.replicate k true)
  have h₁:Executes o (.copy a 12 14) s (5*k+2) b := by
    simpa [b,hc,h12] using copy_exec (o:=o) a 12 14 ha12 ha14 (by decide) s h14
  have h₂:=doubleDrain_exec o k b (by simp [b])
  have hout:update (update b 12 []) 6 (List.replicate (2*k) true++b 6)=
      update s 6 (List.replicate (2*k) true++s 6) := by
    funext j
    by_cases h:j=6 <;> by_cases h':j=12 <;> (try subst j) <;> simp_all [b]
  rw [hout] at h₂
  convert Executes.seq h₁ h₂ using 1; omega

inductive Atom where
| bit (b:Bool)
| left
| right
deriving DecidableEq

def Atom.block : Atom→Block (Fin 16)
| .bit b=>.push 6 b
| .left=>doubleCopy 2
| .right=>doubleCopy 3

def Atom.word (i j:ℕ) : Atom→Word
| .bit b=>[b]
| .left=>List.replicate (2*i) true
| .right=>List.replicate (2*j) true

def Atom.cost (i j:ℕ) : Atom→ℕ
| .bit _=>1
| .left=>8*i+3
| .right=>8*j+3

theorem atom_exec (o:Word→Option ℕ) (a:Atom) (i j:ℕ) (s:Store (Fin 16))
    (h2:s 2=List.replicate i true) (h3:s 3=List.replicate j true)
    (h12:s 12=[]) (h14:s 14=[]) :
    Executes o a.block s (a.cost i j) (update s 6 (a.word i j++s 6)) := by
  cases a with
  | bit b=>simpa [Atom.block,Atom.word,Atom.cost] using Executes.push (o:=o) (6:Fin 16) b s
  | left=>exact doubleCopy_exec o 2 i s (by decide) (by decide) h2 h12 h14
  | right=>exact doubleCopy_exec o 3 j s (by decide) (by decide) h3 h12 h14

def emit : List Atom→Block (Fin 16)
| []=>.skip
| a::as=>.seq a.block (emit as)
def emitWord (i j:ℕ) (as:List Atom):Word := as.reverse.flatMap (Atom.word i j)
def emitCost (i j:ℕ) (as:List Atom):ℕ := (as.map (Atom.cost i j)).sum+1

theorem emit_exec (o:Word→Option ℕ) (as:List Atom) (i j:ℕ) (s:Store (Fin 16))
    (h2:s 2=List.replicate i true) (h3:s 3=List.replicate j true)
    (h12:s 12=[]) (h14:s 14=[]) :
    Executes o (emit as) s (emitCost i j as) (update s 6 (emitWord i j as++s 6)) := by
  induction as generalizing s with
  | nil=>simpa [emit,emitCost,emitWord] using Executes.skip (o:=o) s
  | cons a as ih=>
    let b:=update s 6 (a.word i j++s 6)
    have h₁:=atom_exec o a i j s h2 h3 h12 h14
    have h₂:=ih b (by simp [b,h2]) (by simp [b,h3])
      (by simp [b,h12]) (by simp [b,h14])
    have hout:update b 6 (emitWord i j as++b 6)=
        update s 6 (emitWord i j (a::as)++s 6) := by
      simp [b,emitWord,List.flatMap_append,List.append_assoc]
    rw [hout] at h₂
    simpa [emit,emitCost,Nat.add_assoc] using Executes.seq h₁ h₂

def pairOps : List Atom :=
  [.bit false,.right,.bit false,.bit true,.left,
   .bit false,.bit true,.right,.bit false,.left]

theorem pair_word (i j:ℕ) :
    emitWord i j pairOps=
      unary (2*i)++unary (2*j+1)++unary (2*i+1)++unary (2*j) := by
  simp [emitWord,pairOps,Atom.word,unary,List.replicate_succ',List.append_assoc]

theorem pair_cost (i j:ℕ) : emitCost i j pairOps=16*(i+j)+19 := by
  simp [emitCost,pairOps,Atom.cost]; omega
end HomPhysicalParity
#print axioms HomPhysicalParity.emit_exec
