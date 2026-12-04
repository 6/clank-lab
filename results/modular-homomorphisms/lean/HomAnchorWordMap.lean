import HomAnchorQueryCost
import HomOperational

/-! A single fixed finite-control polynomial-time compiler for the standard inverse query. -/
namespace HomAnchorAssembler
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomDenseNumbering HomAnchorDense
open HomQueryTables HomAnchorTables HomExplicitSAT
variable {sig : Signature.{0}} {n h : ℕ}

def coreConstant (T : Rows sig h) (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :=
  setupConstant h symbols+6+scheduleConstant T F symbols*(dictConstant h+1)
def machineConstant (T : Rows sig h) (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :=
  3*coreConstant T F symbols+2*dictConstant h+3

theorem core_le (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    prefixFuel S pins F symbols+(6*n+6+work S T pins F symbols) ≤
      coreConstant T F symbols*(inputSize S pins symbols+1)^3 := by
  let N := inputSize S pins symbols
  let P := (N+1)^2
  let Q := (N+1)^3
  have hp : 1≤P := by change 0 < (N+1)^2; positivity
  have hPQ : P≤Q := by dsimp [P,Q]; ring_nf; omega
  have hn : n+1≤Q := by
    have hn : n≤N := by dsimp [N]; rw [size_eq]; omega
    dsimp [Q]; ring_nf; omega
  have hz : prefixFuel S pins F symbols≤setupConstant h symbols*Q :=
    (prefix_le S pins F symbols).trans (Nat.mul_le_mul_left _ hPQ)
  have hD : (wordDict pins F).length ≤ dictConstant h * P := (dict_word_le pins F).trans (dict_le S pins F symbols)
  have hd : (wordDict pins F).length+1 ≤ (dictConstant h+1)*P := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hW := work_le S T pins F symbols N (by dsimp [N]; rw [size_eq]; omega)
  have hw : work S T pins F symbols≤scheduleConstant T F symbols*(dictConstant h+1)*Q := by
    calc
      _ ≤ scheduleConstant T F symbols*((N+1)*((wordDict pins F).length+1)) := hW
      _ ≤ scheduleConstant T F symbols*((N+1)*((dictConstant h+1)*P)) := by gcongr
      _ = _ := by dsimp [P,Q]; ring
  change _ ≤coreConstant T F symbols*Q
  simp only [coreConstant,Nat.add_mul]
  omega

theorem full_le (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    fullFuel S T pins F symbols+1 ≤ machineConstant T F symbols*(inputSize S pins symbols+1)^3 := by
  let N := inputSize S pins symbols
  let Q := (N+1)^3
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hPQ : (N+1)^2≤Q := by dsimp [Q]; ring_nf; omega
  have hy := tape_length (Executes.seq (prefix_exec (o := fun _ => none) S pins F symbols)
    (row_stage S T pins F symbols)) ro
  change ((input S T pins F).encode symbols).reverse.length ≤ 0+_ at hy
  rw [Nat.zero_add,List.length_reverse] at hy
  have hcore : prefixFuel S pins F symbols+(6*n+6+work S T pins F symbols) ≤
      coreConstant T F symbols*Q := core_le S T pins F symbols
  have hd : (wordDict pins F).length ≤ dictConstant h*Q :=
    ((dict_word_le pins F).trans (dict_le S pins F symbols)).trans (Nat.mul_le_mul_left _ hPQ)
  change _ ≤machineConstant T F symbols*Q
  simp only [fullFuel,machineConstant,Nat.add_mul,Nat.mul_assoc]
  omega

theorem bank_initial (w : Word) : bank w [] [] 0 [] [] [] [] =
    Function.update (fun _ => []) za w := by
  funext i
  rcases i with i|i
  · rcases i with i|i
    · rcases i with i|i
      · cases i <;> first | rfl | exact Fin.elim0 ‹Fin 0›
      · cases i <;> rfl
    · cases i <;> rfl
  · rcases i with i|i
    · cases i <;> rfl
    · rcases i with i|i <;> cases i <;> rfl

theorem machine_execute (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    ((program T F symbols).machine za za).execute (fun _ => none)
      (machineConstant T F symbols*(inputSize S pins symbols+1)^3)
      ((sourcePins S pins).encode symbols)=some ((input S T pins F).encode symbols) := by
  have he := execute (o := fun _ => none) S T pins F symbols
  rw [bank_initial] at he
  have hm := he.machine (out := za)
  exact (Nat.add_sub_of_le (full_le S T pins F symbols)) ▸
    ((program T F symbols).machine za za).execute_mono _ _ _ _ _ hm

def asRows (x : Input sig) : Rows sig x.vertices := fun r => (x.rows r).map Vector.ofFn

theorem read_rows (x : Input sig) : sourceIn (asRows x)=x := by
  cases x with
  | mk n rows =>
    have hh (r : sig.Symbol) : ((rows r).map Vector.ofFn).map Vector.get=rows r := by
      rw [List.map_map]
      have hv : (Vector.get ∘ Vector.ofFn : (Fin (sig.arity r) → Fin n) → _)=id := by
        funext v i; simp [Vector.get]
      simp [hv]
    exact congrArg (fun rs => (⟨n,rs⟩ : Input sig)) (funext hh)

theorem read_pins (v : Fin n → Option (Fin h)) (i : Fin n) : lookupPin i (explicitPins v)=v i := by
  cases ha : lookupPin i (explicitPins v) with
  | some a => exact ((explicitPins_iff v i a).mp (lookupPin_some i _ a ha)).symm
  | none =>
    cases hv : v i with
    | none => rfl
    | some a =>
      obtain ⟨b,hb⟩ := (lookupPin_exists i (explicitPins v)).mpr
        ⟨a,(explicitPins_iff v i a).mpr hv⟩
      rw [ha] at hb
      contradiction

theorem read_word (g : HomRelCode.Pins sig h) (symbols : List sig.Symbol) :
    (sourcePins (asRows g.query) (explicitPins g.fixAt)).encode symbols=g.encode symbols := by
  change (sourceIn (asRows g.query)).encode symbols++pinTail (explicitPins g.fixAt)=
    g.query.encode symbols++(List.ofFn g.fixAt).flatMap optCode
  rw [read_rows]
  simp only [pinTail,read_pins]

def physicalQuery (T : Rows sig h) (F : Finset (Finset (Fin h))) (g : HomRelCode.Pins sig h) :=
  input (asRows g.query) T (explicitPins g.fixAt) F

theorem anchor_poly (T : Rows sig h) (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    PolyWordMap (HomRelCode.Pins.encode (m := h) symbols) (Input.encode symbols) (physicalQuery T F) := by
  refine ⟨(program T F symbols).machine za za,machineConstant T F symbols,3,?_⟩
  intro g
  have he := machine_execute (asRows g.query) T (explicitPins g.fixAt) F symbols
  simpa only [inputSize,read_word,Nat.add_comm 1,physicalQuery] using he

end HomAnchorAssembler
#print axioms HomAnchorAssembler.machine_execute
#print axioms HomAnchorAssembler.anchor_poly
