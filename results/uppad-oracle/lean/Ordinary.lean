import FormatBB
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Each work tape is stored as two lists of symbols, nearest first.
The right list starts at the head. [] denotes a blank symbol. -/
structure Track where
  left : List Word
  right : List Word

def Track.load (x : Word) : Track := ⟨[], x.map fun b => [b]⟩
def Track.head (x : Track) : Word := x.right.headD []
def Track.move (x : Track) (c dir : Word) : Track :=
  match dir with
  | [false] => ⟨x.left.tail, x.left.headD [] :: c :: x.right.tail⟩
  | [true] => ⟨c :: x.left, x.right.tail⟩
  | _ => ⟨x.left, c :: x.right.tail⟩

def readString : List Word → Word
  | [b]::xs => b :: readString xs
  | _ => []

lemma read_loaded (x : Word) : readString (Track.load x).right = x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change b :: readString (Track.load xs).right = _
    rw [ih]

def Track.save (x : Track) := fields [fields x.left,fields x.right]

def Track.get (s : Word) : Track :=
  match readFields s with
  | some [l,r] => ⟨(readFields l).getD [], (readFields r).getD []⟩
  | _ => Track.load []

lemma track_back (x : Track) : Track.get x.save = x := by
  simp [Track.save,Track.get]

abbrev Store := List Word

def atTape (s : Store) (j : ℕ) : Track := Track.get (s[j]?.getD [])

def writeTape : Store → ℕ → Track → Store
  | s, 0, t => t.save :: s.tail
  | s, j+1, t => s.headD [] :: writeTape s.tail j t

lemma read_write (s : Store) (j : ℕ) (x : Track) : atTape (writeTape s j x) j = x := by
  induction j generalizing s with
  | zero => simp [writeTape,atTape,track_back]
  | succ j ih => exact ih s.tail

def startState (input advice coins : Word) : Store :=
  [[]] ++ [input,advice,coins].map (fun x => (Track.load x).save)

inductive Instruction (k : ℕ)
  | stop (v : Option (Wire k))
  | localStep (s : Store)
  | bit (x : Word) (f : Bool → Store)
  | search {a : ℕ} (p s : DAG a) (f : BitsAt a → Store)

/-- A program is a finite list of instruction words. Addresses use length.
A search or bit query replaces the query tape by the reply. -/
def dispatch (k : ℕ) (prog : List Word) (state : Store) : Instruction k :=
  let pc := state.headD []
  let s := state.tail
  let instr := prog[pc.length]?.bind readFields
  match instr with
  | some [[],j] => .stop (output (readString (atTape s j.length).right))
  | some [[false],j,d] =>
    .bit (readString (atTape s j.length).right) fun b =>
      d :: writeTape s j.length (Track.load [b])
  | some [[true],j,d] =>
    match parseIssue (readString (atTape s j.length).right) with
    | none => .stop none
    | some ⟨_,p,t⟩ => .search p t fun v =>
        d :: writeTape s j.length (Track.load (List.ofFn v))
  | some [[false,false],j,z,l,r] =>
    let h := (atTape s j.length).head
    .localStep ((if h = [true] then r else if h = [false] then l else z) :: s)
  | some [[true,true],j,c,m,d] =>
    if c.length ≤ 1 ∧ m.length ≤ 1 then
      .localStep (d :: writeTape s j.length ((atTape s j.length).move c m))
    else .stop none
  | _ => .stop none

/-- Ordinary step semantics with the same joint success convention.
The gate cap is separate from the remaining step count. -/
def tmRun (prog : List Word) (O : Language) (T : ℕ) : ℕ → Store → Option (Wire k)
  | 0, _ => none
  | r+1,state => match dispatch k prog state with
    | .stop v => v
    | .localStep s => tmRun prog O T r s
    | .bit x f => tmRun prog O T r (f (O x))
    | .search P S f =>
      if P.gates.length ≤ T ∧ S.gates.length ≤ T then
        if h : promise (tableOf P S O) then tmRun prog O T r (f h.2.2.choose) else none
      else none

def saveState (s : Store) : Word := true :: fields s

def carry : Instruction k → Command k
  | .stop v => .halt v
  | .localStep s => .step (saveState s)
  | .bit x f => .query x (saveState ∘ f)
  | .search P S f => .call P S (saveState ∘ f)

/-- One fixed binary rule for all finite programs. -/
def standard : Binary := fun k input program advice coins state =>
  let prog := (readFields program).getD []
  let s := match state with
    | [] => startState input advice coins
    | _::xs => (readFields xs).getD []
  carry (dispatch k prog s)

theorem run_standard (prog : List Word) (O : Language) (T r : ℕ)
    (input advice coins : Word) (s : Store) (w : Word)
    (hs : w = saveState s ∨ (w = [] ∧ s = startState input advice coins)) :
    runTape (standard k input (fields prog) advice coins) O T r w =
    tmRun (k:=k) prog O T r s := by
  induction r generalizing s w with
  | zero => rfl
  | succ r ih =>
    have e : standard k input (fields prog) advice coins w = carry (dispatch k prog s) := by
      rcases hs with rfl | ⟨rfl,rfl⟩ <;> simp [standard,saveState]
    rw [runTape,tmRun,e]
    cases dispatch k prog s with
    | stop v => rfl
    | localStep | bit => exact ih _ _ (Or.inl rfl)
    | search P S f =>
      simp only [carry,comp_apply]
      split
      · split
        · exact ih _ _ (Or.inl rfl)
        · rfl
      · rfl

#print axioms read_loaded
#print axioms read_write
#print axioms run_standard
end
end BlackBox
