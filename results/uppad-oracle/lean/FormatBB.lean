import Result
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section

/-- A list of length-delimited binary fields. -/
def fields : List Word → Word
  | [] => []
  | x::xs => frame x (fields xs)

def scan : ℕ → Word → List Word
  | 0, _ => []
  | _+1, [] => []
  | n+1, x::xs =>
      let p := splitWord (x::xs)
      p.1 :: scan n p.2

lemma scan_fields (xs : List Word) (n : ℕ) (h : (fields xs).length ≤ n) :
    scan n (fields xs) = xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    rw [fields,frame_len] at h
    cases n with
    | zero => omega
    | succ n =>
      have hn : (fields xs).length ≤ n := by omega
      have ht : frame x (fields xs) ≠ [] := by cases x <;> simp [frame]
      rw [fields]
      generalize he : frame x (fields xs) = w
      have hu := unframe x (fields xs)
      rw [he] at hu ht
      cases w with
      | nil => contradiction
      | cons => simp [scan,hu,ih _ hn]

def readFields (x : Word) : Option (List Word) :=
  let xs := scan x.length x
  if fields xs = x then some xs else none

@[simp] theorem fields_back (xs : List Word) : readFields (fields xs) = some xs := by
  simp [readFields,scan_fields xs _ le_rfl]

variable {a : ℕ}

def unary (i : ℕ) : Word := List.replicate i true
def output {d : ℕ} {α : Type} (xs : List α) : Option (Fin d → α) :=
  if h : xs.length = d then some (fun i => xs[i.val]'(by rw [h]; exact i.isLt)) else none

@[simp] lemma output_back {α : Type} (f : Fin a → α) : output (List.ofFn f) = some f := by
  simp [output]

def pin : Input a → Word
  | .const c => [false,false,c]
  | .arg i => false::true::unary i.val
  | .prev j => true::unary j

def parsePin (a : ℕ) : Word → Option (Input a)
  | [false,false,c] => some (.const c)
  | false::true::xs =>
    if h : xs.length < a then some (.arg ⟨xs.length,h⟩) else none
  | true::xs => some (.prev xs.length)
  | _ => none

@[simp] lemma pin_back (x : Input a) : parsePin a (pin x) = some x := by
  cases x <;> simp [pin,parsePin,unary]

def gateBits : Logic a → Word
  | .nand x y => false :: fields [pin x,pin y]
  | .oracle xs => true :: fields (xs.map pin)

def parseGate (a : ℕ) : Word → Option (Logic a)
  | false::w => do
    let [x,y] ← readFields w | none
    return .nand (← parsePin a x) (← parsePin a y)
  | true::w => do
    let xs ← readFields w
    return .oracle (← xs.mapM (parsePin a))
  | [] => none

lemma map_back {α : Type} (f : α → Word) (g : Word → Option α)
    (h : ∀ x, g (f x) = some x) (xs : List α) :
    (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,h,ih]

@[simp] lemma gate_back (x : Logic a) : parseGate a (gateBits x) = some x := by
  cases x <;> simp [gateBits,parseGate,map_back pin _ pin_back]

def emitDAG (d : DAG a) :=
  fields [unary a,fields (d.gates.map gateBits),fields ((List.ofFn d.outputs).map pin)]

def parseDAG (a : ℕ) (w : Word) : Option (DAG a) := do
  let [n,g,p] ← readFields w | none
  if n.length ≠ a then none else
    let gs ← readFields g
    let ps ← readFields p
    return ⟨← gs.mapM (parseGate a),← output (← ps.mapM (parsePin a))⟩

@[simp] lemma dag_back (d : DAG a) : parseDAG a (emitDAG d) = some d := by
  simp [-List.map_ofFn,parseDAG,emitDAG,unary,map_back gateBits _ gate_back,map_back pin _ pin_back]

abbrev Request := Σ a, DAG a × DAG a

def issue (p s : DAG a) : Word := fields [unary a,emitDAG p,emitDAG s]

def parseIssue (w : Word) : Option Request := do
  let [n,p,s] ← readFields w | none
  let x ← parseDAG n.length p
  let y ← parseDAG n.length s
  if issue x y = w then return ⟨n.length,x,y⟩ else none

theorem issue_back (p s : DAG a) : parseIssue (issue p s) = some ⟨a,p,s⟩ := by
  have h : (unary a).length = a := List.length_replicate
  unfold parseIssue
  rw [show readFields (issue p s) = some [unary a,emitDAG p,emitDAG s] from fields_back _]
  change (parseDAG (unary a).length (emitDAG p) >>= fun x =>
    parseDAG (unary a).length (emitDAG s) >>= fun y =>
    if issue x y = issue p s then some ⟨(unary a).length,x,y⟩ else none) = some (⟨a,p,s⟩ : Request)
  generalize (unary a).length = l at h ⊢
  subst l
  simp

#print axioms fields_back
#print axioms issue_back
end
end BlackBox
