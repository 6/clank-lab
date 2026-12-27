import Star.SmallScan
import Lean.Elab.Command

/-!
The search for four and five arms is too large for a single kernel computation.
The two commands below cut its search tree into subtrees and state one theorem for
each. The commands only choose where to cut. The kernel evaluates `smallScan` on
every subtree and checks that the joins cover all children.
-/

namespace Spider

structure Node where
  fuel : Nat
  t : Nat
  arms : List Arm
  deriving Inhabited

inductive Tree where
  | node (state : Node) (size : Nat) (children : List Tree)
  deriving Inhabited

def Tree.size : Tree → Nat
  | .node _ size _ => size

/-- The states that `smallScan` visits directly after a given state. -/
def Node.next (base n : Nat) (s : Node) : List Node :=
  if s.fuel = 0 || (finished s.arms).length = n || (lastOuter n s.arms).isSome then []
  else (smallChildren base n s.t s.arms).map fun arms => ⟨s.fuel-1, s.t+1, arms⟩

partial def buildTree (base n : Nat) (s : Node) : Tree :=
  let subtrees := (s.next base n).map (buildTree base n)
  .node s (subtrees.foldl (fun size subtree => size + subtree.size) 1) subtrees

/-- Subtrees with at most this many states are evaluated in one step. -/
def cutSize : Nat := 300

def statement (n : Nat) (name : String) (s : Node) : String :=
  s!"theorem {name} : smallScan {3^n} {n} {s.fuel} {s.t} {reprStr s.arms} = true := by"

/-- The theorems for the subtrees and the joins, in an order in which each join
follows its children. The first component marks a subtree. -/
partial def scanTheorems (n : Nat) (root : String) (tree : Tree) : Array (Bool × String) :=
  (go tree #[] true).1
where
  go : Tree → Array (Bool × String) → Bool → Array (Bool × String) × String
  | .node s size subtrees, out, isRoot =>
    if size ≤ cutSize && !isRoot then
      let name := s!"scan_{n}_{out.size}"
      (out.push (true, statement n name s ++ " decide +kernel"), name)
    else
      let (out, names) := subtrees.foldl (fun (out, names) child =>
        let (out, name) := go child out false
        (out, names ++ [name])) (out, [])
      let name := if isRoot then root else s!"scan_{n}_{out.size}"
      let states := subtrees.map fun (.node state _ _) => state.arms
      let lemmas := ["List.all_cons", "List.all_nil"] ++ names ++ ["Bool.and_true"]
      (out.push (false, statement n name s ++ "\n  rw [smallScan]\n" ++
        s!"  change (List.all {reprStr states} (smallScan {3^n} {n} {s.fuel-1} {s.t+1})) = true\n" ++
        s!"  simp only [{String.intercalate ", " lemmas}]"), name)

open Lean Elab Command

def elabTheorem (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => elabCommandTopLevel stx
  | .error e => throwError e

def allTheorems (n fuel : Nat) : Array (Bool × String) :=
  scanTheorems n s!"small_scan_{n}" (buildTree (3^n) n ⟨fuel, 1, []⟩)

/-- `scan_part n fuel k m` proves every `m`th subtree theorem, starting with the `k`th. -/
elab "scan_part " n:num fuel:num k:num m:num : command => do
  let leaves := (allTheorems n.getNat fuel.getNat).filter (·.1)
  for i in [0:leaves.size] do
    if i % m.getNat = k.getNat then elabTheorem leaves[i]!.2

/-- `scan_join n fuel` proves the joins, ending with the theorem `small_scan_n`. -/
elab "scan_join " n:num fuel:num : command => do
  for (isLeaf, text) in allTheorems n.getNat fuel.getNat do
    if !isLeaf then elabTheorem text

end Spider
