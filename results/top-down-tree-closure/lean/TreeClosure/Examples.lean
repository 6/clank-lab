import TreeClosure.Procedure
/-! `decideClosure` run on small automata. `#guard` evaluates the function and stops the build if the answer differs.
None of this is used in the proof. T0, T1, T2 are the examples of Löding and Thomas (introduction and Proposition 6). -/
namespace DTD.Examples

/-- States `0, …, m`, a rule from (symbol, child states) to a state, and the list of final states. -/
def auto {s : Nat} (rk : Fin s → Nat) (m : Nat) (rule : Nat → List Nat → Nat) (final : List Nat) : BottomUp rk where
  n := m + 1
  step f xs := Fin.ofNat (m + 1) (rule f.val (List.ofFn fun i => (xs i).val))
  final q := final.contains q.val

def ask (ranks : List Nat) (m : Nat) (rule : Nat → List Nat → Nat) (final : List Nat) : Bool :=
  decideClosure ranks.length (fun i => ranks[i]) (auto _ m rule final)

/-- T0 = {f(a,b), f(b,a)}: in the closure, not the language of one DTDA. Symbols f, a, b. -/
def t0 : Nat → List Nat → Nat
  | 0, [0, 1] => 2 | 0, [1, 0] => 2 | 1, [] => 0 | 2, [] => 1 | _, _ => 3
#guard ask [2, 0, 0] 3 t0 [2] = true

/-- T1: exactly one leaf d. Symbols a, c, d, e. -/
def t1 : Nat → List Nat → Nat
  | 0, [x, y] => min 2 (x + y) | 2, [] => 1 | _, _ => 0
#guard ask [2, 0, 0, 0] 2 t1 [1] = false
-- "At least one d" is in the closure, with the same automaton.
#guard ask [2, 0, 0, 0] 2 t1 [1, 2] = true

/-- T2: some d is left of some e. States: 0 neither, 1 only d, 2 only e, 3 both but no d left of an e, 4 yes. -/
def t2 : Nat → List Nat → Nat
  | 0, [x, y] =>
    if x = 4 ∨ y = 4 ∨ ((x = 1 ∨ x = 3) ∧ (y = 2 ∨ y = 3)) then 4
    else if x = 0 then y else if y = 0 then x else if x = y then x else 3
  | 2, [] => 1 | 3, [] => 2 | _, _ => 0
#guard ask [2, 0, 0, 0] 4 t2 [4] = false

/-- Value of a Boolean term (or, and, 0, 1). -/
def bool : Nat → List Nat → Nat
  | 0, [x, y] => max x y | 1, [x, y] => min x y | 3, [] => 1 | _, _ => 0
#guard ask [2, 2, 0, 0] 1 bool [1] = false

/-- Rank 1 only: the parity of the length. Every regular language of unary trees is in the closure. -/
def parity : Nat → List Nat → Nat
  | 0, [x] => 1 - x | _, _ => 0
#guard ask [1, 0] 1 parity [0] = true

/-- Ranks 1 and 2: the number of unary symbols is even. -/
def parity2 : Nat → List Nat → Nat
  | 0, [x] => 1 - x | 1, [x, y] => (x + y) % 2 | _, _ => 0
#guard ask [1, 2, 0] 1 parity2 [0] = false

/-- Rank 3: exactly one d, some d. Symbols g, c, d. -/
def three : Nat → List Nat → Nat
  | 0, [x, y, z] => min 2 (x + y + z) | 2, [] => 1 | _, _ => 0
#guard ask [3, 0, 0] 1 (fun f xs => min 1 (three f xs)) [1] = true
#guard ask [3, 0, 0] 2 three [1] = false

-- No constants (no trees), only constants, and no symbols at all.
#guard ask [2, 1] 1 (fun _ _ => 1) [1] = true
#guard ask [0, 0] 1 (fun f _ => f) [1] = true
#guard ask [] 1 (fun _ _ => 0) [1] = true
-- Unreachable and equivalent states do no harm: T1 again, with an extra final state 3, and 4 a copy of 0.
#guard ask [2, 0, 0, 0] 4 (fun f xs => if f = 3 then 4 else t1 f (xs.map fun x => if x = 4 then 0 else x)) [1, 3] = false

/-- The counting automaton of T1 and the ordering automaton of T2 fail (S), already as algebras with one operation. -/
def table (n : Nat) (rule : Nat → List Nat → Nat) (_ : Fin 1) (x y : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (rule 0 [x.val, y.val])
#guard (open OneLayer DTD in decS (table 2 t1)) = false
#guard (open OneLayer DTD in decS (table 4 t2)) = false

end DTD.Examples
