import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-! The sole published complexity input to the square-free application.
The transfer identities themselves do not import this module. -/
namespace HomHardness

abbrev Word := List Bool

/-- A self-delimiting unary natural. Graph vertices and formula variables are explicit. -/
def unary (n : ℕ) : Word := List.replicate n true ++ [false]

structure BipartiteInput where
  left : ℕ
  right : ℕ
  edge : Fin left → Fin right → Bool

def BipartiteInput.encode (g : BipartiteInput) : Word :=
  unary g.left ++ unary g.right ++
    (List.ofFn fun i : Fin g.left => List.ofFn fun j : Fin g.right => g.edge i j).flatten

/-- The first side of the ordered bipartition carries activity l, the second r. -/
noncomputable def weightedBIS (p : ℕ) (l r : ZMod p) (g : BipartiteInput) : ℕ :=
  (∑ s : Finset (Fin g.left), ∑ t : Finset (Fin g.right),
    if ∀ i ∈ s, ∀ j ∈ t, g.edge i j = false then l ^ s.card * r ^ t.card else 0).val

structure CNF where
  varCount : ℕ
  clauses : List (List (Fin varCount × Bool))

def CNF.encode (f : CNF) : Word :=
  unary f.varCount ++ unary f.clauses.length ++
    f.clauses.flatMap (fun clause => unary clause.length ++
      clause.flatMap (fun lit => unary lit.1.val ++ [lit.2]))

def CNF.accepts (f : CNF) (v : Fin f.varCount → Bool) : Bool :=
  f.clauses.all (fun clause => clause.any (fun lit => v lit.1 == lit.2))

def countSAT (p : ℕ) (f : CNF) : ℕ :=
  (Finset.univ.filter (fun v : Fin f.varCount → Bool => f.accepts v)).card % p

structure CountingProblem where
  Input : Type
  encode : Input → Word
  value : Input → ℕ

def satProblem (p : ℕ) : CountingProblem := ⟨CNF, CNF.encode, countSAT p⟩

noncomputable def bisProblem (p : ℕ) (l r : ZMod p) : CountingProblem :=
  ⟨BipartiteInput, BipartiteInput.encode, weightedBIS p l r⟩

/-- Finite binary stack machine, one elementary instruction per transition. A query
replaces the query stack by the unary answer, which has bounded length for fixed p. -/
inductive Instruction (State Stack : Type) where
  | push (dst : Stack) (bit : Bool) (next : State)
  | pop (src : Stack) (empty zero one : State)
  | ask (query : Stack) (next : State)
  | halt (output : Stack)

structure Machine where
  states : ℕ
  tapes : ℕ
  program : Fin (states + 1) → Instruction (Fin (states + 1)) (Fin (tapes + 1))

def Machine.run (M : Machine) (oracle : Word → Option ℕ) :
    ℕ → Fin (M.states + 1) → (Fin (M.tapes + 1) → Word) → Option Word
  | 0, _, _ => none
  | fuel + 1, pc, tapesAt =>
    match M.program pc with
    | .halt k => some (tapesAt k)
    | .push k bit next => M.run oracle fuel next (Function.update tapesAt k (bit :: tapesAt k))
    | .pop k empty zero one =>
      match tapesAt k with
      | [] => M.run oracle fuel empty tapesAt
      | bit :: rest =>
        M.run oracle fuel (if bit then one else zero) (Function.update tapesAt k rest)
    | .ask k next =>
      (oracle (tapesAt k)).bind fun n => M.run oracle fuel next (Function.update tapesAt k (unary n))

def Machine.execute (M : Machine) (oracle : Word → Option ℕ) (fuel : ℕ) (input : Word) :
    Option Word :=
  M.run oracle fuel 0 (Function.update (fun _ => []) 0 input)

/-- The oracle is defined exactly on valid encodings. The codings above have a
unique decoding: unary lengths delimit the matrix, clauses, and variable indices. -/
def GivesAnswers (B : CountingProblem) (o : Word → Option ℕ) : Prop :=
  ∀ w n, o w = some n ↔ ∃ x : B.Input, B.encode x = w ∧ B.value x = n

noncomputable def standardOracle (B : CountingProblem) (w : Word) : Option ℕ := by
  classical
  exact if h : ∃ x : B.Input, B.encode x = w then some (B.value h.choose) else none

/-- The polynomial is in the actual word length. Machines may make adaptive queries.
Invalid queries terminate without an answer. Requiring a genuine oracle excludes
vacuous certificates for ambiguous input codings. -/
def PolyTuringLe (A B : CountingProblem) : Prop :=
  GivesAnswers B (standardOracle B) ∧ ∃ (M : Machine) (c d : ℕ), ∀ x : A.Input,
    M.execute (standardOracle B) (c * (1 + (A.encode x).length) ^ d)
      (A.encode x) = some (unary (A.value x))

def InFP (A : CountingProblem) : Prop :=
  ∃ (M : Machine) (c d : ℕ), ∀ x : A.Input,
    M.execute (fun _ => none) (c * (1 + (A.encode x).length) ^ d)
      (A.encode x) = some (unary (A.value x))

/-- Göbel–Lagodzinski–Seidel, ACM Trans. Comput. Theory 13 (2021), DOI 10.1145/3460958,
Problem 1.5 and Theorem 1.6. The name follows the author preprint, Problem 1.4 and Theorem 1.5.
The nonzero branch combines their SAT-to-BIS reduction with modular counting membership and
parsimonious SAT completeness (Theorem 3.10). The CNF encoding lists all variables. -/
axiom gls_theorem_1_5 (p : ℕ) (hp : p.Prime) (l r : ZMod p) :
    ((l = 0 ∨ r = 0) → InFP (bisProblem p l r)) ∧
    ((l ≠ 0 ∧ r ≠ 0) →
      PolyTuringLe (satProblem p) (bisProblem p l r) ∧
      PolyTuringLe (bisProblem p l r) (satProblem p))

theorem cycleSource (p : ℕ) (hp : p.Prime) :
    PolyTuringLe (satProblem p) (bisProblem p 1 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ((gls_theorem_1_5 p hp 1 1).2 ⟨one_ne_zero, one_ne_zero⟩).1

theorem forestSource (p d₀ d₁ : ℕ) (hp : p.Prime)
    (h₀ : ¬p ∣ d₀ - 1) (h₁ : ¬p ∣ d₁ - 1) :
    PolyTuringLe (satProblem p) (bisProblem p (d₀ - 1 : ℕ) (d₁ - 1 : ℕ)) := by
  have h {n : ℕ} (hn : ¬p ∣ n) : (n : ZMod p) ≠ 0 :=
    fun hz => hn ((ZMod.natCast_zmod_eq_zero_iff_dvd n p).1 hz)
  exact ((gls_theorem_1_5 p hp _ _).2 ⟨h h₀, h h₁⟩).1

end HomHardness

#print axioms HomHardness.cycleSource
#print axioms HomHardness.forestSource
