import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

namespace HomReachTable

abbrev Table (n : ℕ) := Vector (Vector Bool n) n

def get (t : Table n) (i j : Fin n) : Bool := t[i.val][j.val]

def tabulate (f : Fin n → Fin n → Bool) : Table n :=
  Vector.ofFn fun i => Vector.ofFn fun j => f i j

@[simp] theorem get_tabulate (f : Fin n → Fin n → Bool) (i j : Fin n) :
    get (tabulate f) i j = f i j := by simp [get, tabulate]

def step (adj : Fin n → Fin n → Bool) (t : Table n) : Table n :=
  tabulate fun i j => get t i j ||
    (List.finRange n).any (fun z => adj i z && get t z j)

def layers (adj : Fin n → Fin n → Bool) : ℕ → Table n
  | 0 => tabulate fun i j => decide (i = j)
  | k + 1 => step adj (layers adj k)

def output (adj : Fin n → Fin n → Bool) : Table n := layers adj n

theorem layer_correct (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (k : ℕ) (i j : Fin n) :
    get (layers adj k) i j = true ↔ ∃ w : G.Walk i j, w.length ≤ k := by
  induction k generalizing i j with
  | zero =>
    simp only [layers, get_tabulate, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨.nil, by simp⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => rfl
      | cons h q => simp at hw
  | succ k ih =>
    simp only [layers, step, get_tabulate, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, List.mem_finRange, true_and, exists_and_left]
    rw [ih]
    constructor
    · rintro (⟨w, hw⟩ | ⟨z, h, hz⟩)
      · exact ⟨w, by omega⟩
      · obtain ⟨w, hw⟩ := (ih z j).mp hz
        exact ⟨w.cons ((ha i z).mp h), by simpa using Nat.succ_le_succ hw⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact Or.inl ⟨.nil, by simp⟩
      | cons h q =>
        exact Or.inr ⟨_, (ha _ _).mpr h, (ih _ j).mpr ⟨q, by simpa using hw⟩⟩

theorem output_correct (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (i j : Fin n) :
    get (output adj) i j = true ↔ G.Reachable i j := by
  rw [output, layer_correct G adj ha]
  constructor
  · rintro ⟨w, _⟩; exact w.reachable
  · intro h
    obtain ⟨w, hw⟩ := h.exists_isPath
    exact ⟨w, Nat.le_of_lt (by simpa using hw.length_lt)⟩

/-- Charged elementary table operations: one equality and one write per base cell and,
per cell per layer, at most n adjacency reads, n table reads, n ANDs,
n OR-accumulations, one old-cell read/OR and one write. Inputs and cached
vector entries are unit-cost reads. This is a table model, not a TM model. -/
def chargedWork (n k : ℕ) : ℕ := 2*n*n + k*(n*n*(4*n+3))

theorem output_work_bound (n : ℕ) :
    chargedWork n n ≤ 8*(n+1)^4 := by
  unfold chargedWork
  nlinarith [sq_nonneg (n:ℤ)]

/-- An instrumented evaluation schedule shares the preceding vector table.
The counter charges worst-case scans even when List.any short-circuits. -/
def measuredLayers (adj : Fin n → Fin n → Bool) : ℕ → Table n × ℕ
  | 0 => (tabulate fun i j => decide (i = j), 2*n*n)
  | k+1 =>
    let previous := measuredLayers adj k
    (step adj previous.1, previous.2 + n*n*(4*n+3))

theorem measuredLayers_value (adj : Fin n → Fin n → Bool) (k : ℕ) :
    (measuredLayers adj k).1 = layers adj k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [measuredLayers, layers, ih]

theorem measuredLayers_work (adj : Fin n → Fin n → Bool) (k : ℕ) :
    (measuredLayers adj k).2 = chargedWork n k := by
  induction k with
  | zero => simp [measuredLayers, chargedWork]
  | succ k ih => simp [measuredLayers, ih, chargedWork]; ring

theorem scan_length (n : ℕ) : (List.finRange n).length = n := by simp

end HomReachTable
