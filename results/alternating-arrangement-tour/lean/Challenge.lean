import Tour

/-!
The statements of the paper, written with Mathlib's definitions. `true` stands for a minus sign.
-/

namespace Challenge
open Finset Classical

/-- The graph on the sign vectors with a property `P`; two of them are adjacent when they
differ in exactly one place. -/
def signGraph {n : ℕ} (P : (Fin n → Bool) → Prop) : SimpleGraph {x // P x} where
  Adj x y := ∃! i, x.1 i ≠ y.1 i
  symm := ⟨fun _ _ ⟨i, h, u⟩ => ⟨i, h.symm, fun j hj => u j hj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

/-- The difference between the numbers of such vectors with an even and with an odd number of
minus signs. -/
noncomputable def oddEven {n : ℕ} (P : (Fin n → Bool) → Prop) : ℤ :=
  |(#{x : {x // P x} | Even #{i | x.1 i = true}} : ℤ) - #{x : {x // P x} | Odd #{i | x.1 i = true}}|

/-- `x` is the sign vector of a region of the arrangement of the hyperplanes
`c₀ + c₁ αᵢ + ⋯ + c_{d-1} αᵢ^(d-1) = 0`: some point `c` lies off all of them, on the sides
given by `x`. -/
def IsTope {n : ℕ} (α : Fin n → ℝ) (d : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ c : Fin d → ℝ, ∀ i, if x i then ∑ j, c j * α i ^ (j : ℕ) < 0 else 0 < ∑ j, c j * α i ^ (j : ℕ)

/-- The number of places where neighboring letters differ. -/
def changes {n : ℕ} (x : Fin (n + 1) → Bool) : ℕ := #{i : Fin n | x i.castSucc ≠ x i.succ}

theorem sign_graph {n : ℕ} (P : (Fin n → Bool) → Prop) :
    (signGraph P).IsHamiltonian ↔ (Alternating.flips P).IsHamiltonian := by
  have e : signGraph P = Alternating.flips P := rfl
  rw [e]

/-- Theorem 1. -/
theorem circuit {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) {α : Fin n → ℝ} (mono : StrictMono α) :
    ((signGraph (IsTope α d)).IsHamiltonian ↔ oddEven (IsTope α d) = 0) ∧
      (oddEven (IsTope α d) = 0 ↔ n < d ∨ Odd n ∨ Even d) := by
  have e : oddEven (IsTope α d) = Alternating.oddEven (Alternating.IsTope α d) := by
    unfold oddEven Alternating.oddEven
    simp only [← Nat.not_even_iff_odd]
    congr!
  rw [e, sign_graph]
  exact ⟨Alternating.hamiltonian_iff mono hd hn, Alternating.invariant_zero_iff mono hd hn⟩

/-- Corollary 2. Words have length `n + 1` here. -/
theorem words {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (signGraph fun x : Fin (n + 1) → Bool => changes x ≤ k).IsHamiltonian ↔ Odd (n + 1) ∨ Odd k := by
  rw [← Alternating.words_hamiltonian_iff hk (by omega : k < n + 1)]
  have e : (fun x : Fin (n + 1) → Bool => changes x ≤ k) = Alternating.Tope k := by
    funext x
    unfold Alternating.Tope
    rw [← Alternating.card_breaks]; rfl
  rw [e, sign_graph]

/-! Small tests of the definitions. -/

/-- One hyperplane in the plane has two regions, and each sign occurs. -/
example (b : Bool) : IsTope (fun _ : Fin 1 => (3 : ℝ)) 2 (fun _ => b) :=
  ⟨![if b then -1 else 1, 0], fun _ => by cases b <;> simp⟩

/-- Three lines in the plane: the signs plus, minus, plus do not occur. -/
example : ¬ IsTope ![(0 : ℝ), 1, 2] 2 ![false, true, false] := by
  rintro ⟨c, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [Fin.sum_univ_two] at h0 h1 h2
  linarith

example : changes ![true, true, false, true] = 2 := by decide
example : (signGraph fun _ : Fin 3 → Bool => True).Adj ⟨![true, true, true], trivial⟩
    ⟨![true, false, true], trivial⟩ := ⟨1, by decide, by decide⟩
example : ¬ (signGraph fun _ : Fin 3 → Bool => True).Adj ⟨![true, true, true], trivial⟩
    ⟨![false, false, true], trivial⟩ := by
  rintro ⟨i, _, u⟩
  exact absurd ((u 0 (by decide)).trans (u 1 (by decide)).symm) (by decide)

/-- Three hyperplanes in space: a circuit through all eight regions. -/
example {α : Fin 3 → ℝ} (mono : StrictMono α) : (signGraph (IsTope α 3)).IsHamiltonian :=
  ((circuit (by omega) (by omega) mono).1).mpr
    ((circuit (by omega) (by omega) mono).2.mpr (.inr (.inl (by decide))))

/-- Four planes in space: no circuit. -/
example {α : Fin 4 → ℝ} (mono : StrictMono α) : ¬ (signGraph (IsTope α 3)).IsHamiltonian := by
  rw [(circuit (by omega) (by omega) mono).1, (circuit (by omega) (by omega) mono).2]
  decide

/-- The circuit in Figure 1. Each word of six signs is read as a binary number. -/
def figure : List ℕ :=
  [0, 2, 6, 14, 12, 4, 5, 13, 9, 1, 3, 11, 15, 7, 39, 47, 46, 44, 36, 38, 34, 35, 33, 32, 40, 56,
    48, 52, 60, 62, 54, 50, 58, 59, 51, 49, 57, 61, 63, 55, 23, 31, 30, 28, 29, 25, 27, 19, 17, 16,
    24, 8]

def word (m : ℕ) (i : Fin 6) : Bool := m.testBit (5 - i)

/-- Figure 1. It lists the 52 words with at most three changes, each once, and each word differs
from the next one, cyclically, in exactly one place. -/
theorem figure_tour : (figure.length = 52 ∧ figure.Nodup ∧
      ∀ x : Fin 6 → Bool, changes x ≤ 3 ↔ ∃ m ∈ figure, word m = x) ∧
    ∀ i : Fin 52, #{j | word (figure.getD i 0) j ≠ word (figure.getD ((i + 1) % 52) 0) j} = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Challenge

/-- info: 'Challenge.circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.circuit
/-- info: 'Challenge.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.words
/-- info: 'Challenge.figure_tour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.figure_tour
