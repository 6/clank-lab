import Henon

/-!
# The theorems of the paper, restated, and their axioms

`lake build` builds this file. Each `example` restates a theorem of the paper with its full type, or
shows how a definition it uses unfolds into Mathlib's own notions. The `#guard_msgs` checks fail the
build unless each theorem depends on exactly Lean's three standard axioms.

What Lean proves is the deduction of Theorem 1 of the paper from Propositions 9 and 10: the
hypotheses `cert` and `parts` below are what the two programs establish, outside Lean.
-/

namespace Henon.Challenge

open Matrix

/-! ## Definitions -/

/-- The Hénon map. -/
example (a b : ℝ) (z : ℝ × ℝ) : H a b z = (1 - a * z.1 ^ 2 + z.2, b * z.1) := rfl

/-- The Jacobian matrix of `H`. -/
example (a b : ℝ) (z : ℝ × ℝ) : J a b z = !![-2 * a * z.1, 1; b, 0] := rfl

/-- `DHpow a b p z` is the product of the Jacobian matrices of `H` along `z, H z, …, H^(p-1) z`. -/
example (a b : ℝ) (z : ℝ × ℝ) : DHpow a b 0 z = 1 := rfl

example (a b : ℝ) (p : ℕ) (z : ℝ × ℝ) :
    DHpow a b (p + 1) z = J a b ((H a b)^[p] z) * DHpow a b p z := rfl

/-- It is the matrix of the derivative of `H^p` at `z`. -/
example (a b : ℝ) (p : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt ((H a b)^[p])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (DHpow a b p z))) z :=
  DHpow_hasFDerivAt a b p z

/-- A saddle: real eigenvalues `l₁`, `l₂` with `|l₁| > 1 > |l₂|`. -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSaddle M ↔ ∃ l₁ l₂ : ℝ,
      M.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
        1 < |l₁| ∧ |l₂| < 1 :=
  Iff.rfl

/-- `Claim a b N`: every periodic point of period at most `N` is a saddle. Theorem 1 of the paper is
`Claim (7 / 5) (3 / 10) 70`. -/
example (a b : ℝ) (N : ℕ) :
    Claim a b N ↔ ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ z : ℝ × ℝ, (H a b)^[p] z = z →
      IsSaddle (DHpow a b p z) :=
  Iff.rfl

/-- An orbit as a two-sided sequence (Section 3 of the paper). -/
example (a b : ℝ) (x : ℤ → ℝ) :
    IsOrbit a b x ↔ ∀ n : ℤ, x (n + 1) = 1 - a * x n ^ 2 + b * x (n - 1) :=
  Iff.rfl

example (x : ℤ → ℝ) : IsBounded x ↔ ∃ c : ℝ, ∀ n : ℤ, |x n| ≤ c := Iff.rfl

/-- The point `z_n = (x_{n-1}, x_n)`. -/
example (x : ℤ → ℝ) (n : ℤ) : pt x n = (x (n - 1), x n) := rfl

/-- The matrix `D_j`. -/
example (a b : ℝ) (x : ℤ → ℝ) (j : ℤ) : D a b x j = !![-2 * a * x j, b; 1, 0] := rfl

/-- `Pi a b x i k` is the paper's `Π(i, i + k) = D_{i+k-1} ⋯ D_i`. -/
example (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) : Pi a b x i 0 = 1 := rfl

example (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    Pi a b x i (k + 1) = D a b x (i + (k : ℤ)) * Pi a b x i k := rfl

/-- Euclidean length, the vector `e = (1, 0)` and the cross product. -/
example (v : Fin 2 → ℝ) : nrm v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := rfl

example : e = ![1, 0] := rfl

example (u v : Fin 2 → ℝ) : cross u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- The reference vector `u_n = Π(n - m, n) e` and the cone `K_n` around it. -/
example (a b : ℝ) (m : ℕ) (x : ℤ → ℝ) (n : ℤ) : uref a b m x n = Pi a b x (n - (m : ℤ)) m *ᵥ e := rfl

example (σ : ℝ) (u v : Fin 2 → ℝ) : v ∈ Cone σ u ↔ v ≠ 0 ∧ |cross u v| ≤ σ * nrm u * nrm v := Iff.rfl

/-- The block condition of length `ℓ` at the point `z_i` (Definition 5 of the paper). -/
example (a b : ℝ) (m : ℕ) (g σ : ℝ) (ℓ : ℕ) (x : ℤ → ℝ) (i : ℤ) :
    Block a b m g σ ℓ x i ↔ ∃ A N Gy Ge : ℝ,
      0 < A ∧
      A * nrm (Pi a b x i m *ᵥ e) ≤ nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ (Pi a b x i m *ᵥ e)) ∧
      (∀ w : Fin 2 → ℝ, nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ w) ≤ N * nrm w) ∧
      0 < Gy ∧
      Gy * nrm (Pi a b x i ℓ *ᵥ e) ≤ nrm (Pi a b x (i + (ℓ : ℤ)) m *ᵥ (Pi a b x i ℓ *ᵥ e)) ∧
      0 < Ge ∧
      Ge ≤ nrm (Pi a b x (i + (ℓ : ℤ)) m *ᵥ e) ∧
      g ≤ A * Real.sqrt (1 - σ ^ 2) - N * σ ∧
      b ^ ℓ * σ / (A * (A * Real.sqrt (1 - σ ^ 2) - N * σ)) + b ^ m / (Gy * Ge) ≤ σ :=
  Iff.rfl

/-- A certificate (Definition 7 of the paper): `E`, `C` and `B ℓ` are the unions of the leaves with
each label, and `ρ` is the half-side of the root square. -/
example (a b : ℝ) (m : ℕ) (g σ ρ : ℝ) (E C : Set (ℝ × ℝ)) (B : ℕ → Set (ℝ × ℝ)) :
    Certificate a b m g σ ρ E C B ↔
      0 < ρ ∧ 0 ≤ a * ρ ^ 2 - (1 + b) * ρ - 1 ∧
        (∀ z : ℝ × ℝ, |z.1| ≤ ρ → |z.2| ≤ ρ → z ∈ E ∨ z ∈ C ∨ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ z ∈ B ℓ) ∧
        (∀ x : ℤ → ℝ, IsOrbit a b x → IsBounded x → ∀ i : ℤ, pt x i ∉ E) ∧
        (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℤ → ℝ, IsOrbit a b x → IsBounded x → ∀ i : ℤ, pt x i ∈ B ℓ →
          Block a b m g σ ℓ x i) :=
  ⟨fun h => ⟨h.rho_pos, h.root, h.cover, h.empty, h.block⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- The result of the search at period `p` on a set `C` (Proposition 10 of the paper). -/
example (a b : ℝ) (C : Set (ℝ × ℝ)) (p : ℕ) :
    Searched a b C p ↔ ∀ x : ℤ → ℝ, IsOrbit a b x → (∀ n : ℤ, x (n + (p : ℤ)) = x n) →
      pt x 0 ∈ C → 1 + (-b) ^ p < |(Pi a b x 0 p).trace| :=
  Iff.rfl

/-- The union of the leaves with index in `I`. -/
example (leaf : ℕ → Set (ℝ × ℝ)) (I : Finset ℕ) : CoreOn leaf I = ⋃ i ∈ I, leaf i := rfl

/-! ## Theorems -/

/-- **Theorem 1 of the paper, from Propositions 9 and 10.** `leaf i` is the `i`-th leaf of the
certificate if it is labelled C and the empty set if not. `cert`: the certificate has the properties
of Definition 7 with the constants of Proposition 9. `parts`: at each period the search was run on
finitely many sets of leaves that together hold every C leaf, and found only saddles. -/
example {E : Set (ℝ × ℝ)} {leaf : ℕ → Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (cert : Certificate (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) E
      (CoreOn leaf (Finset.range 14031816)) B)
    (parts : ∀ p : ℕ, 1 ≤ p → p ≤ 70 → ∃ (r : ℕ) (I : Fin r → Finset ℕ),
      (∀ i : ℕ, i < 14031816 → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j) ∧
        ∀ j : Fin r, Searched (7 / 5) (3 / 10) (CoreOn leaf (I j)) p) :
    Claim (7 / 5) (3 / 10) 70 :=
  classical_of_parts cert parts

/-- **Lemma 8 of the paper with its rate (Theorem 2, given the certificate of Proposition 9).** A
periodic orbit with no point `z_n` in `C` has real eigenvalues `l₁`, `l₂` with
`g^p ≤ |l₁|^ℓmax` and `|l₂| < 1`. -/
example {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hm : 1 ≤ m) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {ℓmax : ℕ} (hℓ : ∀ ℓ : ℕ, (B ℓ).Nonempty → ℓ ≤ ℓmax)
    {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    ∃ l₁ l₂ : ℝ,
      (Pi a b x 0 p).charpoly =
          (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
        g ^ p ≤ |l₁| ^ ℓmax ∧ |l₂| < 1 :=
  chain_rate ha hb0 hb1 hm hg hσ0 hσ1 cert hℓ hx hp hper hC

/-- **Lemma 6 of the paper (block).** -/
example {a b : ℝ} {m : ℕ} {g σ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {ℓ : ℕ} {x : ℤ → ℝ} {i : ℤ} (hB : Block a b m g σ ℓ x i)
    {v : Fin 2 → ℝ} (hv : v ∈ Cone σ (uref a b m x (i + (m : ℤ)))) :
    g * nrm v ≤ nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ v) ∧
      Pi a b x (i + (m : ℤ)) ℓ *ᵥ v ∈ Cone σ (uref a b m x (i + (m : ℤ) + (ℓ : ℤ))) :=
  block_lemma hb0 hb1 hg hσ0 hσ1 hB hv

/-- **Lemma 3 of the paper (bound).** -/
example {a b R : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hR : 0 < R)
    (hroot : a * R ^ 2 = 1 + (1 + b) * R) {x : ℤ → ℝ} (hx : IsOrbit a b x) (hbd : IsBounded x) :
    ∀ n : ℤ, |x n| ≤ R :=
  orbit_bound ha hb0 hR hroot hx hbd

/-- **Lemma 4 of the paper (saddle criterion).** -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) :
    IsSaddle M ↔ 1 + M.det < |M.trace| :=
  saddle_iff M hdet

/-- **The hypotheses can hold together** (not a statement of the paper): a certificate in the sense
above with a nonempty E part, a B leaf and a C part, at the constants of Proposition 9, for which
the hypotheses of the endpoint hold with `N = 1`. -/
example :
    Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 1 exE exC exB ∧
      ((3 / 2 : ℝ), (0 : ℝ)) ∈ exE ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ IsBounded x ∧ pt x 0 ∈ exB 1) ∧
      (∃ x : ℤ → ℝ, IsOrbit (7 / 5) (3 / 10) x ∧ (∀ n : ℤ, x (n + ((1 : ℕ) : ℤ)) = x n) ∧
        pt x 0 ∈ exC) :=
  inputs_can_hold_block

/-! ## Axioms -/

/--
info: 'Henon.classical_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms classical_of_parts

/-- info: 'Henon.chain_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chain_rate

/-- info: 'Henon.block_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_lemma

/-- info: 'Henon.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_of_inputs

/-- info: 'Henon.DHpow_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DHpow_hasFDerivAt

/--
info: 'Henon.inputs_can_hold_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inputs_can_hold_block

end Henon.Challenge
