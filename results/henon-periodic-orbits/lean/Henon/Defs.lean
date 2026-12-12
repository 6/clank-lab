import Mathlib

/-!
# The Hénon map at fixed parameters: the words of the statements

Definitions only. They follow the paper (`../paper/paper.pdf`), Sections 3 and 4, and nothing here
is proved.
The statements are in `Henon/Statements.lean`.

The map is used in two forms.
* Delay form: a two-sided sequence `x : ℤ → ℝ` with `x (n+1) = 1 - a x(n)² + b x(n-1)`.
  Its points are `z_n = (x_{n-1}, x_n)`, and tangent vectors are written `(ξ_n, ξ_{n-1})`.
* The usual form: `H (x, y) = (1 - a x² + y, b x)`. The same orbit is `(x_n, b x_{n-1})`.

Vectors of the tangent plane are functions `Fin 2 → ℝ`. Their length is the Euclidean one, written out
as `nrm`, because the norm that Mathlib puts on `Fin 2 → ℝ` is the maximum norm.
-/

namespace Henon

open Matrix

/-! ## Setting (the paper, Section 3) -/

/-- `x` is a two-sided orbit of the map in delay form. -/
def IsOrbit (a b : ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, x (n + 1) = 1 - a * x n ^ 2 + b * x (n - 1)

/-- The orbit is bounded: `sup_n |x_n| < ∞`. -/
def IsBounded (x : ℤ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℤ, |x n| ≤ c

/-- The point `z_n = (x_{n-1}, x_n)` of the plane. -/
def pt (x : ℤ → ℝ) (n : ℤ) : ℝ × ℝ :=
  (x (n - 1), x n)

/-- One step on tangent vectors, `(ξ_j, ξ_{j-1}) ↦ (ξ_{j+1}, ξ_j)`:
`D_j = [[t_j, b], [1, 0]]` with `t_j = -2 a x_j`. -/
def D (a b : ℝ) (x : ℤ → ℝ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * a * x j, b; 1, 0]

/-- `Pi a b x i k = D_{i+k-1} ⋯ D_{i+1} D_i`: the matrix that the paper writes `Π(i, i + k)`. -/
def Pi (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => D a b x (i + (k : ℤ)) * Pi a b x i k

/-- The vector `e = (1, 0)`. -/
def e : Fin 2 → ℝ :=
  ![1, 0]

/-- Euclidean length of a vector of the plane. -/
noncomputable def nrm (v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- `u × v = u₀ v₁ - u₁ v₀`: the determinant of the matrix with columns `u`, `v`.
`|u × v| = |u| |v| sin ∠(u, v)`. -/
def cross (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-! ## Saddles and sinks (the paper, Lemma 4) -/

/-- A real 2 × 2 matrix is a *saddle*: its characteristic polynomial is `(X - l₁)(X - l₂)` with real
numbers `|l₁| > 1 > |l₂|`. In words: it has real eigenvalues `l₁`, `l₂` with `|l₁| > 1 > |l₂|`. -/
def IsSaddle (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ,
    M.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
      1 < |l₁| ∧ |l₂| < 1

/-- A real 2 × 2 matrix is a *sink*: every complex root of its characteristic polynomial has modulus
below 1. -/
def IsSink (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1

/-! ## The block condition and the tree certificate (the paper, Definitions 5 and 7) -/

/-- The reference vector `u_n = Π(n - m, n) e`. -/
def uref (a b : ℝ) (m : ℕ) (x : ℤ → ℝ) (n : ℤ) : Fin 2 → ℝ :=
  Pi a b x (n - (m : ℤ)) m *ᵥ e

/-- The cone around `u` of half-angle `asin σ`: the non-zero vectors whose line makes an angle at most
`asin σ` with the line of `u`. For `0 ≤ σ < 1` and `u ≠ 0` that is `|u × v| ≤ σ |u| |v|`, because the
sine of the angle between the two lines is `|u × v| / (|u| |v|)`, the angle lies in `[0, π/2]`, and
the sine increases there. The paper writes `K_n` for `Cone σ (uref a b m x n)`. -/
def Cone (σ : ℝ) (u : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {v | v ≠ 0 ∧ |cross u v| ≤ σ * nrm u * nrm v}

/-- The block condition at the point `z_i` with length `ℓ`, for the constants `m`, `g`, `σ`
(the paper, Definition 5, with `z_i` in the place of `z_0`). With
`u = Π(i, i+m) e`, `P = Π(i+m, i+m+ℓ)`, `y = Π(i, i+ℓ) e`, `M = Π(i+ℓ, i+ℓ+m)`
there are numbers `0 < A ≤ |P u| / |u|`, `N ≥ ‖P‖₂`, `0 < G_y ≤ |M y| / |y|`, `0 < G_e ≤ |M e|` with
`A √(1 - σ²) - N σ ≥ g` and `b^ℓ σ / (A (A √(1 - σ²) - N σ)) + b^m / (G_y G_e) ≤ σ`. -/
def Block (a b : ℝ) (m : ℕ) (g σ : ℝ) (ℓ : ℕ) (x : ℤ → ℝ) (i : ℤ) : Prop :=
  ∃ A N Gy Ge : ℝ,
    0 < A ∧
    A * nrm (Pi a b x i m *ᵥ e) ≤ nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ (Pi a b x i m *ᵥ e)) ∧
    (∀ w : Fin 2 → ℝ, nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ w) ≤ N * nrm w) ∧
    0 < Gy ∧
    Gy * nrm (Pi a b x i ℓ *ᵥ e) ≤ nrm (Pi a b x (i + (ℓ : ℤ)) m *ᵥ (Pi a b x i ℓ *ᵥ e)) ∧
    0 < Ge ∧
    Ge ≤ nrm (Pi a b x (i + (ℓ : ℤ)) m *ᵥ e) ∧
    g ≤ A * Real.sqrt (1 - σ ^ 2) - N * σ ∧
    b ^ ℓ * σ / (A * (A * Real.sqrt (1 - σ ^ 2) - N * σ)) + b ^ m / (Gy * Ge) ≤ σ

/-- A tree certificate, as far as the proof uses it. `E`, `C` and `B ℓ` are the unions of the leaves
labelled E, C and B(ℓ); `ρ` is the half-side of the root square. The paper writes `𝒞` for `C`. -/
structure Certificate (a b : ℝ) (m : ℕ) (g σ ρ : ℝ) (E C : Set (ℝ × ℝ)) (B : ℕ → Set (ℝ × ℝ)) :
    Prop where
  /-- the root square is not degenerate -/
  rho_pos : 0 < ρ
  /-- `ρ ≥ R`, in the form the checker tests: `a ρ² - (1 + b) ρ - 1 ≥ 0` -/
  root : 0 ≤ a * ρ ^ 2 - (1 + b) * ρ - 1
  /-- the leaves tile the root square `[-ρ, ρ]²`: each of its points lies in a leaf, and a B leaf has
  length at least 1 -/
  cover : ∀ z : ℝ × ℝ, |z.1| ≤ ρ → |z.2| ≤ ρ → z ∈ E ∨ z ∈ C ∨ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ z ∈ B ℓ
  /-- no point of an E leaf lies on a bounded orbit -/
  empty : ∀ x : ℤ → ℝ, IsOrbit a b x → IsBounded x → ∀ i : ℤ, pt x i ∉ E
  /-- every point of a B(ℓ) leaf, `ℓ ≥ 1`, that lies on a bounded orbit satisfies the block condition
  with length ℓ. (Nothing is asked of `B 0`: the format has no leaf of length 0, and `cover` does not
  use one.) -/
  block : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℤ → ℝ, IsOrbit a b x → IsBounded x → ∀ i : ℤ, pt x i ∈ B ℓ →
    Block a b m g σ ℓ x i

/-! ## What the searches establish, and the claim (the paper, Section 4) -/

/-- The result of the search at period `p`: every periodic orbit of period `p` whose point
`z_0 = (x_{p-1}, x_0)` lies in a C leaf has `|tr Π(0, p)| > 1 + (-b)^p`. -/
def Searched (a b : ℝ) (C : Set (ℝ × ℝ)) (p : ℕ) : Prop :=
  ∀ x : ℤ → ℝ, IsOrbit a b x → (∀ n : ℤ, x (n + (p : ℤ)) = x n) → pt x 0 ∈ C →
    1 + (-b) ^ p < |(Pi a b x 0 p).trace|

/-- The Hénon map `H (x, y) = (1 - a x² + y, b x)`. -/
def H (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * z.1 ^ 2 + z.2, b * z.1)

/-- The Jacobian matrix of `H` at `z`. -/
def J (a b : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * a * z.1, 1; b, 0]

/-- The matrix of the derivative of `H^p` at `z`, by the chain rule:
`J(H^{p-1} z) ⋯ J(H z) J(z)`. -/
def DHpow (a b : ℝ) : ℕ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | p + 1, z => J a b ((H a b)^[p] z) * DHpow a b p z

/-- `C(N)`: for every `1 ≤ p ≤ N` and every `z` with `H^p z = z`, the matrix `DH^p(z)` has real
eigenvalues `|l₁| > 1 > |l₂|`. Every periodic point of period at most `N`, anywhere in the plane, is
a saddle. -/
def Claim (a b : ℝ) (N : ℕ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ z : ℝ × ℝ, (H a b)^[p] z = z → IsSaddle (DHpow a b p z)

/-- The finite conditions that the programs check. `cert`: the certificate, checked leaf by leaf
(the paper, Proposition 9). `searched`: the searches at every period to `N` (the paper,
Proposition 10). -/
structure Inputs (a b : ℝ) (m : ℕ) (g σ ρ : ℝ) (N : ℕ) (E C : Set (ℝ × ℝ))
    (B : ℕ → Set (ℝ × ℝ)) : Prop where
  cert : Certificate a b m g σ ρ E C B
  searched : ∀ p : ℕ, 1 ≤ p → p ≤ N → Searched a b C p

/-! ## Parts (the paper, Section 4: the search divided into parts) -/

/-- The leaf indices of part `K` of `N` on a certificate of `L` leaves:
`I(K, N) = { i : ⌊(K − 1) L / N⌋ ≤ i < ⌊K L / N⌋ }`, for `1 ≤ K ≤ N`. Division of natural numbers
rounds down. -/
def partIdx (L K N : ℕ) : Finset ℕ := Finset.Ico ((K - 1) * L / N) (K * L / N)

/-- `𝒞(I)`: the union of the C leaves whose index is in `I`. Here `leaf i` is the set of points of
the `i`-th leaf of the certificate if that leaf is labelled C, and the empty set if not. -/
def CoreOn (leaf : ℕ → Set (ℝ × ℝ)) (I : Finset ℕ) : Set (ℝ × ℝ) := ⋃ i ∈ I, leaf i

/-! ## A small certificate with the three kinds of leaf (for the check `inputs_can_hold_block`) -/

/-- The negative fixed point of the delay form at `a = 7/5`, `b = 3/10`: the negative root of
`(7/5) x² + (7/10) x - 1 = 0`, about `-1.1314`. -/
noncomputable def xminus : ℝ := (-7 - Real.sqrt 609) / 28

/-- E of the example: the points with a coordinate above `10/7` in absolute value. `10/7` is the
number `R` of Lemma 3 at `a = 7/5`, `b = 3/10`, and the root square has half-side `3/2 > 10/7`. -/
def exE : Set (ℝ × ℝ) := {z | 10 / 7 < |z.1| ∨ 10 / 7 < |z.2|}

/-- B of the example: `B 1` is the one point `(x₋, x₋)`, the negative fixed point, and there is no
other B leaf. -/
noncomputable def exB (ℓ : ℕ) : Set (ℝ × ℝ) := if ℓ = 1 then {(xminus, xminus)} else ∅

/-- C of the example: the rest of the plane. -/
noncomputable def exC : Set (ℝ × ℝ) := (exE ∪ exB 1)ᶜ

end Henon
