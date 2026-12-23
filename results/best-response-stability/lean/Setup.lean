import Mathlib

/-!
Definitions. The published objects are at the top (`BestReply`, `IsBRSolution`,
`IsEquilibrium`, `IsRescaledZeroSum`). `Play` is the auxiliary undamped system.
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

noncomputable section

namespace HofbauerBR

/-- A mixed strategy: a probability vector. -/
def IsMixed {n : ℕ} (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Mixed best replies to a vector of pure payoffs: probability vectors
supported on the maximisers. -/
def BestReply {n : ℕ} (payoff : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {r | IsMixed r ∧ ∀ i, r i ≠ 0 → ∀ j, payoff j ≤ payoff i}

/-- A solution on `[0, ∞)` of the best-response inclusion
`x' ∈ BR(y) - x`, `y' ∈ BR(x) - y`: locally absolutely continuous, in the
strategy space, and satisfying the inclusion at almost every time. -/
structure IsBRSolution {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ) : Prop where
  acx : ∀ T, 0 ≤ T → ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T
  acy : ∀ T, 0 ≤ T → ∀ j, AbsolutelyContinuousOnInterval (fun t => y t j) 0 T
  memx : ∀ t, 0 ≤ t → IsMixed (x t)
  memy : ∀ t, 0 ≤ t → IsMixed (y t)
  incl : ∀ᵐ t, 0 < t →
    (∃ r ∈ BestReply (A *ᵥ y t), HasDerivAt x (r - x t) t) ∧
    (∃ q ∈ BestReply (x t ᵥ* B), HasDerivAt y (q - y t) t)

/-- Nash equilibrium. -/
def IsEquilibrium {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  p ∈ BestReply (A *ᵥ q) ∧ q ∈ BestReply (p ᵥ* B)

/-- `a_ij = d_ij + c_j`, `b_ij = c d_ij + d_i` with `c < 0`. -/
def IsRescaledZeroSum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ c < 0, ∃ (D : Matrix (Fin m) (Fin n) ℝ) (α : Fin n → ℝ) (β : Fin m → ℝ),
    ∀ i j, A i j = D i j + α j ∧ B i j = c * D i j + β i

/-- Lyapunov stability of `(p, q)`, over every solution. -/
def IsStable {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, IsBRSolution A B x y →
    dist (x 0) p < δ → dist (y 0) q < δ →
    ∀ t, 0 ≤ t → dist (x t) p < ε ∧ dist (y t) q < ε

/-- Every solution, from any start, is within `ε` of `(p, q)` after a time depending only on `ε`. -/
def IsUniformlyAttracting {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ x y, IsBRSolution A B x y →
    ∀ t, T ≤ t → dist (x t) p < ε ∧ dist (y t) q < ε

/-- The payoffs that vary. The other entries are fixed: `210` and `5` set the two scales. -/
structure Payoffs where
  a : ℝ
  α : ℝ
  L : ℝ
  β : ℝ
  e : ℝ
  f : ℝ
  C : ℝ

/-- Row player's payoffs. -/
def rowM (g : Payoffs) : Matrix (Fin 3) (Fin 3) ℝ := !![g.a, g.α, g.β; 0, g.L, 0; 0, 0, 210]
/-- Column player's payoffs. -/
def colM (g : Payoffs) : Matrix (Fin 3) (Fin 3) ℝ := !![0, g.e, g.f; 0, 0, 5; g.C, 0, 0]

/-- The payoffs are within `1/1000` of `70, 35, 1400, 128, 480, 464, 150`. -/
class Near (g : Payoffs) : Prop where
  a : |g.a - 70| ≤ 1 / 1000
  α : |g.α - 35| ≤ 1 / 1000
  L : |g.L - 1400| ≤ 1 / 1000
  β : |g.β - 128| ≤ 1 / 1000
  e : |g.e - 480| ≤ 1 / 1000
  f : |g.f - 464| ≤ 1 / 1000
  C : |g.C - 150| ≤ 1 / 1000

/-- Bounds for the products of the payoffs with a nonnegative number. -/
lemma Near.bd (g : Payoffs) [h : Near g] {t : ℝ} (ht : 0 ≤ t) :
    (70 - 1 / 1000) * t ≤ g.a * t ∧ g.a * t ≤ (70 + 1 / 1000) * t ∧
    (35 - 1 / 1000) * t ≤ g.α * t ∧ g.α * t ≤ (35 + 1 / 1000) * t ∧
    (1400 - 1 / 1000) * t ≤ g.L * t ∧ g.L * t ≤ (1400 + 1 / 1000) * t ∧
    (128 - 1 / 1000) * t ≤ g.β * t ∧ g.β * t ≤ (128 + 1 / 1000) * t ∧
    (480 - 1 / 1000) * t ≤ g.e * t ∧ g.e * t ≤ (480 + 1 / 1000) * t ∧
    (464 - 1 / 1000) * t ≤ g.f * t ∧ g.f * t ≤ (464 + 1 / 1000) * t ∧
    (150 - 1 / 1000) * t ≤ g.C * t ∧ g.C * t ≤ (150 + 1 / 1000) * t := by
  obtain ⟨a1, a2⟩ := abs_le.1 h.a; obtain ⟨b1, b2⟩ := abs_le.1 h.α; obtain ⟨c1, c2⟩ := abs_le.1 h.L
  obtain ⟨d1, d2⟩ := abs_le.1 h.β; obtain ⟨e1, e2⟩ := abs_le.1 h.e; obtain ⟨f1, f2⟩ := abs_le.1 h.f
  obtain ⟨k1, k2⟩ := abs_le.1 h.C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- `bd g t` adds the bounds for the products with `t`, once `0 ≤ t` follows linearly. -/
macro "bd " g:term:max t:term:max : tactic =>
  `(tactic| obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      Near.bd $g (t := $t) (by linarith))

lemma Near.pos (g : Payoffs) [Near g] : 0 < g.a ∧ 0 < g.α ∧ 0 < g.L ∧ 0 < g.β ∧ 0 < g.e ∧ 0 < g.f ∧
    0 < g.C ∧ 0 < g.L - g.α ∧ 0 < g.e - g.f ∧ 0 < 210 - g.β := by
  bd g (1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Inside an open interval, the products of a positive coefficient with the times to its ends. -/
macro "sg " c:term:max h:term:max : tactic =>
  `(tactic| (have := mul_pos $c (sub_pos.2 (And.left $h)); have := mul_pos $c (sub_pos.2 (And.right $h))))

/-- Row scores from cumulative column play. -/
def U (g : Payoffs) (Q : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  ![g.a * Q 0 t + g.α * Q 1 t + g.β * Q 2 t, g.L * Q 1 t, 210 * Q 2 t] i
/-- Column scores from cumulative row play. -/
def V (g : Payoffs) (R : Fin 3 → ℝ → ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  ![g.C * R 2 t, g.e * R 0 t, g.f * R 0 t + 5 * R 1 t] j

@[simp] lemma U0 (g Q t) : U g Q 0 t = g.a * Q 0 t + g.α * Q 1 t + g.β * Q 2 t := rfl
@[simp] lemma U1 (g Q t) : U g Q 1 t = g.L * Q 1 t := rfl
@[simp] lemma U2 (g Q t) : U g Q 2 t = 210 * Q 2 t := rfl
@[simp] lemma V0 (g R t) : V g R 0 t = g.C * R 2 t := rfl
@[simp] lemma V1 (g R t) : V g R 1 t = g.e * R 0 t := rfl
@[simp] lemma V2 (g R t) : V g R 2 t = g.f * R 0 t + 5 * R 1 t := rfl

/-- The undamped system started with all scores tied. `R i t` and `Q j t` are
the times for which the actions have been used. An action that is not a best
reply throughout an interval is not used in it. -/
structure Play (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) : Prop where
  R_zero : ∀ i, R i 0 = 0
  Q_zero : ∀ i, Q i 0 = 0
  R_mono : ∀ i, MonotoneOn (R i) (Ici 0)
  Q_mono : ∀ i, MonotoneOn (Q i) (Ici 0)
  R_sum : ∀ t, 0 ≤ t → R 0 t + R 1 t + R 2 t = t
  Q_sum : ∀ t, 0 ≤ t → Q 0 t + Q 1 t + Q 2 t = t
  R_comp : ∀ i s t, 0 ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ∃ j, U g Q i τ < U g Q j τ) → R i s = R i t
  Q_comp : ∀ i s t, 0 ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ∃ j, V g R i τ < V g R j τ) → Q i s = Q i t

/-- All row scores tie and all column scores tie. -/
def Tied (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (t : ℝ) : Prop :=
  U g Q 0 t = U g Q 1 t ∧ U g Q 0 t = U g Q 2 t ∧ V g R 0 t = V g R 1 t ∧ V g R 0 t = V g R 2 t

end HofbauerBR
