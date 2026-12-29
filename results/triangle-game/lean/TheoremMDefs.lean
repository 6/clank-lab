import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Basic.Real.Basic

/-!
# Theorem M: the statement

The masses that a win of Maker would leave behind, and limits 1 to 4, each up
to an error `τ`. Definitions only.

Units: degrees and claims per vertex in `q`, masses (numbers of vertices) in `q²`,
`a = 1 - 2/β`. A leaf of `w` is an `i : ι`; the order of `ι` is the order of the joins. An integral `∫ … di` over
leaves is a sum with weights `w i`.
A class of vertices that can be new vertices is a `k : κ`; it may contain leaves as well.
-/

namespace TheoremM

open Finset

/-- The masses. `ι`: leaves in the order of their joins. `κ`: classes of new vertices. -/
structure Play (ι κ : Type) where
  /-- weight of a leaf -/
  w : ι → ℝ
  /-- is the leaf an inner one (in `F`)? If not, it is an outer one (in `C`) -/
  inner : ι → Bool
  /-- `S` -/
  S : ℝ
  /-- `e(i,j)`: share of free pairs between leaves `i` and `j` -/
  e : ι → ι → ℝ
  /-- `x_i`, `c_i`, and `s_i = 1 - d_i` -/
  x : ι → ℝ
  c : ι → ℝ
  s : ι → ℝ
  /-- is the class in `C`? If not, it is in `F` -/
  inC : κ → Bool
  /-- mass of a class -/
  V : κ → ℝ
  /-- new vertices that leaf `i` brings in class `k`: `N_ik` for a class in `C`, `p_ik` for one in `F` -/
  n : ι → κ → ℝ
  /-- degree of leaf `i` into class `k`: `f_ik` for a class in `C`, the part of `γ_i` for one in `F` -/
  f : ι → κ → ℝ
  /-- share of class `k` that is still open when leaf `i` joins -/
  u : ι → κ → ℝ
  /-- `O_j^F` and `O_j^C` -/
  OF : ι → ℝ
  OC : ι → ℝ

namespace Play

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] (P : Play ι κ)

/-- `N_i`: new vertices of leaf `i` in `C`. -/
def N (i : ι) : ℝ := ∑ k, if P.inC k then P.n i k else 0

/-- `p_i`: new vertices of leaf `i` in `F`. -/
def p (i : ι) : ℝ := ∑ k, if P.inC k then 0 else P.n i k

/-- `D = 1 - t`, the degree of `w`. -/
def D : ℝ := ∑ i, P.w i

/-- **Limits 1 to 4, each up to `τ`.** -/
structure Limits (a τ : ℝ) : Prop where
  -- The frame: `D ≤ 1` (that is `t ≥ 0`), `0 ≤ S ≤ 1`, "the inner ones have measure `S` at least".
  w_nonneg : ∀ i, 0 ≤ P.w i
  D_le_one : P.D ≤ 1
  S_nonneg : 0 ≤ P.S
  S_le_one : P.S ≤ 1
  inner_ge : P.S - τ ≤ ∑ i, if P.inner i then P.w i else 0
  -- `e` symmetric, `0 ≤ e ≤ 1`
  e_symm : ∀ i j, P.e i j = P.e j i
  e_nonneg : ∀ i j, 0 ≤ P.e i j
  e_le_one : ∀ i j, P.e i j ≤ 1
  -- Limit 1: `c_i = 1 - x_i - N_i - p_i ≥ 0`, `x_i ≤ ∫_{j<i} e(i,j) dj`
  c_nonneg : ∀ i, 0 ≤ P.c i
  c_ge : ∀ i, 1 - P.x i - P.N i - P.p i - τ ≤ P.c i
  x_le : ∀ i, P.x i ≤ ∑ j with j < i, P.w j * P.e i j + τ
  -- Limit 2: `∫_inner c + ∫_all p ≤ F = (S² - a)/2` and `∫_outer c + ∫_all N ≤ C = (1 - S²)/2`
  row_F : ∑ i, P.w i * ((if P.inner i then P.c i else 0) + P.p i) ≤ (P.S ^ 2 - a) / 2 + τ
  row_C : ∑ i, P.w i * ((if P.inner i then 0 else P.c i) + P.N i) ≤ (1 - P.S ^ 2) / 2 + τ
  -- Limit 3: `∫_inner e(i,j)c_i di ≤ O_j^F`, `∫_outer e(i,j)c_i di ≤ O_j^C`, `O_j^F + O_j^C ≤ (s_j² - a)/2`
  s_nonneg : ∀ j, 0 ≤ P.s j
  leaf_F : ∀ j, ∑ i, P.w i * (if P.inner i then P.e i j * P.c i else 0) ≤ P.OF j + τ
  leaf_C : ∀ j, ∑ i, P.w i * (if P.inner i then 0 else P.e i j * P.c i) ≤ P.OC j + τ
  leaf_sum : ∀ j, P.OF j + P.OC j ≤ (P.s j ^ 2 - a) / 2 + τ
  -- Limit 4, class by class: `N_ik ≤ f_ik·u_k`, where new vertices of earlier leaves have left the open share `u_k`;
  -- degrees add up to `d_i = 1 - s_i`; the classes of `C` have mass `C` at most, those of `F` mass `F`
  V_pos : ∀ k, 0 < P.V k
  V_C : ∑ k, (if P.inC k then P.V k else 0) ≤ (1 - P.S ^ 2) / 2 + τ
  V_F : ∑ k, (if P.inC k then 0 else P.V k) ≤ (P.S ^ 2 - a) / 2 + τ
  n_nonneg : ∀ i k, 0 ≤ P.n i k
  f_nonneg : ∀ i k, 0 ≤ P.f i k
  degree : ∀ i, ∑ k, P.f i k ≤ 1 - P.s i
  u_nonneg : ∀ i k, 0 ≤ P.u i k
  u_le : ∀ i k, P.V k * P.u i k ≤ P.V k - ∑ j with j < i, P.w j * P.n j k
  chance : ∀ i, ∑ k, max (P.n i k - P.f i k * P.u i k) 0 ≤ τ
  -- The leaves are fine: one leaf brings at most the part `τ` of a class (an integral over leaves has this for free)
  mesh : ∀ i k, P.w i * P.n i k ≤ τ * P.V k

end Play

end TheoremM
