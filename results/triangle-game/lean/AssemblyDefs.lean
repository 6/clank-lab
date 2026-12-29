import TheoremMDefs

/-!
# The numerical input: what (L1) to (L6) say about one vertex `w`

Definitions only. No game here. All leaves have weight `1/q`; every error has its own name.
-/

namespace Assembly

open Finset

/-- The numbers of one `w`. `ι`: its retained leaves in the order of their joins; `κ`: the retained classes, each inside
`F ∖ W` or inside `C`. Masses of vertices are over `q²`, degrees and claims over `q`. All values of a leaf are those
just before its join. -/
structure Leaves (ι κ : Type) where
  q : ℝ
  S : ℝ
  /-- is the leaf in `F`? -/
  inner : ι → Bool
  /-- is the class in `C`? If not, it is in `F ∖ W` -/
  inC : κ → Bool
  /-- mass of the class -/
  V : κ → ℝ
  /-- the symmetric share of (L5) -/
  e : ι → ι → ℝ
  /-- `x_i`, `c_i`, `s_i` as in the game -/
  x : ι → ℝ
  c : ι → ℝ
  s : ι → ℝ
  /-- new vertices of leaf `i` in class `k`, and outside all retained classes (in `W` or `V₀`) -/
  new : ι → κ → ℝ
  rest : ι → ℝ
  f : ι → κ → ℝ
  u : ι → κ → ℝ
  /-- the leaves that break (L4) -/
  bad : ι → Bool
  /-- free mass of leaf `j` in `F ∖ W` and in `C` -/
  OF : ι → ℝ
  OC : ι → ℝ

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- The errors. `stop`: inner leaves; `row`: (L2) for `F ∖ W` and `C`; `leaf`: (L6); `free`: (L3); `sym`: `∫ρ` of
(L5); `rest`: new vertices in `W` and `V₀`; `bad`: weight of the bad leaves; `chance`: (L4) at the other leaves. -/
structure Errors where
  η : ℝ
  stop : ℝ
  row : ℝ
  leaf : ℝ
  free : ℝ
  sym : ℝ
  rest : ℝ
  bad : ℝ
  chance : ℝ

/-- **(L1) to (L6) for one `w`.** `a = 1 - 2n/q²` or a little less. -/
structure Facts (P : Leaves ι κ) (a : ℝ) (E : Errors) : Prop where
  q_pos : 0 < P.q
  /-- the degree of `w` is at most `q` -/
  card_le : (Fintype.card ι : ℝ) ≤ P.q
  S_nonneg : 0 ≤ P.S
  S_le_one : P.S ≤ 1
  /-- the stop -/
  inner_ge : P.S - E.stop ≤ ∑ i, if P.inner i then 1 / P.q else 0
  e_symm : ∀ i j, P.e i j = P.e j i
  e_nonneg : ∀ i j, 0 ≤ P.e i j
  e_le_one : ∀ i j, P.e i j ≤ 1
  x_nonneg : ∀ i, 0 ≤ P.x i
  c_nonneg : ∀ i, 0 ≤ P.c i
  s_nonneg : ∀ i, 0 ≤ P.s i
  new_nonneg : ∀ i k, 0 ≤ P.new i k
  rest_nonneg : ∀ i, 0 ≤ P.rest i
  f_nonneg : ∀ i k, 0 ≤ P.f i k
  u_nonneg : ∀ i k, 0 ≤ P.u i k
  /-- (L1) -/
  claims : ∀ i, P.c i = 1 - P.x i - ∑ k, P.new i k - P.rest i
  /-- (L2) for `F ∖ W` and for `C`, with the factor `1 - η` -/
  row_F : (1 - E.η) * ∑ i, 1 / P.q * (if P.inner i then P.c i else 0) +
    ∑ i, 1 / P.q * ∑ k, (if P.inC k then 0 else P.new i k) ≤ (P.S ^ 2 - a) / 2 + E.row
  row_C : (1 - E.η) * ∑ i, 1 / P.q * (if P.inner i then 0 else P.c i) +
    ∑ i, 1 / P.q * ∑ k, (if P.inC k then P.new i k else 0) ≤ (1 - P.S ^ 2) / 2 + E.row
  /-- new vertices of `w` in `W` and `V₀` are different ones -/
  rest_le : ∑ i, 1 / P.q * P.rest i ≤ E.rest
  /-- (L3) -/
  free_le : ∀ j, P.OF j + P.OC j ≤ (P.s j ^ 2 - a) / 2 + E.free
  /-- (L4) -/
  chance : ∀ i, P.bad i = false → ∑ k, max (P.new i k - P.f i k * P.u i k) 0 ≤ E.chance
  bad_le : ∑ i, (if P.bad i then 1 / P.q else 0) ≤ E.bad
  /-- (L5), integrated -/
  sym : ∑ i, 1 / P.q * max (P.x i - ∑ j with j < i, 1 / P.q * P.e i j) 0 ≤ E.sym
  /-- (L6), for every `j` -/
  leaf_F : ∀ j, (1 - E.η) * ∑ i, 1 / P.q * (if P.inner i then P.e i j * P.c i else 0) ≤ P.OF j + E.leaf
  leaf_C : ∀ j, (1 - E.η) * ∑ i, 1 / P.q * (if P.inner i then 0 else P.e i j * P.c i) ≤ P.OC j + E.leaf
  /-- the classes -/
  V_pos : ∀ k, 0 < P.V k
  V_C : ∑ k, (if P.inC k then P.V k else 0) ≤ (1 - P.S ^ 2) / 2
  V_F : ∑ k, (if P.inC k then 0 else P.V k) ≤ (P.S ^ 2 - a) / 2
  degree : ∀ i, ∑ k, P.f i k ≤ 1 - P.s i
  /-- what `w`'s earlier joins closed stays closed -/
  u_le : ∀ i k, P.V k * P.u i k ≤ P.V k - ∑ j with j < i, 1 / P.q * P.new j k

/-- **The errors are small against `τ`,** and one leaf is small against each class. -/
structure Small (P : Leaves ι κ) (E : Errors) (τ : ℝ) : Prop where
  η_nonneg : 0 ≤ E.η
  stop : E.stop ≤ τ
  row : E.η + E.row + (E.sym + E.rest + E.bad) ≤ τ
  leaf : E.η + E.leaf + (E.sym + E.rest + E.bad) ≤ τ
  free : E.free ≤ τ
  chance : E.chance ≤ τ
  mesh : ∀ k, 1 / P.q ≤ τ * P.V k

/-- `x'_i = min(x_i, ∫_(j<i) e(i,j) dj)`. -/
noncomputable def Leaves.x' (P : Leaves ι κ) (i : ι) : ℝ := min (P.x i) (∑ j with j < i, 1 / P.q * P.e i j)

/-- `n_ik`: the new vertices, but none at a bad leaf. -/
def Leaves.n (P : Leaves ι κ) (i : ι) (k : κ) : ℝ := if P.bad i then 0 else P.new i k

/-- `c'_i = 1 - x'_i - Σ_k n_ik`. -/
noncomputable def Leaves.c' (P : Leaves ι κ) (i : ι) : ℝ := 1 - P.x' i - ∑ k, P.n i k

/-- The masses for Theorem M. -/
noncomputable def Leaves.play (P : Leaves ι κ) : TheoremM.Play ι κ where
  w := fun _ => 1 / P.q
  inner := P.inner
  S := P.S
  e := P.e
  x := P.x'
  c := P.c'
  s := P.s
  inC := P.inC
  V := P.V
  n := P.n
  f := P.f
  u := P.u
  OF := P.OF
  OC := P.OC

end Assembly
