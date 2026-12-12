/-
  GraphDef.lean — Faithful pure Lean 4.34.0 definition of the Lazebnik–Ustimenko
  bipartite graph `D(k, q)`, its connected component `CD(k, q)`, its automorphism
  group `Aut(CD(k, q))`, and the faithful target statement `ErskineConjecture`
  (with the intended modulus on `k`, correcting the `q`-for-`k` typo in Erskine
  2017 Conjecture 7.10 and Lazebnik–Wang 2025 Conjecture 5).

  Also proves directly on the graph definition (zero sorry, zero custom axioms):
  - `zeroPoint_adj_zeroLine`: `(0) ~ [0]` in `CD(k, q)`
  - `dkq_unique_line` & `dkq_unique_point`: unique neighbor per first coordinate
  - `dkq_c4_free` & `cd_c4_free`: `D(k, q)` and `CD(k, q)` are C_4-free for `k ≥ 2`

  Also defines the generators of `K` (shifts, scalings, field automorphisms) and states
  Theorem 1(1) as `KGeneratorsAct` and `SidePreservingGeneration` (with `SidePreservingOrder`
  and `BasePathRigidity`) and Theorem 1(2) as `SideSwapCriterion`.

  NOTE: none of these statements, nor `ErskineConjecture`, is proved in Lean here; the group-theoretic
  and graph-action steps of the paper are written proofs outside Lean.
-/

import ErskineCore

open ErskineCore

namespace ErskineGraph

/-! ### 1. Finite cardinality and finite fields of odd order `q = p ^ e > 3` -/

/-- Explicit bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Exact finite cardinality `|α| = n`. -/
def HasCard (α : Type) (n : Nat) : Prop :=
  Nonempty (Bijection α (Fin n))

/--
  Finite field `F` of odd prime-power order `q = p ^ e > 3`, extending `OddFieldGe5 F`
  so all field axioms and `OddFieldGe5.w2q_distance6_characterization` apply directly.
-/
structure OddFiniteFieldGe5 (F : Type) extends OddFieldGe5 F where
  p : Nat
  e : Nat
  hp_prime : NatPrime p
  hp_odd : p % 2 = 1
  he : 1 ≤ e
  hq_gt3 : 3 < p ^ e
  card : HasCard F (p ^ e)

/-! ### 2. Exact definition of `D(k, q)` and `CD(k, q)` (`LU95` / `2503.07915` §5.1) -/

/-- Points `(p_1, ..., p_k) ∈ F^k` (0-indexed: `P 0 = p_1`, ..., `P (i) = p_{i+1}`). -/
abbrev Point (F : Type) (k : Nat) := Fin k → F

/-- Lines `[l_1, ..., l_k] ∈ F^k` (0-indexed: `L 0 = l_1`, ..., `L (i) = l_{i+1}`). -/
abbrev Line (F : Type) (k : Nat) := Fin k → F

/--
  Right-hand side `f_{i+1}(P, L)` of the `(i+1)`-th incidence equation `l_{i+1} + p_{i+1} = f_{i+1}`
  in `D(k, q)` (`2503.07915` §5.1, `1 ≤ i < k`):
  - `i = 1` (`j = 2`): `p_1 * l_1`
  - `i = 2` (`j = 3`): `p_1 * l_2`
  - `i = 3` (`j = 4`): `l_1 * p_2`
  - `i ≥ 4` (`j = i + 1 ≥ 5`): `p_1 * l_{j-2}` if `j % 4 ∈ {2, 3}`, else `l_1 * p_{j-2}`.
-/
def dkqRhs {F : Type} (K : OddFieldGe5 F) (k : Nat)
    (P : Point F k) (L : Line F k) (i : Fin k) (hi : 1 ≤ i.val) : F :=
  if h1 : i.val = 1 then
    K.mul (P ⟨0, by omega⟩) (L ⟨0, by omega⟩)
  else if h2 : i.val = 2 then
    K.mul (P ⟨0, by omega⟩) (L ⟨1, by omega⟩)
  else if h3 : i.val = 3 then
    K.mul (L ⟨0, by omega⟩) (P ⟨1, by omega⟩)
  else if (i.val + 1) % 4 = 2 ∨ (i.val + 1) % 4 = 3 then
    K.mul (P ⟨0, by omega⟩) (L ⟨i.val - 2, by omega⟩)
  else
    K.mul (L ⟨0, by omega⟩) (P ⟨i.val - 2, by omega⟩)

/-- Point-line incidence in `D(k, q)`. -/
def DkqAdj {F : Type} (K : OddFieldGe5 F) (k : Nat) (P : Point F k) (L : Line F k) : Prop :=
  ∀ (i : Fin k) (hi : 1 ≤ i.val), K.add (L i) (P i) = dkqRhs K k P L i hi

/-- Bipartite vertex set `𝒫_k ⊔ ℒ_k` of `D(k, q)`. -/
abbrev DkqVert (F : Type) (k : Nat) := Sum (Point F k) (Line F k)

/-- Symmetric adjacency relation of `D(k, q)`. -/
def DkqEdge {F : Type} (K : OddFieldGe5 F) (k : Nat) : DkqVert F k → DkqVert F k → Prop
  | Sum.inl P, Sum.inr L => DkqAdj K k P L
  | Sum.inr L, Sum.inl P => DkqAdj K k P L
  | _, _ => False

/-- Inductive graph reachability from a base vertex `src`. -/
inductive Reachable {V : Type} (E : V → V → Prop) (src : V) : V → Prop
  | refl : Reachable E src src
  | step {u v : V} : Reachable E src u → E u v → Reachable E src v

/-- The all-zero point `(0, ..., 0)` and all-zero line `[0, ..., 0]`. -/
def zeroPoint {F : Type} (K : OddFieldGe5 F) (k : Nat) : Point F k := fun _ => K.zero
def zeroLine {F : Type} (K : OddFieldGe5 F) (k : Nat) : Line F k := fun _ => K.zero

/-- Vertex set of the connected component `CD(k, q)` containing `(0, ..., 0)`. -/
def CDVert {F : Type} (K : OddFieldGe5 F) (k : Nat) : Type :=
  { v : DkqVert F k // Reachable (DkqEdge K k) (Sum.inl (zeroPoint K k)) v }

/-- Adjacency relation of `CD(k, q)`. -/
def CDEdge {F : Type} (K : OddFieldGe5 F) (k : Nat) (u v : CDVert K k) : Prop :=
  DkqEdge K k u.val v.val

/-! ### 3. Automorphism group `Aut(CD(k, q))` and faithful statement of Erskine's Conjecture -/

/-- Automorphism of an undirected graph `(V, E)`. -/
structure GraphAut (V : Type) (E : V → V → Prop) where
  toFun : V → V
  invFun : V → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_edge : ∀ u v, E (toFun u) (toFun v) ↔ E u v

/-- Full automorphism group `Aut(CD(k, q))`. -/
abbrev CDAut {F : Type} (K : OddFieldGe5 F) (k : Nat) :=
  GraphAut (CDVert K k) (CDEdge K k)

/--
  Faithful statement of Erskine's (2017) conjecture (intended modulus on `k`,
  correcting the `q`-for-`k` typo in Erskine 2017 Conj. 7.10 and arXiv:2503.07915 Conj. 5.15):
  for every `k ≥ 3` and every finite field `F` of odd prime-power order `q = p ^ e > 3`,
  `|Aut(CD(k, q))| = (if k % 4 = 3 then 1 else 2) * e * q^(m + 1) * (q - 1)^2`,
  where `m = k - ⌊(k - 2) / 4⌋`.
-/
def ErskineConjecture {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  let m := k - (k - 2) / 4
  let q := K.p ^ K.e
  let fac := if k % 4 = 3 then 1 else 2
  HasCard (CDAut K.toOddFieldGe5 k) (fac * K.e * q ^ (m + 1) * (q - 1) ^ 2)

/-! ### 3b. Statements of Theorem 1(1) and Theorem 1(2) (NOT proved in Lean) -/

/-- `true` on points, `false` on lines. -/
def isPointVert {F : Type} {k : Nat} : DkqVert F k → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- The automorphism maps points to points and lines to lines. -/
def IsSidePreserving {F : Type} {K : OddFieldGe5 F} {k : Nat} (g : CDAut K k) : Prop :=
  ∀ v : CDVert K k, isPointVert (g.toFun v).val = isPointVert v.val

/-- The automorphism maps points to lines and lines to points. -/
def IsSideSwapping {F : Type} {K : OddFieldGe5 F} {k : Nat} (g : CDAut K k) : Prop :=
  ∀ v : CDVert K k, isPointVert (g.toFun v).val = !isPointVert v.val

/-- `σ : F → F` is a field automorphism (additive, multiplicative, `σ 1 = 1`; on a finite
    field such a map is bijective). -/
def IsFieldAut {F : Type} (K : OddFieldGe5 F) (σ : F → F) : Prop :=
  (∀ x y, σ (K.add x y) = K.add (σ x) (σ y)) ∧
  (∀ x y, σ (K.mul x y) = K.mul (σ x) (σ y)) ∧ σ K.one = K.one

/-- Apply `σ` to every coordinate of a point or a line. -/
def mapVert {F : Type} {k : Nat} (σ : F → F) : DkqVert F k → DkqVert F k
  | Sum.inl P => Sum.inl (fun i => σ (P i))
  | Sum.inr L => Sum.inr (fun i => σ (L i))

/-- `(1, 0, ..., 0)`, as a point or as a line. -/
def unitVec {F : Type} (K : OddFieldGe5 F) (k : Nat) : Fin k → F :=
  fun i => if i.val = 0 then K.one else K.zero

/-- Theorem 1(1), order: the automorphisms of `CD(k, q)` preserving points and lines
    number `e q^(m+1) (q-1)^2`, where `m = k - ⌊(k - 2) / 4⌋`. NOT proved in Lean. -/
def SidePreservingOrder {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  let m := k - (k - 2) / 4
  let q := K.p ^ K.e
  HasCard { g : CDAut K.toOddFieldGe5 k // IsSidePreserving g } (K.e * q ^ (m + 1) * (q - 1) ^ 2)

/-- Theorem 1(1), structure: an automorphism preserving points and lines that fixes the
    base path `[1,0,...,0] ~ (0) ~ [0] ~ (1,0,...,0)` vertex by vertex applies one field
    automorphism to every coordinate. With the transitivity of `K` on such paths
    (Lemma 3(5) of the paper), this identifies `Aut⁺(CD(k, q))` with `K`. NOT proved in Lean. -/
def BasePathRigidity {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  ∀ g : CDAut K.toOddFieldGe5 k, IsSidePreserving g →
    (∀ v : CDVert K.toOddFieldGe5 k,
      (v.val = Sum.inr (unitVec K.toOddFieldGe5 k) ∨ v.val = Sum.inl (zeroPoint K.toOddFieldGe5 k) ∨
       v.val = Sum.inr (zeroLine K.toOddFieldGe5 k) ∨ v.val = Sum.inl (unitVec K.toOddFieldGe5 k)) →
      (g.toFun v).val = v.val) →
    ∃ σ : F → F, IsFieldAut K.toOddFieldGe5 σ ∧
      ∀ v : CDVert K.toOddFieldGe5 k, (g.toFun v).val = mapVert σ v.val

/-- Theorem 1(2): `CD(k, q)` has an automorphism exchanging points and lines if and only if
    `k mod 4 ≠ 3`, and then it has one that is an involution. NOT proved in Lean. -/
def SideSwapCriterion {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  ((∃ g : CDAut K.toOddFieldGe5 k, IsSideSwapping g) ↔ k % 4 ≠ 3) ∧
  (k % 4 ≠ 3 → ∃ g : CDAut K.toOddFieldGe5 k,
      IsSideSwapping g ∧ ∀ v, g.toFun (g.toFun v) = v)

/-! ### 3c. The generators of `K` and the statement `Aut⁺(CD(k, q)) = K` (NOT proved in Lean)

  The shifts `t_{0,x}`, `t_{1,y}` and scalings `m_{a,b}` of Section 2 of the paper, written in
  the coordinates `p_1, ..., p_k` (1-based index `n` below). The paper's string coordinates
  correspond as `p_1, p_2, p_3, p_4, p_5, p_6, ... ↔ *, η, 0, 1, 01, 10, ...`; in general
  `p_{4s-1}, p_{4s}, p_{4s+1}, p_{4s+2} ↔ (01)^{s-1}0, (10)^{s-1}1, (01)^s, (10)^s`.
  Every coordinate a formula reads has a smaller index, so each map is defined for every `k`. -/

/-- Coordinate `n` (1-based) of a vector; `0` out of range (never used in range `1..k`). -/
def coord {F : Type} (K : OddFieldGe5 F) {k : Nat} (v : Fin k → F) (n : Nat) : F :=
  if h : 1 ≤ n ∧ n ≤ k then v ⟨n - 1, by omega⟩ else K.zero

/-- `a ^ n` in the field structure. -/
def fpow {F : Type} (K : OddFieldGe5 F) (a : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul a (fpow K a n)

/-- The shift `t_{0,x}` on a point (Appendix B.1 of the paper, equation (t0)). -/
def shift0Point {F : Type} (K : OddFieldGe5 F) {k : Nat} (x : F) (P : Point F k) : Point F k :=
  fun i =>
    let n := i.val + 1
    let g := coord K P
    if n = 1 then K.add (g 1) x
    else if n = 2 then g 2
    else if n = 3 then K.add (g 3) (K.mul x (g 2))
    else if n % 4 = 0 then g n
    else if n % 4 = 1 then K.add (g n) (K.mul x (g (n - 1)))
    else if n % 4 = 2 then g n
    else K.add (g n) (K.mul x (g (n - 1)))

/-- The shift `t_{0,x}` on a line (Appendix B.1 of the paper, equation (t0)). -/
def shift0Line {F : Type} (K : OddFieldGe5 F) {k : Nat} (x : F) (L : Line F k) : Line F k :=
  fun i =>
    let n := i.val + 1
    let g := coord K L
    if n = 1 then g 1
    else if n = 2 then K.add (g 2) (K.mul x (g 1))
    else if n = 3 then K.add (g 3) (K.add (K.mul (K.add x x) (g 2)) (K.mul (K.mul x x) (g 1)))
    else if n % 4 = 0 then g n
    else if n % 4 = 1 then K.add (g n) (K.mul x (g (n - 1)))
    else if n % 4 = 2 then K.add (g n) (K.mul x (g (n - 2)))
    else K.add (g n) (K.add (K.mul x (K.add (g (n - 2)) (g (n - 1)))) (K.mul (K.mul x x) (g (n - 3))))

/-- The shift `t_{1,y}` on a point (Appendix B.1 of the paper, explicit form of `Ψ t_{0,y} Ψ⁻¹`). -/
def shift1Point {F : Type} (K : OddFieldGe5 F) {k : Nat} (y : F) (P : Point F k) : Point F k :=
  fun i =>
    let n := i.val + 1
    let g := coord K P
    if n = 1 then g 1
    else if n = 2 then K.add (g 2) (K.mul y (g 1))
    else if n = 3 then g 3
    else if n = 4 then K.add (g 4) (K.add (K.mul (K.add y y) (g 2)) (K.mul (K.mul y y) (g 1)))
    else if n % 4 = 3 then g n
    else if n % 4 = 2 then K.add (g n) (K.mul y (g (n - 3)))
    else if n % 4 = 1 then K.add (g n) (K.mul y (g (n - 2)))
    else K.add (g n) (K.add (K.mul y (K.add (g (n - 2)) (g (n - 3)))) (K.mul (K.mul y y) (g (n - 5))))

/-- The shift `t_{1,y}` on a line (Appendix B.1 of the paper, explicit form of `Ψ t_{0,y} Ψ⁻¹`). -/
def shift1Line {F : Type} (K : OddFieldGe5 F) {k : Nat} (y : F) (L : Line F k) : Line F k :=
  fun i =>
    let n := i.val + 1
    let g := coord K L
    if n = 1 then K.add (g 1) y
    else if n = 2 then g 2
    else if n = 3 then g 3
    else if n = 4 then K.add (g 4) (K.mul y (g 2))
    else if n % 4 = 3 then g n
    else if n % 4 = 2 then K.add (g n) (K.mul y (g (n - 3)))
    else if n % 4 = 1 then g n
    else K.add (g n) (K.mul y (g (n - 3)))

/-- The factor `a^{1+n_0(γ)} b^{1+n_1(γ)}` by which `m_{a,b}` multiplies coordinate `n ≥ 2`,
    where `γ` is the string of coordinate `n` and `n_0, n_1` count its zeros and ones. -/
def scaleFactor {F : Type} (K : OddFieldGe5 F) (a b : F) (n : Nat) : F :=
  if n % 4 = 3 then K.mul (fpow K a ((n + 1) / 4 + 1)) (fpow K b ((n + 1) / 4))
  else if n % 4 = 0 then K.mul (fpow K a (n / 4)) (fpow K b (n / 4 + 1))
  else if n % 4 = 1 then K.mul (fpow K a ((n - 1) / 4 + 1)) (fpow K b ((n - 1) / 4 + 1))
  else K.mul (fpow K a ((n - 2) / 4 + 1)) (fpow K b ((n - 2) / 4 + 1))

/-- The scaling `m_{a,b}`: `p_1 ↦ a p_1` on points, `l_1 ↦ b l_1` on lines, and coordinate
    `n ≥ 2` multiplied by `scaleFactor a b n` on both. -/
def scaleVert {F : Type} (K : OddFieldGe5 F) {k : Nat} (a b : F) : DkqVert F k → DkqVert F k
  | Sum.inl P => Sum.inl (fun i => if i.val = 0 then K.mul a (P i)
      else K.mul (scaleFactor K a b (i.val + 1)) (P i))
  | Sum.inr L => Sum.inr (fun i => if i.val = 0 then K.mul b (L i)
      else K.mul (scaleFactor K a b (i.val + 1)) (L i))

/-- `t_{0,x}` on vertices of `D(k, q)`. -/
def shift0Vert {F : Type} (K : OddFieldGe5 F) {k : Nat} (x : F) : DkqVert F k → DkqVert F k
  | Sum.inl P => Sum.inl (shift0Point K x P)
  | Sum.inr L => Sum.inr (shift0Line K x L)

/-- `t_{1,y}` on vertices of `D(k, q)`. -/
def shift1Vert {F : Type} (K : OddFieldGe5 F) {k : Nat} (y : F) : DkqVert F k → DkqVert F k
  | Sum.inl P => Sum.inl (shift1Point K y P)
  | Sum.inr L => Sum.inr (shift1Line K y L)

/-- `f` is one of the generators of `K`: a shift `t_{0,x}` or `t_{1,y}`, a scaling `m_{a,b}`
    with `a, b ≠ 0`, or a field automorphism applied to every coordinate. -/
def IsKGenerator {F : Type} (K : OddFieldGe5 F) {k : Nat} (f : DkqVert F k → DkqVert F k) : Prop :=
  (∃ x : F, f = shift0Vert K x) ∨ (∃ y : F, f = shift1Vert K y) ∨
  (∃ a b : F, a ≠ K.zero ∧ b ≠ K.zero ∧ f = scaleVert K a b) ∨
  (∃ σ : F → F, IsFieldAut K σ ∧ f = mapVert σ)

/-- Composition `f_1 ∘ ... ∘ f_r` of a list of maps (the identity for the empty list). -/
def composeAll {α : Type} (fs : List (α → α)) : α → α :=
  fs.foldr (fun f acc => f ∘ acc) id

/-- Theorem 1(1), the generators act: each generator of `K` is a bijection of the vertices of
    `D(k, q)` that maps points to points and lines to lines, preserves adjacency, and maps
    `CD(k, q)` (the vertices reachable from `(0)`) into itself. NOT proved in Lean. -/
def KGeneratorsAct {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  ∀ f : DkqVert F k → DkqVert F k, IsKGenerator K.toOddFieldGe5 f →
    (∃ f' : DkqVert F k → DkqVert F k, (∀ v, f' (f v) = v) ∧ (∀ v, f (f' v) = v)) ∧
    (∀ v, isPointVert (f v) = isPointVert v) ∧
    (∀ u v, DkqEdge K.toOddFieldGe5 k (f u) (f v) ↔ DkqEdge K.toOddFieldGe5 k u v) ∧
    (∀ v, Reachable (DkqEdge K.toOddFieldGe5 k) (Sum.inl (zeroPoint K.toOddFieldGe5 k)) v →
      Reachable (DkqEdge K.toOddFieldGe5 k) (Sum.inl (zeroPoint K.toOddFieldGe5 k)) (f v))

/-- Theorem 1(1), generation: every automorphism of `CD(k, q)` preserving points and lines is,
    on every vertex of `CD(k, q)`, a composition of generators of `K` (shifts, scalings and field
    automorphisms). With `KGeneratorsAct` this is `Aut⁺(CD(k, q)) = K`. NOT proved in Lean. -/
def SidePreservingGeneration {F : Type} (K : OddFiniteFieldGe5 F) (k : Nat) (_hk : 3 ≤ k) : Prop :=
  ∀ g : CDAut K.toOddFieldGe5 k, IsSidePreserving g →
    ∃ fs : List (DkqVert F k → DkqVert F k),
      (∀ f ∈ fs, IsKGenerator K.toOddFieldGe5 f) ∧
      ∀ v : CDVert K.toOddFieldGe5 k, (g.toFun v).val = composeAll fs v.val

/-! ### 4. Machine-checked structural properties directly on `D(k, q)` and `CD(k, q)` -/

theorem zeroPoint_adj_zeroLine {F : Type} (K : OddFieldGe5 F) (k : Nat) :
    DkqAdj K k (zeroPoint K k) (zeroLine K k) := by
  intro i hi
  unfold dkqRhs zeroPoint zeroLine
  rw [K.zero_add]
  split
  · exact (K.zero_mul K.zero).symm
  · split
    · exact (K.zero_mul K.zero).symm
    · split
      · exact (K.zero_mul K.zero).symm
      · split
        · exact (K.zero_mul K.zero).symm
        · exact (K.zero_mul K.zero).symm

/-- In `D(k, q)`, a point `P` and first coordinate `l_1` uniquely determine an adjacent line `L`. -/
theorem dkq_unique_line {F : Type} (K : OddFieldGe5 F) (k : Nat)
    {P : Point F k} {L1 L2 : Line F k}
    (h1 : DkqAdj K k P L1) (h2 : DkqAdj K k P L2)
    (h0 : ∀ h0k : 0 < k, L1 ⟨0, h0k⟩ = L2 ⟨0, h0k⟩) :
    L1 = L2 := by
  funext i
  rcases i with ⟨idx, hidx⟩
  exact Nat.strongRecOn (motive := fun n => ∀ (hn : n < k), L1 ⟨n, hn⟩ = L2 ⟨n, hn⟩) idx
    (fun n ih hn => by
      cases n with
      | zero => exact h0 hn
      | succ n' =>
        have hge : 1 ≤ n' + 1 := Nat.succ_le_succ (Nat.zero_le n')
        have e1 := h1 ⟨n' + 1, hn⟩ hge
        have e2 := h2 ⟨n' + 1, hn⟩ hge
        have hrhs : dkqRhs K k P L1 ⟨n' + 1, hn⟩ hge = dkqRhs K k P L2 ⟨n' + 1, hn⟩ hge := by
          unfold dkqRhs
          by_cases h1eq : (n' + 1) = 1
          · simp [h1eq]; rw [h0 (by omega)]
          · by_cases h2eq : (n' + 1) = 2
            · simp [h2eq]; rw [ih 1 (by omega) (by omega)]
            · by_cases h3eq : (n' + 1) = 3
              · simp [h3eq]; rw [h0 (by omega)]
              · simp only [h1eq, h2eq, h3eq, ↓reduceDIte]
                by_cases hmod : (n' + 1 + 1) % 4 = 2 ∨ (n' + 1 + 1) % 4 = 3
                · simp only [hmod, ↓reduceIte]; rw [ih (n' + 1 - 2) (by omega) (by omega)]
                · simp only [hmod, ↓reduceIte]; rw [h0 (by omega)]
        rw [hrhs, ← e2] at e1
        exact K.add_left_cancel (by rw [K.add_comm (P ⟨n' + 1, hn⟩), K.add_comm (P ⟨n' + 1, hn⟩)]; exact e1))
    hidx

/-- In `D(k, q)`, a line `L` and first coordinate `p_1` uniquely determine an adjacent point `P`. -/
theorem dkq_unique_point {F : Type} (K : OddFieldGe5 F) (k : Nat)
    {L : Line F k} {P1 P2 : Point F k}
    (h1 : DkqAdj K k P1 L) (h2 : DkqAdj K k P2 L)
    (h0 : ∀ h0k : 0 < k, P1 ⟨0, h0k⟩ = P2 ⟨0, h0k⟩) :
    P1 = P2 := by
  funext i
  rcases i with ⟨idx, hidx⟩
  exact Nat.strongRecOn (motive := fun n => ∀ (hn : n < k), P1 ⟨n, hn⟩ = P2 ⟨n, hn⟩) idx
    (fun n ih hn => by
      cases n with
      | zero => exact h0 hn
      | succ n' =>
        have hge : 1 ≤ n' + 1 := Nat.succ_le_succ (Nat.zero_le n')
        have e1 := h1 ⟨n' + 1, hn⟩ hge
        have e2 := h2 ⟨n' + 1, hn⟩ hge
        have hrhs : dkqRhs K k P1 L ⟨n' + 1, hn⟩ hge = dkqRhs K k P2 L ⟨n' + 1, hn⟩ hge := by
          unfold dkqRhs
          by_cases h1eq : (n' + 1) = 1
          · simp [h1eq]; rw [h0 (by omega)]
          · by_cases h2eq : (n' + 1) = 2
            · simp [h2eq]; rw [h0 (by omega)]
            · by_cases h3eq : (n' + 1) = 3
              · simp [h3eq]; rw [ih 1 (by omega) (by omega)]
              · simp only [h1eq, h2eq, h3eq, ↓reduceDIte]
                by_cases hmod : (n' + 1 + 1) % 4 = 2 ∨ (n' + 1 + 1) % 4 = 3
                · simp only [hmod, ↓reduceIte]; rw [h0 (by omega)]
                · simp only [hmod, ↓reduceIte]; rw [ih (n' + 1 - 2) (by omega) (by omega)]
        rw [hrhs, ← e2] at e1
        exact K.add_left_cancel e1)
    hidx

/-- Helper: in any field, `x * y = 0 → x = 0 ∨ y = 0`. -/
theorem mul_eq_zero_of_field {F : Type} (K : OddFieldGe5 F) {x y : F}
    (h : K.mul x y = K.zero) : x = K.zero ∨ y = K.zero := by
  by_cases hx : x = K.zero
  · exact Or.inl hx
  · right
    have h1 := congrArg (K.mul (K.inv x)) h
    rw [← K.mul_assoc, K.inv_mul x hx, K.one_mul, K.mul_zero] at h1
    exact h1

/-- Helper: `sub x y = 0 → x = y`. -/
theorem eq_of_sub_eq_zero {F : Type} (K : OddFieldGe5 F) {x y : F}
    (h : K.sub x y = K.zero) : x = y := by
  have h1 := K.sub_add_cancel x y
  rw [h, K.zero_add] at h1
  exact h1.symm

/-- Helper: `a + c = b + c → a = b`. -/
theorem add_right_cancel {F : Type} (K : OddFieldGe5 F) {a b c : F}
    (h : K.add a c = K.add b c) : a = b := by
  apply K.add_left_cancel (x := c)
  rw [K.add_comm c a, K.add_comm c b]
  exact h

/--
  Direct machine-checked graph theorem: for every `k ≥ 2`, `D(k, q)` is `C_4`-free
  (any two distinct points `P1 ≠ P2` share at most one common adjacent line).
-/
theorem dkq_c4_free {F : Type} (K : OddFieldGe5 F) {k : Nat} (hk : 2 ≤ k)
    {P1 P2 : Point F k} {L1 L2 : Line F k}
    (h11 : DkqAdj K k P1 L1) (h21 : DkqAdj K k P2 L1)
    (h12 : DkqAdj K k P1 L2) (h22 : DkqAdj K k P2 L2)
    (hP : P1 ≠ P2) : L1 = L2 := by
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have hp0 : P1 ⟨0, h0k⟩ ≠ P2 ⟨0, h0k⟩ := by
    intro heq
    apply hP
    exact dkq_unique_point K k h11 h21 (fun _ => heq)
  by_cases hl0 : L1 ⟨0, h0k⟩ = L2 ⟨0, h0k⟩
  · exact dkq_unique_line K k h11 h12 (fun _ => hl0)
  · exfalso
    -- Extract the four j = 2 (index 1) incidence equations:
    have e11 : K.add (L1 ⟨1, h1k⟩) (P1 ⟨1, h1k⟩) = K.mul (P1 ⟨0, h0k⟩) (L1 ⟨0, h0k⟩) := by
      simpa [dkqRhs] using h11 ⟨1, h1k⟩ (Nat.le_refl 1)
    have e21 : K.add (L1 ⟨1, h1k⟩) (P2 ⟨1, h1k⟩) = K.mul (P2 ⟨0, h0k⟩) (L1 ⟨0, h0k⟩) := by
      simpa [dkqRhs] using h21 ⟨1, h1k⟩ (Nat.le_refl 1)
    have e12 : K.add (L2 ⟨1, h1k⟩) (P1 ⟨1, h1k⟩) = K.mul (P1 ⟨0, h0k⟩) (L2 ⟨0, h0k⟩) := by
      simpa [dkqRhs] using h12 ⟨1, h1k⟩ (Nat.le_refl 1)
    have e22 : K.add (L2 ⟨1, h1k⟩) (P2 ⟨1, h1k⟩) = K.mul (P2 ⟨0, h0k⟩) (L2 ⟨0, h0k⟩) := by
      simpa [dkqRhs] using h22 ⟨1, h1k⟩ (Nat.le_refl 1)
    -- Show (P1 0 * L1 0 + P2 0 * L2 0) = (P2 0 * L1 0 + P1 0 * L2 0):
    have hdiag :
        K.add (K.mul (P1 ⟨0, h0k⟩) (L1 ⟨0, h0k⟩)) (K.mul (P2 ⟨0, h0k⟩) (L2 ⟨0, h0k⟩))
        = K.add (K.mul (P2 ⟨0, h0k⟩) (L1 ⟨0, h0k⟩)) (K.mul (P1 ⟨0, h0k⟩) (L2 ⟨0, h0k⟩)) := by
      rw [← e11, ← e22, ← e21, ← e12]
      -- Both sides equal L1 1 + P1 1 + L2 1 + P2 1
      rw [K.add_assoc (L1 ⟨1, h1k⟩), K.add_assoc (L1 ⟨1, h1k⟩)]
      congr 1
      rw [← K.add_assoc (P1 ⟨1, h1k⟩), K.add_comm (P1 ⟨1, h1k⟩) (L2 ⟨1, h1k⟩),
          K.add_assoc (L2 ⟨1, h1k⟩), K.add_comm (P1 ⟨1, h1k⟩) (P2 ⟨1, h1k⟩),
          ← K.add_assoc (L2 ⟨1, h1k⟩), K.add_comm (L2 ⟨1, h1k⟩) (P2 ⟨1, h1k⟩),
          K.add_assoc (P2 ⟨1, h1k⟩)]
    -- Deduce (P1 0 - P2 0) * (L1 0 - L2 0) = 0:
    let a := P1 ⟨0, h0k⟩
    let b := P2 ⟨0, h0k⟩
    let c := L1 ⟨0, h0k⟩
    let d := L2 ⟨0, h0k⟩
    have hprod : K.mul (K.sub a b) (K.sub c d) = K.zero := by
      unfold OddFieldGe5.sub
      rw [K.right_distrib, K.left_distrib, K.left_distrib]
      rw [K.mul_neg a d, K.neg_mul b c, K.neg_mul b (K.neg d), K.mul_neg b d]
      -- Need: neg (neg x) = x
      have neg_neg : ∀ x : F, K.neg (K.neg x) = x := by
        intro x
        have h1 : K.add (K.neg x) (K.neg (K.neg x)) = K.zero := K.add_neg (K.neg x)
        have h2 : K.add (K.neg x) x = K.zero := by rw [K.add_comm]; exact K.add_neg x
        exact K.add_left_cancel (h1.trans h2.symm)
      rw [neg_neg (K.mul b d)]
      -- Rearrange (a*c + -(a*d)) + (-(b*c) + b*d) = (a*c + b*d) + -(b*c + a*d) = 0
      have hneg_add : ∀ x y : F, K.add (K.neg x) (K.neg y) = K.neg (K.add x y) := by
        intro x y
        apply K.add_left_cancel (x := K.add x y)
        rw [K.add_neg]
        rw [K.add_assoc x y, ← K.add_assoc y (K.neg x), K.add_comm y (K.neg x),
            K.add_assoc (K.neg x) y, K.add_neg, K.add_zero, K.add_neg]
      have hrearr :
          K.add (K.add (K.mul a c) (K.neg (K.mul a d))) (K.add (K.neg (K.mul b c)) (K.mul b d))
          = K.add (K.add (K.mul a c) (K.mul b d)) (K.add (K.neg (K.mul b c)) (K.neg (K.mul a d))) := by
        rw [K.add_assoc (K.mul a c), ← K.add_assoc (K.neg (K.mul a d)),
            K.add_comm (K.neg (K.mul a d)) (K.neg (K.mul b c)),
            K.add_assoc (K.neg (K.mul b c)), K.add_comm (K.neg (K.mul a d)) (K.mul b d),
            ← K.add_assoc (K.neg (K.mul b c)), K.add_comm (K.neg (K.mul b c)) (K.mul b d),
            ← K.add_assoc (K.mul a c), K.add_assoc (K.mul a c) (K.mul b d),
            ← K.add_assoc (K.mul a c) (K.mul b d),
            K.add_assoc (K.add (K.mul a c) (K.mul b d))]
        exact K.add_assoc _ _ _
      rw [hrearr, hneg_add, hdiag, K.add_neg]
    rcases mul_eq_zero_of_field K hprod with h1 | h2
    · exact hp0 (eq_of_sub_eq_zero K h1)
    · exact hl0 (eq_of_sub_eq_zero K h2)

/-- Corollary: `CD(k, q)` itself is `C_4`-free for all `k ≥ 2`. -/
theorem cd_c4_free {F : Type} (K : OddFieldGe5 F) {k : Nat} (hk : 2 ≤ k)
    {p1 p2 l1 l2 : CDVert K k}
    {P1 P2 : Point F k} {L1 L2 : Line F k}
    (hp1 : p1.val = Sum.inl P1) (hp2 : p2.val = Sum.inl P2)
    (hl1 : l1.val = Sum.inr L1) (hl2 : l2.val = Sum.inr L2)
    (h11 : CDEdge K k p1 l1) (h21 : CDEdge K k p2 l1)
    (h12 : CDEdge K k p1 l2) (h22 : CDEdge K k p2 l2)
    (hne : p1 ≠ p2) : l1 = l2 := by
  have hPne : P1 ≠ P2 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [hp1, hp2, h]
  unfold CDEdge DkqEdge at h11 h21 h12 h22
  rw [hp1, hl1] at h11
  rw [hp2, hl1] at h21
  rw [hp1, hl2] at h12
  rw [hp2, hl2] at h22
  have hLeq : L1 = L2 := dkq_c4_free K hk h11 h21 h12 h22 hPne
  apply Subtype.ext
  rw [hl1, hl2, hLeq]

end ErskineGraph
