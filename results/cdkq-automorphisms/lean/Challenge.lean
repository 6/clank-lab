/-
  Challenge.lean — Concise statement file for comparison with the paper.

  This file states the three parts of Theorem 1 of the paper on the
  Lazebnik–Ustimenko component `CD(k, q)` defined in `GraphDef.lean`
  (`SidePreservingOrder`, `BasePathRigidity`, `KGeneratorsAct` and
  `SidePreservingGeneration` for part (1), the last two naming the shifts,
  scalings and field automorphisms that generate `K`,
  `SideSwapCriterion` for part (2), `ErskineConjecture` for part (3)), together
  with the proved graph-level and arithmetic/combinatorial side lemmas.

  Scope: Lean checks ONLY the graph definition, neighbor uniqueness,
  `C_4`-freeness (`dkq_c4_free`, `cd_c4_free`), and the arithmetic, divisibility,
  binomial-mod-p, LTE, Burnside, Hamming-dimension, base-p digit-sum, monomial
  collision, and W_2(q) distance-6 side lemmas in `ErskineCore.lean`.
  The six statements of Theorem 1 are `Prop`s; none is proved in Lean.
-/

import ErskineCore
import GraphDef

namespace Challenge

/-- Theorem 1(3): the faithful graph-level order statement for all `k ≥ 3` and odd
    finite fields `F` of size `q = p^e > 3` (NOT proved in Lean). -/
abbrev ErskineConjectureStatement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.ErskineConjecture K k hk

/-- Theorem 1(1), order of the side-preserving subgroup (NOT proved in Lean). -/
abbrev Theorem1Part1OrderStatement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.SidePreservingOrder K k hk

/-- Theorem 1(1), structure: a side-preserving automorphism fixing the base path
    `[1,0,...,0] ~ (0) ~ [0] ~ (1,0,...,0)` is a coordinatewise field automorphism
    (NOT proved in Lean). -/
abbrev Theorem1Part1RigidityStatement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.BasePathRigidity K k hk

/-- Theorem 1(1), the generators of `K` (shifts `t_{0,x}`, `t_{1,y}`, scalings `m_{a,b}`,
    field automorphisms) are automorphisms of `D(k, q)` preserving points, lines and
    `CD(k, q)` (NOT proved in Lean). -/
abbrev Theorem1Part1GeneratorsStatement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.KGeneratorsAct K k hk

/-- Theorem 1(1), generation: every side-preserving automorphism of `CD(k, q)` is a
    composition of those generators, so `Aut⁺(CD(k, q)) = K` (NOT proved in Lean). -/
abbrev Theorem1Part1GenerationStatement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.SidePreservingGeneration K k hk

/-- Theorem 1(2): a point-line exchanging automorphism exists iff `k mod 4 ≠ 3`, and then
    one is an involution (NOT proved in Lean). -/
abbrev Theorem1Part2Statement : Prop :=
  ∀ {F : Type} (K : ErskineGraph.OddFiniteFieldGe5 F) (k : Nat) (hk : 3 ≤ k),
    ErskineGraph.SideSwapCriterion K k hk

/-- Proved graph lemma: `CD(k, q)` is `C_4`-free for all `k ≥ 2` and odd `q ≥ 5`. -/
theorem cd_is_c4_free {F : Type} (K : ErskineCore.OddFieldGe5 F) {k : Nat} (hk : 2 ≤ k)
    {p1 p2 l1 l2 : ErskineGraph.CDVert K k}
    {P1 P2 : ErskineGraph.Point F k} {L1 L2 : ErskineGraph.Line F k}
    (hp1 : p1.val = Sum.inl P1) (hp2 : p2.val = Sum.inl P2)
    (hl1 : l1.val = Sum.inr L1) (hl2 : l2.val = Sum.inr L2)
    (h11 : ErskineGraph.CDEdge K k p1 l1) (h21 : ErskineGraph.CDEdge K k p2 l1)
    (h12 : ErskineGraph.CDEdge K k p1 l2) (h22 : ErskineGraph.CDEdge K k p2 l2)
    (hne : p1 ≠ p2) : l1 = l2 :=
  ErskineGraph.cd_c4_free K hk hp1 hp2 hl1 hl2 h11 h21 h12 h22 hne

/-- Proved side lemma: Burnside fixed-point divisibility for Lemma 5. -/
theorem burnside_side_lemma {q f : Nat} (hq : 2 ≤ q) (hf : f ≤ q - 1)
    (hdiv : q ∣ (q - 1) * (f + 1)) : f = q - 1 :=
  ErskineCore.burnside_fixed_point_divisibility hq hf hdiv

/-- Proved side lemma: Hamming dimension bound `q^3 < q^q` for `q > 3`. -/
theorem hamming_side_lemma {q : Nat} (hq : 3 < q) : q ^ 3 < q ^ q :=
  ErskineCore.hamming_dimension_contradiction hq

/-- Proved side lemma: No polarity congruence `(q - 1) ∣ (p^d + 1)` for odd `q > 3`. -/
theorem no_polarity_side_lemma {p e d : Nat} (hp : 3 ≤ p) (hq : 3 < p ^ e) (hd : d < e) :
    ¬ ((p ^ e - 1) ∣ (p ^ d + 1)) :=
  ErskineCore.no_polarity_congruence hp hq hd

-- Small unit tests verified at build time.
example : 4 ^ 3 < 4 ^ 4 := hamming_side_lemma (by decide)
example : 5 ^ 3 < 5 ^ 5 := hamming_side_lemma (by decide)
example : ¬ ((5 ^ 2 - 1) ∣ (5 ^ 1 + 1)) := no_polarity_side_lemma (by decide) (by decide) (by decide)

-- Unit tests of the generator formulas over `F_7`, decided at build time: the shifts map
-- an edge of `D(13, 7)` to an edge, as does the scaling `m_{2,5}`, and a mismatched pair of
-- shifts does not.
def F7 : ErskineCore.OddFieldGe5 (Fin 7) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun x => -x
  mul := (· * ·)
  inv := fun x => x ^ 5
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide
  two_ne_zero := by decide
  exists_ne_sqrt := by decide
  exists_ne := by decide

def vec13 (l : List Nat) : Fin 13 → Fin 7 := fun i => ⟨(l.getD i.val 0) % 7, Nat.mod_lt _ (by decide)⟩
def P13 : ErskineGraph.Point (Fin 7) 13 := vec13 [3,1,4,1,5,2,6,5,3,5,0,2,6]
def L13 : ErskineGraph.Line (Fin 7) 13 := vec13 [2,5,4,1,3,1,3,6,2,6,6,1,1]

example : ErskineGraph.DkqAdj F7 13 P13 L13 := by unfold ErskineGraph.DkqAdj; decide
example : ErskineGraph.DkqAdj F7 13 (ErskineGraph.shift0Point F7 3 P13)
    (ErskineGraph.shift0Line F7 3 L13) := by unfold ErskineGraph.DkqAdj; decide
example : ErskineGraph.DkqAdj F7 13 (ErskineGraph.shift1Point F7 3 P13)
    (ErskineGraph.shift1Line F7 3 L13) := by unfold ErskineGraph.DkqAdj; decide
example : ErskineGraph.DkqEdge F7 13 (ErskineGraph.scaleVert F7 2 5 (Sum.inl P13))
    (ErskineGraph.scaleVert F7 2 5 (Sum.inr L13)) := by
  unfold ErskineGraph.scaleVert ErskineGraph.DkqEdge ErskineGraph.DkqAdj; decide
example : ¬ ErskineGraph.DkqAdj F7 13 (ErskineGraph.shift0Point F7 3 P13)
    (ErskineGraph.shift1Line F7 3 L13) := by unfold ErskineGraph.DkqAdj; decide

end Challenge
