import Griggs.FiniteUtil

/-!
# Core Definitions for Griggs's Nesting Conjecture

Defines finite graded posets of arbitrary rank `h`, the normalized matching property
(NMP), rank-unimodality, nested chain decompositions (nestings), poset duality,
bipartite layers, finite matroids, and explicit named hypotheses for cited prior
theorems (zero custom axioms).
-/

namespace Griggs

open Classical

/-- Elements of a graded poset of rank `h` with level sizes `r : Fin (h + 1) → Nat`. -/
abbrev Elem {h : Nat} (r : Fin (h + 1) → Nat) := (i : Fin (h + 1)) × Fin (r i)

/-- A finite graded poset of rank `h` with levels `L_0, ..., L_h` of positive sizes `r i`. -/
structure GradedPoset (h : Nat) (r : Fin (h + 1) → Nat) where
  pos : ∀ i : Fin (h + 1), 0 < r i
  le : Elem r → Elem r → Prop
  le_refl : ∀ a, le a a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_rank : ∀ a b, le a b → a.1.val ≤ b.1.val
  le_same_rank : ∀ a b, le a b → a.1 = b.1 → a = b

/-- Comparability in a graded poset. -/
def GradedPoset.comparable {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (a b : Elem r) : Prop :=
  P.le a b ∨ P.le b a

/-- Neighborhood `Γ_j(S) ⊆ L_j` of a subset `S ⊆ L_i`. -/
def GradedPoset.nbhd {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (i j : Fin (h + 1)) (S : Fin (r i) → Prop) : Fin (r j) → Prop :=
  fun y => ∃ x : Fin (r i), S x ∧ P.comparable ⟨i, x⟩ ⟨j, y⟩

/-- The normalized matching property (NMP):
    `|S| / r_i ≤ |Γ_j(S)| / r_j`, written equivalently as `r_j * |S| ≤ r_i * |Γ_j(S)|`. -/
def HasNMP {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) : Prop :=
  ∀ (i j : Fin (h + 1)) (S : Fin (r i) → Prop),
    r j * cardPred (r i) S ≤ r i * cardPred (r j) (P.nbhd i j S)

/-- Rank-unimodality: `r_0 ≤ ... ≤ r_m ≥ ... ≥ r_h` for some peak `m`. -/
def IsRankUnimodal {h : Nat} (r : Fin (h + 1) → Nat) : Prop :=
  ∃ m : Fin (h + 1),
    (∀ i j : Fin (h + 1), i.val ≤ j.val → j.val ≤ m.val → r i ≤ r j) ∧
    (∀ i j : Fin (h + 1), m.val ≤ i.val → i.val ≤ j.val → r j ≤ r i)

/-- Rank-symmetry: `r_i = r_{h - i}` for all `0 ≤ i ≤ h`. -/
def IsRankSymmetric {h : Nat} (r : Fin (h + 1) → Nat) : Prop :=
  ∀ i : Fin (h + 1), r i = r ⟨h - i.val, by omega⟩

/-- The set of ranks spanned by chain `c` under a chain assignment `cid : Elem r → Fin K`. -/
def chainRanks {h : Nat} {r : Fin (h + 1) → Nat} {K : Nat}
    (cid : Elem r → Fin K) (c : Fin K) : Fin (h + 1) → Prop :=
  fun i => ∃ x : Fin (r i), cid ⟨i, x⟩ = c

/-- A nested chain decomposition (nesting) of `P`: a partition of `P` into `K`
    nonempty chains such that `|C_1| ≤ |C_2| → ranks(C_1) ⊆ ranks(C_2)`.
    Because same-rank elements are incomparable unless equal, each chain has at most one
    element per rank, so `|C| = |ranks(C)|`. -/
structure IsNesting {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (K : Nat) (cid : Elem r → Fin K) : Prop where
  nonempty : ∀ c : Fin K, ∃ a : Elem r, cid a = c
  is_chain : ∀ a b : Elem r, cid a = cid b → P.comparable a b
  nested : ∀ c₁ c₂ : Fin K,
    cardPred (h + 1) (chainRanks cid c₁) ≤ cardPred (h + 1) (chainRanks cid c₂) →
    ∀ i : Fin (h + 1), chainRanks cid c₁ i → chainRanks cid c₂ i

/-- `P` admits a nested chain decomposition. -/
def HasNesting {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) : Prop :=
  ∃ (K : Nat) (cid : Elem r → Fin K), IsNesting P K cid

/-! ## Bipartite graphs and layers -/

/-- A finite bipartite graph with left side `Fin a` and right side `Fin b`. -/
abbrev BipGraph (a b : Nat) := Fin a → Fin b → Prop

/-- Left-to-right neighborhood in a bipartite graph. -/
def bipNbhd {a b : Nat} (E : BipGraph a b) (S : Fin a → Prop) : Fin b → Prop :=
  fun v => ∃ u : Fin a, S u ∧ E u v

/-- Normalized matching property for a bipartite graph: `b * |S| ≤ a * |Γ(S)|`. -/
def BipHasNMP {a b : Nat} (E : BipGraph a b) : Prop :=
  ∀ S : Fin a → Prop, b * cardPred a S ≤ a * cardPred b (bipNbhd E S)

/-- Basic poset comparability lemma between distinct ranks `i < j`. -/
theorem GradedPoset.comparable_lt_iff {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    {i j : Fin (h + 1)} (hij : i.val < j.val) (x : Fin (r i)) (y : Fin (r j)) :
    P.comparable ⟨i, x⟩ ⟨j, y⟩ ↔ P.le ⟨i, x⟩ ⟨j, y⟩ := by
  constructor
  · rintro (hle | hge)
    · exact hle
    · have hlr := P.le_rank ⟨j, y⟩ ⟨i, x⟩ hge
      dsimp only at hlr; omega
  · exact Or.inl

/-- Basic poset comparability lemma between distinct ranks `j < i`. -/
theorem GradedPoset.comparable_gt_iff {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    {i j : Fin (h + 1)} (hij : j.val < i.val) (x : Fin (r i)) (y : Fin (r j)) :
    P.comparable ⟨i, x⟩ ⟨j, y⟩ ↔ P.le ⟨j, y⟩ ⟨i, x⟩ := by
  constructor
  · rintro (hle | hge)
    · have hlr := P.le_rank ⟨i, x⟩ ⟨j, y⟩ hle
      dsimp only at hlr; omega
    · exact hge
  · exact Or.inr

/-- Two comparable elements in the same level must be equal. -/
theorem GradedPoset.eq_of_same_rank_comparable {h : Nat} {r : Fin (h + 1) → Nat}
    (P : GradedPoset h r) {i : Fin (h + 1)} {x y : Fin (r i)}
    (hcmp : P.comparable ⟨i, x⟩ ⟨i, y⟩) : x = y := by
  rcases hcmp with hle | hge
  · have := P.le_same_rank ⟨i, x⟩ ⟨i, y⟩ hle rfl
    cases this; rfl
  · have := P.le_same_rank ⟨i, y⟩ ⟨i, x⟩ hge rfl
    cases this; rfl

/-- The bipartite layer `G_{i,j}` for `i < j`. -/
def GradedPoset.layer {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (i j : Fin (h + 1)) : BipGraph (r i) (r j) :=
  fun x y => P.le ⟨i, x⟩ ⟨j, y⟩

/-- Every upward layer `G_{i,j}` (`i < j`) of an NMP poset has `BipHasNMP`. -/
theorem HasNMP.layer_nmp {h : Nat} {r : Fin (h + 1) → Nat} {P : GradedPoset h r}
    (hNMP : HasNMP P) {i j : Fin (h + 1)} (hij : i.val < j.val) :
    BipHasNMP (P.layer i j) := by
  intro S
  have h := hNMP i j S
  have hcongr : cardPred (r j) (P.nbhd i j S) = cardPred (r j) (bipNbhd (P.layer i j) S) := by
    apply cardPred_congr; intro y
    unfold GradedPoset.nbhd bipNbhd GradedPoset.layer
    constructor
    · rintro ⟨x, hx, hcmp⟩
      exact ⟨x, hx, (P.comparable_lt_iff hij x y).mp hcmp⟩
    · rintro ⟨x, hx, hle⟩
      exact ⟨x, hx, Or.inl hle⟩
  rw [← hcongr]
  exact h

/-- Downward NMP on `G_{i,j}` (`i < j`): for `T ⊆ L_j`, `r_i * |T| ≤ r_j * |Γ_i(T)|`. -/
theorem HasNMP.layer_nmp_down {h : Nat} {r : Fin (h + 1) → Nat} {P : GradedPoset h r}
    (hNMP : HasNMP P) {i j : Fin (h + 1)} (hij : i.val < j.val) :
    BipHasNMP (fun y x => P.layer i j x y) := by
  intro T
  have h := hNMP j i T
  have hcongr : cardPred (r i) (P.nbhd j i T) = cardPred (r i) (bipNbhd (fun y x => P.layer i j x y) T) := by
    apply cardPred_congr; intro x
    unfold GradedPoset.nbhd bipNbhd GradedPoset.layer
    constructor
    · rintro ⟨y, hy, hcmp⟩
      exact ⟨y, hy, (P.comparable_gt_iff hij y x).mp hcmp⟩
    · rintro ⟨y, hy, hle⟩
      exact ⟨y, hy, Or.inr hle⟩
  rw [← hcongr]
  exact h

/-! ## Poset duality -/

/-- Reversing rank index `i ↦ h - i`. -/
def revFin {h : Nat} (i : Fin (h + 1)) : Fin (h + 1) :=
  ⟨h - i.val, by omega⟩

theorem revFin_invol {h : Nat} (i : Fin (h + 1)) : revFin (revFin i) = i := by
  apply Fin.ext; dsimp [revFin]; omega

/-- Reversed rank vector `r^*(i) = r(h - i)`. -/
def revRanks {h : Nat} (r : Fin (h + 1) → Nat) : Fin (h + 1) → Nat :=
  fun i => r (revFin i)

/-- Dual of a graded poset `P` (reversing both ranks and order). -/
def GradedPoset.dual {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) :
    GradedPoset h (revRanks r) where
  pos := fun i => P.pos (revFin i)
  le := fun a b => P.le ⟨revFin b.1, b.2⟩ ⟨revFin a.1, a.2⟩
  le_refl := fun a => P.le_refl _
  le_antisymm := fun a b hab hba => by
    have heq := P.le_antisymm _ _ hba hab
    cases a with | mk i x =>
    cases b with | mk j y =>
    have h1 : revFin i = revFin j := congrArg Sigma.fst heq
    have hij : i = j := by rw [← revFin_invol i, h1, revFin_invol j]
    subst hij
    cases heq; rfl
  le_trans := fun a b c hab hbc => P.le_trans _ _ _ hbc hab
  le_rank := fun a b hab => by
    have hlr := P.le_rank _ _ hab
    dsimp [revFin] at hlr; omega
  le_same_rank := fun a b hab hsr => by
    cases a with | mk i x =>
    cases b with | mk j y =>
    dsimp at hsr; subst hsr
    have := P.le_same_rank _ _ hab rfl
    cases this; rfl

theorem HasNMP.dual {h : Nat} {r : Fin (h + 1) → Nat} {P : GradedPoset h r}
    (hNMP : HasNMP P) : HasNMP P.dual := by
  intro i j S
  have h1 := hNMP (revFin i) (revFin j) S
  have hcongr : cardPred (revRanks r j) (P.dual.nbhd i j S) =
                cardPred (r (revFin j)) (P.nbhd (revFin i) (revFin j) S) := by
    apply cardPred_congr; intro y
    unfold GradedPoset.nbhd GradedPoset.comparable GradedPoset.dual
    simp only
    constructor
    · rintro ⟨x, hx, hle | hge⟩
      · exact ⟨x, hx, Or.inr hle⟩
      · exact ⟨x, hx, Or.inl hge⟩
    · rintro ⟨x, hx, hle | hge⟩
      · exact ⟨x, hx, Or.inr hle⟩
      · exact ⟨x, hx, Or.inl hge⟩
  rw [hcongr]
  exact h1

theorem IsRankUnimodal.dual {h : Nat} {r : Fin (h + 1) → Nat}
    (hU : IsRankUnimodal r) : IsRankUnimodal (revRanks r) := by
  rcases hU with ⟨m, hinc, hdec⟩
  refine ⟨revFin m, ?_, ?_⟩
  · intro i j hij hjm
    exact hdec (revFin j) (revFin i) (by dsimp [revFin] at *; omega) (by dsimp [revFin] at *; omega)
  · intro i j hmi hij
    exact hinc (revFin j) (revFin i) (by dsimp [revFin] at *; omega) (by dsimp [revFin] at *; omega)

private theorem elem_ext {h : Nat} {r : Fin (h + 1) → Nat}
    {i j : Fin (h + 1)} {x : Fin (r i)} {y : Fin (r j)}
    (hij : i = j) (hxy : x.val = y.val) :
    (⟨i, x⟩ : Elem r) = ⟨j, y⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Fin.ext hxy)

private def dualMap {h : Nat} {r : Fin (h + 1) → Nat} : Elem r → Elem (revRanks r)
  | ⟨i, x⟩ => ⟨revFin i, x.cast (by dsimp [revRanks]; rw [revFin_invol])⟩

private def dualMapInv {h : Nat} {r : Fin (h + 1) → Nat} : Elem (revRanks r) → Elem r
  | ⟨i, x⟩ => ⟨revFin i, x⟩

private theorem dualMap_inv {h : Nat} {r : Fin (h + 1) → Nat} (a : Elem (revRanks r)) :
    dualMap (dualMapInv a) = a := by
  rcases a with ⟨i, x⟩
  exact elem_ext (revFin_invol i) rfl

private theorem dualMapInv_dualMap {h : Nat} {r : Fin (h + 1) → Nat} (a : Elem r) :
    dualMapInv (dualMap a) = a := by
  rcases a with ⟨i, x⟩
  exact elem_ext (revFin_invol i) rfl

theorem HasNesting.of_dual {h : Nat} {r : Fin (h + 1) → Nat} {P : GradedPoset h r}
    (hN : HasNesting P.dual) : HasNesting P := by
  rcases hN with ⟨K, cid, hnon, hch, hnest⟩
  let cid' : Elem r → Fin K := fun a => cid (dualMap a)
  refine ⟨K, cid', ?_, ?_, ?_⟩
  · intro c
    rcases hnon c with ⟨a, hac⟩
    exact ⟨dualMapInv a, by dsimp [cid']; rw [dualMap_inv]; exact hac⟩
  · intro a b hab
    have hcmp := hch (dualMap a) (dualMap b) hab
    have hle_iff : ∀ u v : Elem r, P.dual.le (dualMap u) (dualMap v) ↔ P.le v u := by
      intro u v
      change P.le (dualMapInv (dualMap v)) (dualMapInv (dualMap u)) ↔ P.le v u
      rw [dualMapInv_dualMap, dualMapInv_dualMap]
    rcases hcmp with hle | hge
    · exact Or.inr ((hle_iff a b).mp hle)
    · exact Or.inl ((hle_iff b a).mp hge)
  · intro c₁ c₂ hle i hi
    have hiff : ∀ c k, chainRanks cid' c k ↔ chainRanks cid c (revFin k) := by
      intro c k
      unfold chainRanks
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.cast (by dsimp [revRanks]; rw [revFin_invol]), hx⟩
      · rintro ⟨x, hx⟩
        have hrr : revRanks r (revFin k) = r k := by
          dsimp [revRanks]; rw [revFin_invol]
        refine ⟨x.cast hrr, ?_⟩
        dsimp [cid', dualMap]
        have h1 : (⟨revFin k, (x.cast hrr).cast hrr.symm⟩ : Elem (revRanks r)) = ⟨revFin k, x⟩ :=
          elem_ext rfl rfl
        exact (congrArg cid h1).trans hx
    have hcard : ∀ c, cardPred (h + 1) (chainRanks cid' c) = cardPred (h + 1) (chainRanks cid c) := by
      intro c
      have h1 : cardPred (h + 1) (chainRanks cid' c) =
                cardPred (h + 1) (fun k => chainRanks cid c (revFin k)) :=
        cardPred_congr _ _ (hiff c)
      rw [h1]
      unfold cardPred
      exact sumFin_bijection revFin revFin revFin_invol revFin_invol
        (fun j => if chainRanks cid c j then 1 else 0)
    rw [hcard c₁, hcard c₂] at hle
    exact (hiff c₂ i).mpr (hnest c₁ c₂ hle (revFin i) ((hiff c₁ i).mp hi))

/-! ## Rank-3 helpers -/

/-- Convenience rank vector `[r0, r1, r2, r3]` for a rank-3 poset. -/
def rank3Vec (r0 r1 r2 r3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

/-- Convenience rank vector `[r0, r1, r2]` for a rank-2 poset. -/
def rank2Vec (r0 r1 r2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2

/-- Helper to build a rank-3 nesting from:
    - `r0` vertex-disjoint 4-chains `(x_i < u_i < v_i < y_i)` covering `L_0` and `L_3`
    - an `L_1`-saturating matching `M : L_1 ↪ L_2` extending the 4-chains on `{u_i}`.
    The resulting chains have rank sets `{0,1,2,3}` (size 4), `{1,2}` (size 2), and `{2}` (size 1),
    which are strictly nested: `{2} ⊂ {1,2} ⊂ {0,1,2,3}`. -/
theorem HasNesting.of_rank3_fourchains_and_matching
    {r0 r1 r2 : Nat} {P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)}
    (uOf : Fin r0 → Fin r1)
    (yOf : Fin r0 → Fin r0)
    (M : Fin r1 → Fin r2)
    (hu_inj : ∀ i j, uOf i = uOf j → i = j)
    (hy_inj : ∀ i j, yOf i = yOf j → i = j)
    (hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂)
    (h01 : ∀ x : Fin r0, P.le ⟨0, x⟩ ⟨1, uOf x⟩)
    (h12 : ∀ u : Fin r1, P.le ⟨1, u⟩ ⟨2, M u⟩)
    (h23 : ∀ x : Fin r0, P.le ⟨2, M (uOf x)⟩ ⟨3, yOf x⟩) :
    HasNesting P := by
  -- Every chain is uniquely identified by its element in L_2!
  -- Specifically, `K = r2`, and `cid` sends every element to its unique `L_2` partner:
  -- - `⟨2, v⟩ ↦ v`
  -- - `⟨1, u⟩ ↦ M u`
  -- - `⟨0, x⟩ ↦ M (uOf x)`
  -- - `⟨3, y⟩ ↦ M (uOf (yInv y))` where `yOf (yInv y) = y`.
  have hy_surj := inj_imp_surj_fin yOf hy_inj
  let yInv : Fin r0 → Fin r0 := fun y => Classical.choose (hy_surj y)
  have hyInv_spec : ∀ y, yOf (yInv y) = y := fun y => Classical.choose_spec (hy_surj y)
  have hyInv_left : ∀ x, yInv (yOf x) = x := fun x => hy_inj _ _ (hyInv_spec (yOf x))
  let cid : Elem (rank3Vec r0 r1 r2 r0) → Fin r2
    | ⟨⟨0, _⟩, x⟩ => M (uOf x)
    | ⟨⟨1, _⟩, u⟩ => M u
    | ⟨⟨2, _⟩, v⟩ => v
    | ⟨⟨3, _⟩, y⟩ => M (uOf (yInv y))
  refine ⟨r2, cid, ?_, ?_, ?_⟩
  · -- Nonempty: every `v : Fin r2` contains `⟨2, v⟩`.
    intro v
    exact ⟨⟨2, v⟩, rfl⟩
  · -- Every fiber `cid⁻¹(v)` is a chain!
    intro a b hab
    -- Helper: if `cid a = v`, then `a` is comparable to any other `b` with `cid b = v`.
    -- Actually prove directly by case split on ranks of `a` and `b`!
    rcases a with ⟨⟨ia, hia⟩, xa⟩
    rcases b with ⟨⟨ib, hib⟩, xb⟩
    have h02 : ∀ x, P.le ⟨0, x⟩ ⟨2, M (uOf x)⟩ := fun x => P.le_trans _ _ _ (h01 x) (h12 (uOf x))
    have h03 : ∀ x, P.le ⟨0, x⟩ ⟨3, yOf x⟩ := fun x => P.le_trans _ _ _ (h02 x) (h23 x)
    have h13 : ∀ x, P.le ⟨1, uOf x⟩ ⟨3, yOf x⟩ := fun x => P.le_trans _ _ _ (h12 (uOf x)) (h23 x)
    match ia, ib with
    | 0, 0 =>
      have : xa = xb := hu_inj _ _ (hM_inj _ _ hab)
      subst this; exact Or.inl (P.le_refl _)
    | 0, 1 =>
      have : uOf xa = xb := hM_inj _ _ hab
      subst this; exact Or.inl (h01 xa)
    | 0, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (h02 xa)
    | 0, 3 =>
      have h1 : xa = yInv xb := hu_inj _ _ (hM_inj _ _ hab)
      have h2 : yOf xa = xb := by rw [h1]; exact hyInv_spec xb
      subst h2; exact Or.inl (h03 xa)
    | 1, 0 =>
      have : xa = uOf xb := hM_inj _ _ hab
      subst this; exact Or.inr (h01 xb)
    | 1, 1 =>
      have : xa = xb := hM_inj _ _ hab
      subst this; exact Or.inl (P.le_refl _)
    | 1, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (h12 xa)
    | 1, 3 =>
      have h1 : xa = uOf (yInv xb) := hM_inj _ _ hab
      subst h1
      have h2 := h13 (yInv xb)
      rw [hyInv_spec xb] at h2
      exact Or.inl h2
    | 2, 0 =>
      dsimp [cid] at hab; subst hab; exact Or.inr (h02 xb)
    | 2, 1 =>
      dsimp [cid] at hab; subst hab; exact Or.inr (h12 xb)
    | 2, 2 =>
      dsimp [cid] at hab; subst hab; exact Or.inl (P.le_refl _)
    | 2, 3 =>
      dsimp [cid] at hab; subst hab
      have h2 := h23 (yInv xb)
      rw [hyInv_spec xb] at h2
      exact Or.inl h2
    | 3, 0 =>
      have h1 : yInv xa = xb := hu_inj _ _ (hM_inj _ _ hab)
      have h2 : yOf xb = xa := by rw [← h1]; exact hyInv_spec xa
      subst h2; exact Or.inr (h03 xb)
    | 3, 1 =>
      have h1 : uOf (yInv xa) = xb := hM_inj _ _ hab
      subst h1
      have h2 := h13 (yInv xa)
      rw [hyInv_spec xa] at h2
      exact Or.inr h2
    | 3, 2 =>
      dsimp [cid] at hab; subst hab
      have h2 := h23 (yInv xa)
      rw [hyInv_spec xa] at h2
      exact Or.inr h2
    | 3, 3 =>
      have h1 : yInv xa = yInv xb := hu_inj _ _ (hM_inj _ _ hab)
      have h2 : xa = xb := by rw [← hyInv_spec xa, h1, hyInv_spec xb]
      subst h2; exact Or.inl (P.le_refl _)
  · -- Nestedness: for each `v : Fin r2`, `chainRanks cid v` is either
    -- `{0,1,2,3}` (size 4), `{1,2}` (size 2), or `{2}` (size 1)!
    have htype : ∀ v : Fin r2,
        ((∃ x, M (uOf x) = v) ∧ ∀ i : Fin 4, chainRanks cid v i) ∨
        ((¬ ∃ x, M (uOf x) = v) ∧ (∃ u, M u = v) ∧
          ∀ i : Fin 4, chainRanks cid v i ↔ (i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩)) ∨
        ((¬ ∃ u, M u = v) ∧
          ∀ i : Fin 4, chainRanks cid v i ↔ i = ⟨2, by omega⟩) := by
      intro v
      by_cases hx : ∃ x, M (uOf x) = v
      · left; refine ⟨hx, ?_⟩
        rcases hx with ⟨x, hxv⟩
        intro ⟨i, hi⟩
        match i with
        | 0 => exact ⟨x, hxv⟩
        | 1 => exact ⟨uOf x, hxv⟩
        | 2 => exact ⟨v, rfl⟩
        | 3 => exact ⟨yOf x, by dsimp [cid]; rw [hyInv_left x]; exact hxv⟩
      · by_cases hu : ∃ u, M u = v
        · right; left; refine ⟨hx, hu, ?_⟩
          rcases hu with ⟨u, huv⟩
          intro ⟨i, hi⟩
          match i with
          | 0 =>
            simp only [chainRanks, Fin.mk.injEq]
            constructor
            · rintro ⟨x, hxv⟩; exact (hx ⟨x, hxv⟩).elim
            · rintro (h | h) <;> omega
          | 1 =>
            exact ⟨fun _ => Or.inl rfl, fun _ => ⟨u, huv⟩⟩
          | 2 =>
            exact ⟨fun _ => Or.inr rfl, fun _ => ⟨v, rfl⟩⟩
          | 3 =>
            simp only [chainRanks, Fin.mk.injEq]
            constructor
            · rintro ⟨y, hyv⟩; exact (hx ⟨yInv y, hyv⟩).elim
            · rintro (h | h) <;> omega
        · right; right; refine ⟨hu, ?_⟩
          intro ⟨i, hi⟩
          match i with
          | 0 =>
            simp only [chainRanks, Fin.mk.injEq]
            constructor
            · rintro ⟨x, hxv⟩; exact (hu ⟨uOf x, hxv⟩).elim
            · intro h; omega
          | 1 =>
            simp only [chainRanks, Fin.mk.injEq]
            constructor
            · rintro ⟨u, huv⟩; exact (hu ⟨u, huv⟩).elim
            · intro h; omega
          | 2 =>
            exact ⟨fun _ => rfl, fun _ => ⟨v, rfl⟩⟩
          | 3 =>
            simp only [chainRanks, Fin.mk.injEq]
            constructor
            · rintro ⟨y, hyv⟩; exact (hu ⟨uOf (yInv y), hyv⟩).elim
            · intro h; omega
    have hcard4 : ∀ v, (∀ i : Fin 4, chainRanks cid v i) → cardPred 4 (chainRanks cid v) = 4 := by
      intro v hall; exact (cardPred_eq_n_iff _).mpr hall
    have hcard2 : ∀ v, (∀ i : Fin 4, chainRanks cid v i ↔ (i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩)) →
        cardPred 4 (chainRanks cid v) = 2 := by
      intro v hiff
      rw [cardPred_congr _ _ hiff]
      rw [cardPred_union_disjoint _ _ (fun i ⟨h1, h2⟩ => by rw [h1] at h2; cases h2)]
      rw [cardPred_singleton, cardPred_singleton]
    have hcard1 : ∀ v, (∀ i : Fin 4, chainRanks cid v i ↔ i = ⟨2, by omega⟩) →
        cardPred 4 (chainRanks cid v) = 1 := by
      intro v hiff
      rw [cardPred_congr _ _ hiff, cardPred_singleton]
    intro c₁ c₂ hle i hi
    rcases htype c₁ with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
    rcases htype c₂ with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
    · exact h2 i
    · rw [hcard4 c₁ h1, hcard2 c₂ h2] at hle; omega
    · rw [hcard4 c₁ h1, hcard1 c₂ h2] at hle; omega
    · exact h2 i
    · exact (h2 i).mpr ((h1 i).mp hi)
    · rw [hcard2 c₁ h1, hcard1 c₂ h2] at hle; omega
    · exact h2 i
    · exact (h2 i).mpr (Or.inr ((h1 i).mp hi))
    · exact (h2 i).mpr ((h1 i).mp hi)

/-! ## Strictly Graded Posets and the Consecutive-Level Cover Subposet -/

/-- Standard graded-poset condition: every relation between distinct ranks factors
    through the next rank (possibly at its upper endpoint), every element below top rank has an upper cover,
    and every element above rank 0 has a lower cover (equivalently, every maximal chain
    meets all `h + 1` levels and has length `h`). -/
def IsGraded {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) : Prop :=
  (∀ a b : Elem r, P.le a b → a.1.val < b.1.val →
    ∃ c : Elem r, c.1.val = a.1.val + 1 ∧ P.le a c ∧ P.le c b) ∧
  (∀ a : Elem r, a.1.val < h → ∃ c : Elem r, c.1.val = a.1.val + 1 ∧ P.le a c) ∧
  (∀ b : Elem r, 0 < b.1.val → ∃ c : Elem r, c.1.val + 1 = b.1.val ∧ P.le c b)

/-- Transitive closure of consecutive-level relations of `P`, indexed by rank gap `d`. -/
def coverLeAux {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) :
    Nat → Elem r → Elem r → Prop
  | 0, a, b => a = b
  | d + 1, a, b =>
      ∃ c : Elem r, c.1.val = a.1.val + 1 ∧ P.le a c ∧ coverLeAux P d c b

private theorem coverLeAux_rank {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) :
    ∀ {d : Nat} {a b : Elem r}, coverLeAux P d a b → b.1.val = a.1.val + d
  | 0, _, _, hab => by subst hab; omega
  | d + 1, a, b, ⟨c, hc, _, hcb⟩ => by
      have ih := coverLeAux_rank P hcb; omega

private theorem coverLeAux_le {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) :
    ∀ {d : Nat} {a b : Elem r}, coverLeAux P d a b → P.le a b
  | 0, a, _, hab => by subst hab; exact P.le_refl a
  | d + 1, a, b, ⟨c, _, hac, hcb⟩ => P.le_trans a c b hac (coverLeAux_le P hcb)

private theorem coverLeAux_trans {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) :
    ∀ {d₁ d₂ : Nat} {a b c : Elem r},
      coverLeAux P d₁ a b → coverLeAux P d₂ b c → coverLeAux P (d₁ + d₂) a c
  | 0, d₂, a, _, c, hab, hbc => by
      subst hab; simpa [Nat.zero_add] using hbc
  | d₁ + 1, d₂, a, b, c, ⟨m, hm, ham, hmb⟩, hbc => by
      have hmc := coverLeAux_trans P hmb hbc
      have heq : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
      rw [heq]
      exact ⟨m, hm, ham, hmc⟩

/-- Order relation generated by the consecutive-level cover edges of `P`. -/
def coverLe {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) (a b : Elem r) : Prop :=
  a.1.val ≤ b.1.val ∧ coverLeAux P (b.1.val - a.1.val) a b

private theorem coverLe_le {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    {a b : Elem r} (hab : coverLe P a b) : P.le a b :=
  coverLeAux_le P hab.2

private theorem coverLe_step {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    {a b : Elem r} (hrk : b.1.val = a.1.val + 1) (hab : P.le a b) : coverLe P a b := by
  refine ⟨by omega, ?_⟩
  have hd : b.1.val - a.1.val = 1 := by omega
  rw [hd]
  exact ⟨b, hrk, hab, rfl⟩

/-- The strictly graded subposet of `P` generated by its consecutive-level relations. -/
def GradedPoset.coverSubposet {h : Nat} {r : Fin (h + 1) → Nat}
    (P : GradedPoset h r) : GradedPoset h r where
  pos := P.pos
  le := coverLe P
  le_refl a := ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
  le_antisymm a b hab hba := P.le_antisymm a b (coverLe_le P hab) (coverLe_le P hba)
  le_trans a b c hab hbc := by
    refine ⟨Nat.le_trans hab.1 hbc.1, ?_⟩
    have hd : c.1.val - a.1.val = (b.1.val - a.1.val) + (c.1.val - b.1.val) := by
      have := hab.1; have := hbc.1; omega
    rw [hd]
    exact coverLeAux_trans P hab.2 hbc.2
  le_rank a b hab := hab.1
  le_same_rank a b hab heq := P.le_same_rank a b (coverLe_le P hab) heq

theorem GradedPoset.coverSubposet_hasNMP {h : Nat} {r : Fin (h + 1) → Nat}
    (P : GradedPoset h r) (hNMP : HasNMP P) : HasNMP P.coverSubposet := by
  have hup : ∀ (d : Nat) (i j : Fin (h + 1)), j.val = i.val + d →
      ∀ S : Fin (r i) → Prop,
        r j * cardPred (r i) S ≤ r i * cardPred (r j) (P.coverSubposet.nbhd i j S) := by
    intro d
    induction d with
    | zero =>
      intro i j hij S
      have hjeq : i = j := Fin.ext (by omega)
      subst hjeq
      have hsub : ∀ x : Fin (r i), S x → P.coverSubposet.nbhd i i S x :=
        fun x hx => ⟨x, hx, Or.inl (P.coverSubposet.le_refl ⟨i, x⟩)⟩
      exact Nat.mul_le_mul_left (r i) (cardPred_mono _ _ hsub)
    | succ d ih =>
      intro i j hij S
      let k : Fin (h + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
      let T : Fin (r k) → Prop := P.nbhd i k S
      have hstep1 : r k * cardPred (r i) S ≤ r i * cardPred (r k) T := hNMP i k S
      have hstep2 : r j * cardPred (r k) T ≤ r k * cardPred (r j) (P.coverSubposet.nbhd k j T) :=
        ih k j (by dsimp [k]; omega) T
      have hsub : ∀ y : Fin (r j), P.coverSubposet.nbhd k j T y → P.coverSubposet.nbhd i j S y := by
        rintro y ⟨z, ⟨x, hxS, hxz⟩, hzy⟩
        have hxz_le : P.le ⟨i, x⟩ ⟨k, z⟩ :=
          (P.comparable_lt_iff (by dsimp [k]; omega) x z).mp hxz
        have hxz_c : P.coverSubposet.le ⟨i, x⟩ ⟨k, z⟩ :=
          coverLe_step P (by dsimp [k]) hxz_le
        have hzy_le : P.coverSubposet.le ⟨k, z⟩ ⟨j, y⟩ := by
          by_cases hkj : k.val = j.val
          · rcases hzy with h1 | h2
            · exact h1
            · have heq := P.coverSubposet.le_same_rank _ _ h2 (Fin.ext hkj.symm)
              rw [heq]; exact P.coverSubposet.le_refl _
          · exact (P.coverSubposet.comparable_lt_iff (by dsimp [k] at hkj ⊢; omega) z y).mp hzy
        exact ⟨x, hxS, Or.inl (P.coverSubposet.le_trans _ _ _ hxz_c hzy_le)⟩
      have hmono : cardPred (r j) (P.coverSubposet.nbhd k j T) ≤
          cardPred (r j) (P.coverSubposet.nbhd i j S) := cardPred_mono _ _ hsub
      have hmul1 : r k * (r j * cardPred (r i) S) ≤ r k * (r i * cardPred (r j) (P.coverSubposet.nbhd i j S)) := by
        calc r k * (r j * cardPred (r i) S)
            = r j * (r k * cardPred (r i) S) := by rw [Nat.mul_left_comm]
          _ ≤ r j * (r i * cardPred (r k) T) := Nat.mul_le_mul_left _ hstep1
          _ = r i * (r j * cardPred (r k) T) := by rw [Nat.mul_left_comm]
          _ ≤ r i * (r k * cardPred (r j) (P.coverSubposet.nbhd k j T)) := Nat.mul_le_mul_left _ hstep2
          _ ≤ r i * (r k * cardPred (r j) (P.coverSubposet.nbhd i j S)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
          _ = r k * (r i * cardPred (r j) (P.coverSubposet.nbhd i j S)) := by rw [Nat.mul_left_comm]
      exact Nat.le_of_mul_le_mul_left hmul1 (P.pos k)
  have hdn : ∀ (d : Nat) (i j : Fin (h + 1)), i.val = j.val + d →
      ∀ S : Fin (r i) → Prop,
        r j * cardPred (r i) S ≤ r i * cardPred (r j) (P.coverSubposet.nbhd i j S) := by
    intro d
    induction d with
    | zero =>
      intro i j hij S
      have hjeq : i = j := Fin.ext (by omega)
      subst hjeq
      have hsub : ∀ x : Fin (r i), S x → P.coverSubposet.nbhd i i S x :=
        fun x hx => ⟨x, hx, Or.inl (P.coverSubposet.le_refl ⟨i, x⟩)⟩
      exact Nat.mul_le_mul_left (r i) (cardPred_mono _ _ hsub)
    | succ d ih =>
      intro i j hij S
      let k : Fin (h + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      let T : Fin (r k) → Prop := P.nbhd i k S
      have hstep1 : r k * cardPred (r i) S ≤ r i * cardPred (r k) T := hNMP i k S
      have hstep2 : r j * cardPred (r k) T ≤ r k * cardPred (r j) (P.coverSubposet.nbhd k j T) :=
        ih k j (by dsimp [k]; omega) T
      have hsub : ∀ y : Fin (r j), P.coverSubposet.nbhd k j T y → P.coverSubposet.nbhd i j S y := by
        rintro y ⟨z, ⟨x, hxS, hxz⟩, hzy⟩
        have hzx_le : P.le ⟨k, z⟩ ⟨i, x⟩ :=
          (P.comparable_gt_iff (by dsimp [k]; omega) x z).mp hxz
        have hzx_c : P.coverSubposet.le ⟨k, z⟩ ⟨i, x⟩ :=
          coverLe_step P (by dsimp [k]; omega) hzx_le
        have hyz_le : P.coverSubposet.le ⟨j, y⟩ ⟨k, z⟩ := by
          by_cases hkj : k.val = j.val
          · rcases hzy with h1 | h2
            · have heq := P.coverSubposet.le_same_rank _ _ h1 (Fin.ext hkj)
              rw [heq]; exact P.coverSubposet.le_refl _
            · exact h2
          · exact (P.coverSubposet.comparable_gt_iff (by dsimp [k] at hkj ⊢; omega) z y).mp hzy
        exact ⟨x, hxS, Or.inr (P.coverSubposet.le_trans _ _ _ hyz_le hzx_c)⟩
      have hmono : cardPred (r j) (P.coverSubposet.nbhd k j T) ≤
          cardPred (r j) (P.coverSubposet.nbhd i j S) := cardPred_mono _ _ hsub
      have hmul1 : r k * (r j * cardPred (r i) S) ≤ r k * (r i * cardPred (r j) (P.coverSubposet.nbhd i j S)) := by
        calc r k * (r j * cardPred (r i) S)
            = r j * (r k * cardPred (r i) S) := by rw [Nat.mul_left_comm]
          _ ≤ r j * (r i * cardPred (r k) T) := Nat.mul_le_mul_left _ hstep1
          _ = r i * (r j * cardPred (r k) T) := by rw [Nat.mul_left_comm]
          _ ≤ r i * (r k * cardPred (r j) (P.coverSubposet.nbhd k j T)) := Nat.mul_le_mul_left _ hstep2
          _ ≤ r i * (r k * cardPred (r j) (P.coverSubposet.nbhd i j S)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
          _ = r k * (r i * cardPred (r j) (P.coverSubposet.nbhd i j S)) := by rw [Nat.mul_left_comm]
      exact Nat.le_of_mul_le_mul_left hmul1 (P.pos k)
  intro i j S
  by_cases hle : i.val ≤ j.val
  · exact hup (j.val - i.val) i j (by omega) S
  · exact hdn (i.val - j.val) i j (by omega) S

theorem GradedPoset.coverSubposet_isGraded {h : Nat} {r : Fin (h + 1) → Nat}
    (P : GradedPoset h r) (hNMP : HasNMP P) : IsGraded P.coverSubposet := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab hgap
    have hd : b.1.val - a.1.val = (b.1.val - a.1.val - 1) + 1 := by omega
    have haux := hab.2
    rw [hd] at haux
    rcases haux with ⟨c, hc, hac, hcb⟩
    have hcrk : c.1.val ≤ b.1.val := by omega
    have hcd : b.1.val - c.1.val = b.1.val - a.1.val - 1 := by omega
    exact ⟨c, hc, coverLe_step P hc hac, ⟨hcrk, hcd.symm ▸ hcb⟩⟩
  · intro a ha
    let k : Fin (h + 1) := ⟨a.1.val + 1, by omega⟩
    have hn := hNMP a.1 k (fun x => x = a.2)
    rw [cardPred_singleton] at hn
    have hpos : 0 < cardPred (r k) (P.nbhd a.1 k (fun x => x = a.2)) := by
      have hrk := P.pos k
      apply Classical.byContradiction; intro h0
      have hze : cardPred (r k) (P.nbhd a.1 k (fun x => x = a.2)) = 0 := by omega
      rw [hze, Nat.mul_zero, Nat.mul_one] at hn; omega
    rcases (cardPred_pos_iff _).mp hpos with ⟨y, x, rfl, hcmp⟩
    have hle : P.le a ⟨k, y⟩ := (P.comparable_lt_iff (by dsimp [k]; omega) a.2 y).mp hcmp
    exact ⟨⟨k, y⟩, rfl, coverLe_step P rfl hle⟩
  · intro b hb
    let k : Fin (h + 1) := ⟨b.1.val - 1, by have := b.1.isLt; omega⟩
    have hn := hNMP b.1 k (fun x => x = b.2)
    rw [cardPred_singleton] at hn
    have hpos : 0 < cardPred (r k) (P.nbhd b.1 k (fun x => x = b.2)) := by
      have hrk := P.pos k
      apply Classical.byContradiction; intro h0
      have hze : cardPred (r k) (P.nbhd b.1 k (fun x => x = b.2)) = 0 := by omega
      rw [hze, Nat.mul_zero, Nat.mul_one] at hn; omega
    rcases (cardPred_pos_iff _).mp hpos with ⟨y, x, rfl, hcmp⟩
    have hle : P.le ⟨k, y⟩ b := (P.comparable_gt_iff (by dsimp [k]; omega) b.2 y).mp hcmp
    exact ⟨⟨k, y⟩, by dsimp [k]; omega, coverLe_step P (by dsimp [k]; omega) hle⟩

theorem HasNesting.of_coverSubposet {h : Nat} {r : Fin (h + 1) → Nat}
    {P : GradedPoset h r} (hN : HasNesting P.coverSubposet) : HasNesting P := by
  rcases hN with ⟨K, cid, hne, hch, hnest⟩
  refine ⟨K, cid, hne, ?_, hnest⟩
  intro a b hab
  rcases hch a b hab with hle | hge
  · exact Or.inl (coverLe_le P hle)
  · exact Or.inr (coverLe_le P hge)

/-- The level sizes are part of the type of a poset. -/
abbrev GradedPoset.rankSizes {h : Nat} {r : Fin (h + 1) → Nat} (_P : GradedPoset h r) := r

/-- Reduce to the graded suborder generated by adjacent levels. The type preserves the
    levels, so unimodality and symmetry transfer by definition. A nesting lifts unchanged. -/
theorem GradedPoset.coverSubposet_reduction {h : Nat} {r : Fin (h + 1) → Nat}
    (P : GradedPoset h r) (hNMP : HasNMP P) :
    IsGraded P.coverSubposet ∧ HasNMP P.coverSubposet ∧
    (IsRankUnimodal P.rankSizes ↔ IsRankUnimodal P.coverSubposet.rankSizes) ∧
    (IsRankSymmetric P.rankSizes ↔ IsRankSymmetric P.coverSubposet.rankSizes) ∧
    (HasNesting P.coverSubposet → HasNesting P) :=
  ⟨P.coverSubposet_isGraded hNMP, P.coverSubposet_hasNMP hNMP,
    Iff.rfl, Iff.rfl, HasNesting.of_coverSubposet⟩

/-! ## Finite Matroids (for Appendix B) -/

/-- A finite matroid on `Fin n` given by its nonempty family of bases `IsBasis`. -/
structure FinMatroid (n : Nat) where
  IsBasis : (Fin n → Prop) → Prop
  nonempty : ∃ B, IsBasis B
  exchange : ∀ B₁ B₂, IsBasis B₁ → IsBasis B₂ → ∀ x, B₁ x → ¬ B₂ x →
    ∃ y, B₂ y ∧ ¬ B₁ y ∧ IsBasis (fun z => (B₁ z ∧ z ≠ x) ∨ z = y)

/-- A subset `I ⊆ Fin n` is independent in `M` if it is contained in some basis. -/
def FinMatroid.IsIndep {n : Nat} (M : FinMatroid n) (I : Fin n → Prop) : Prop :=
  ∃ B, M.IsBasis B ∧ ∀ x, I x → B x

/-- A subset `S ⊆ Fin n` is spanning in `M` if it contains some basis. -/
def FinMatroid.IsSpanning {n : Nat} (M : FinMatroid n) (S : Fin n → Prop) : Prop :=
  ∃ B, M.IsBasis B ∧ ∀ x, B x → S x

/-- Smallest `k ≤ bound` satisfying `Q k` (returns `bound` if none smaller). -/
private noncomputable def minSatAux (Q : Nat → Prop) : Nat → Nat
  | 0 => 0
  | b + 1 => if Q (minSatAux Q b) then minSatAux Q b else b + 1

private theorem minSatAux_le (Q : Nat → Prop) : ∀ b, minSatAux Q b ≤ b
  | 0 => Nat.le_refl 0
  | b + 1 => by
    unfold minSatAux
    by_cases h : Q (minSatAux Q b)
    · simp only [h, ite_true]; exact Nat.le_trans (minSatAux_le Q b) (Nat.le_succ b)
    · simp only [h, ite_false]; exact Nat.le_refl _

private theorem minSatAux_spec (Q : Nat → Prop) :
    ∀ b, (∃ k, k ≤ b ∧ Q k) → Q (minSatAux Q b) ∧ ∀ k, k ≤ b → Q k → minSatAux Q b ≤ k
  | 0, ⟨k, hk, hQk⟩ => by
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨hQk, fun k' hk' _ => by unfold minSatAux; omega⟩
  | b + 1, ⟨k, hk, hQk⟩ => by
    unfold minSatAux
    by_cases h : Q (minSatAux Q b)
    · have hif : (if Q (minSatAux Q b) then minSatAux Q b else b + 1) = minSatAux Q b := by
        split <;> first | rfl | contradiction
      rw [hif]
      refine ⟨h, fun k' hk' hQk' => ?_⟩
      by_cases hkb : k' ≤ b
      · exact (minSatAux_spec Q b ⟨k', hkb, hQk'⟩).2 k' hkb hQk'
      · exact Nat.le_trans (minSatAux_le Q b) (by omega)
    · have hif : (if Q (minSatAux Q b) then minSatAux Q b else b + 1) = b + 1 := by
        split <;> first | rfl | contradiction
      rw [hif]
      have hnone : ∀ k', k' ≤ b → ¬ Q k' := fun k' hkb hQk' =>
        h (minSatAux_spec Q b ⟨k', hkb, hQk'⟩).1
      have hkeq : k = b + 1 := by
        by_cases hkb : k ≤ b
        · exact (hnone k hkb hQk).elim
        · omega
      subst hkeq
      exact ⟨hQk, fun k' hk' hQk' => by
        by_cases hkb : k' ≤ b
        · exact (hnone k' hkb hQk').elim
        · omega⟩

/-- The rank function `r_M(Y) = max_{B basis} |B ∩ Y|` of a finite matroid `M`. -/
noncomputable def FinMatroid.rank {n : Nat} (M : FinMatroid n) (Y : Fin n → Prop) : Nat :=
  minSatAux (fun r => ∀ B, M.IsBasis B → cardPred n (fun x => B x ∧ Y x) ≤ r) n

theorem FinMatroid.card_inter_le_rank {n : Nat} (M : FinMatroid n)
    {B : Fin n → Prop} (hB : M.IsBasis B) (Y : Fin n → Prop) :
    cardPred n (fun x => B x ∧ Y x) ≤ M.rank Y :=
  (minSatAux_spec (fun r => ∀ B', M.IsBasis B' → cardPred n (fun x => B' x ∧ Y x) ≤ r) n
    ⟨n, Nat.le_refl n, fun B' _ => cardPred_le_n n (fun x => B' x ∧ Y x)⟩).1 B hB

theorem FinMatroid.rank_le_of_forall {n : Nat} (M : FinMatroid n) (Y : Fin n → Prop) {k : Nat}
    (hk : ∀ B, M.IsBasis B → cardPred n (fun x => B x ∧ Y x) ≤ k) :
    M.rank Y ≤ k := by
  by_cases hkn : k ≤ n
  · exact (minSatAux_spec (fun r => ∀ B', M.IsBasis B' → cardPred n (fun x => B' x ∧ Y x) ≤ r) n
      ⟨n, Nat.le_refl n, fun B' _ => cardPred_le_n n (fun x => B' x ∧ Y x)⟩).2 k hkn hk
  · exact Nat.le_trans (minSatAux_le _ n) (by omega)

theorem FinMatroid.rank_univ_eq {n t : Nat} (M : FinMatroid n)
    (hcard : ∀ B, M.IsBasis B → cardPred n B = t) :
    M.rank (fun _ => True) = t := by
  have hle : M.rank (fun _ => True) ≤ t := by
    apply M.rank_le_of_forall
    intro B hB
    have heq : cardPred n (fun x => B x ∧ True) = cardPred n B :=
      cardPred_congr _ _ (fun x => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)
    rw [heq]; exact Nat.le_of_eq (hcard B hB)
  rcases M.nonempty with ⟨B₀, hB₀⟩
  have hge := M.card_inter_le_rank hB₀ (fun _ => True)
  have heq : cardPred n (fun x => B₀ x ∧ True) = cardPred n B₀ :=
    cardPred_congr _ _ (fun x => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)
  rw [heq, hcard B₀ hB₀] at hge
  omega

/-- Rank lower bound `rk(Y) ≥ (t / n) * |Y|`, stated integrally as:
    for every `Y ⊆ Fin n`, there exists a basis `B` with `n * |B ∩ Y| ≥ t * |Y|`. -/
def FinMatroid.HasLinearRankLowerBound {n : Nat} (M : FinMatroid n) (t : Nat) : Prop :=
  ∀ Y : Fin n → Prop, ∃ B, M.IsBasis B ∧
    t * cardPred n Y ≤ n * cardPred n (fun y => B y ∧ Y y)

/-! ## Explicit Named External Hypotheses (cited published theorems) -/

/-- Anderson (1968) and Griggs (1977): every finite (strictly) graded, rank-symmetric,
    rank-unimodal NMP poset admits a nested chain decomposition. -/
def AndersonGriggsHyp : Prop :=
  ∀ (h : Nat) (r : Fin (h + 1) → Nat) (P : GradedPoset h r),
    IsGraded P → HasNMP P → IsRankUnimodal r → IsRankSymmetric r → HasNesting P

/-- Lift `AndersonGriggsHyp` from strictly graded posets to any `GradedPoset` via `coverSubposet`. -/
theorem AndersonGriggsHyp.apply (hAG : AndersonGriggsHyp)
    {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hU : IsRankUnimodal r) (hS : IsRankSymmetric r) : HasNesting P := by
  obtain ⟨hg, hn, hu, hs, lift⟩ := P.coverSubposet_reduction hNMP
  exact lift (hAG h r P.coverSubposet hg hn (hu.mp hU) (hs.mp hS))

/-- Wang (2005), restated in Chang–Li (2019; arXiv:1709.01768v1), Theorem 2.1:
    every finite (strictly) graded, rank-unimodal NMP poset of rank 2 admits
    a nested chain decomposition. -/
def WangRank2Hyp : Prop :=
  ∀ (r0 r1 r2 : Nat) (P : GradedPoset 2 (rank2Vec r0 r1 r2)),
    IsGraded P → HasNMP P → IsRankUnimodal (rank2Vec r0 r1 r2) → HasNesting P

/-- Lift `WangRank2Hyp` from strictly graded posets to any `GradedPoset` via `coverSubposet`. -/
theorem WangRank2Hyp.apply (hWang : WangRank2Hyp)
    {r0 r1 r2 : Nat} (P : GradedPoset 2 (rank2Vec r0 r1 r2))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank2Vec r0 r1 r2)) : HasNesting P := by
  obtain ⟨hg, hn, hu, _, lift⟩ := P.coverSubposet_reduction hNMP
  exact lift (hWang r0 r1 r2 P.coverSubposet hg hn (hu.mp hU))

/-- Hsu–Logan–Shahriari (2009), restated as Chang–Li (2019; arXiv:1709.01768v1), Theorem 2.3(a)–(d)
    (the paywalled Discrete Math. 309 (2009) text was not opened directly):
    A strictly graded reduced rank-3 NMP poset `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`)
    is nested whenever:
    (a) `r1 ≥ r2 - ⌈r2 / r0⌉ + 1` (equivalently `r0 * (r2 - r1) < r2`; note `r2 - r1 ≤ ⌊r1 / r0⌋` is a sufficient condition only, as `(3,5,7,3)` satisfies (a) with gap `2 > 1 = ⌊5 / 3⌋`),
    (b) `r1 = r0 + 1`,
    (c) `r2 > r0 * r1`, or
    (d) `r1 ∣ r2`. -/
def HLS09Hyp : Prop :=
  ∀ (r0 r1 r2 : Nat) (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)),
    IsGraded P → HasNMP P → r0 < r1 → r1 < r2 →
    (r1 + (r2 + r0 - 1) / r0 ≥ r2 + 1 ∨ r1 = r0 + 1 ∨ r2 > r0 * r1 ∨ r1 ∣ r2) →
    HasNesting P

/-- Lift `HLS09Hyp` from strictly graded posets to any `GradedPoset` via `coverSubposet`. -/
theorem HLS09Hyp.apply (hHLS : HLS09Hyp)
    {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hc : r1 + (r2 + r0 - 1) / r0 ≥ r2 + 1 ∨ r1 = r0 + 1 ∨ r2 > r0 * r1 ∨ r1 ∣ r2) :
    HasNesting P := by
  obtain ⟨hg, hn, _, _, lift⟩ := P.coverSubposet_reduction hNMP
  exact lift (hHLS r0 r1 r2 P.coverSubposet hg hn hr01 hr12 hc)

/-- Escamilla–Nicolae–Salerno–Shahriari–Tirrell (2011), Theorem 1.4(a)–(c),
    restated as Chang–Li (2019; arXiv:1709.01768v1), Theorem 2.4(a)–(c)
    (the paywalled Order 28 (2011) text was not opened directly):
    A strictly graded reduced rank-3 NMP poset `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`)
    is nested whenever:
    (a) `r0 ∣ r1`,
    (b) `(r0 + 1) ∣ r1`, or
    (c) for all `1 ≤ i ≤ r1 - r0 - 1`, `⌊r0 * i / (r1 - r0)⌋ ≤ ⌈r0 * (1 + i) / (r2 - r0)⌉`. -/
def ENSST11Hyp : Prop :=
  ∀ (r0 r1 r2 : Nat) (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)),
    IsGraded P → HasNMP P → r0 < r1 → r1 < r2 →
    (r0 ∣ r1 ∨ (r0 + 1) ∣ r1 ∨
      ∀ i : Nat, 1 ≤ i → i ≤ r1 - r0 - 1 →
        (r0 * i) / (r1 - r0) ≤ (r0 * (1 + i) + (r2 - r0) - 1) / (r2 - r0)) →
    HasNesting P

/-- Lift `ENSST11Hyp` from strictly graded posets to any `GradedPoset` via `coverSubposet`. -/
theorem ENSST11Hyp.apply (hENSST : ENSST11Hyp)
    {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hc : r0 ∣ r1 ∨ (r0 + 1) ∣ r1 ∨
      ∀ i : Nat, 1 ≤ i → i ≤ r1 - r0 - 1 →
        (r0 * i) / (r1 - r0) ≤ (r0 * (1 + i) + (r2 - r0) - 1) / (r2 - r0)) :
    HasNesting P := by
  obtain ⟨hg, hn, _, _, lift⟩ := P.coverSubposet_reduction hNMP
  exact lift (hENSST r0 r1 r2 P.coverSubposet hg hn hr01 hr12 hc)

/-- Edmonds (1965), *Minimum Partition of a Matroid Into Independent Subsets*,
    J. Res. NBS 69B, pp. 67–72, Theorem 1 (sufficient direction):
    A finite matroid `M` on `Fin n` can be partitioned into `k` (`k ≥ 1`) independent sets
    whenever every subset `A ⊆ Fin n` satisfies `|A| ≤ k * r_M(A)`. -/
def EdmondsPartitionHyp : Prop :=
  ∀ (n k : Nat) (M : FinMatroid n), 1 ≤ k →
    (∀ A : Fin n → Prop, cardPred n A ≤ k * M.rank A) →
    ∃ f : Fin n → Fin k, ∀ j : Fin k, M.IsIndep (fun x => f x = j)

/-- Edmonds (1965), *Lehman's Switching Game and a Theorem of Tutte and Nash-Williams*,
    J. Res. NBS 69B, pp. 73–77, Theorem 2 (sufficient direction):
    A finite matroid `M` on `Fin n` can be partitioned into `k` (`k ≥ 1`) spanning sets
    whenever every subset `A ⊆ Fin n` satisfies `k * (r_M(E) - r_M(E \ A)) ≤ |A|`. -/
def EdmondsPackingHyp : Prop :=
  ∀ (n k : Nat) (M : FinMatroid n), 1 ≤ k →
    (∀ A : Fin n → Prop,
      k * (M.rank (fun _ => True) - M.rank (fun x => ¬ A x)) ≤ cardPred n A) →
    ∃ f : Fin n → Fin k, ∀ j : Fin k, M.IsSpanning (fun x => f x = j)

/-- Derivation in Lean of the disjoint-bases packing corollary from `EdmondsPackingHyp`
    (Edmonds 1965b, Theorem 2). -/
theorem edmonds_disjoint_bases {n t : Nat} (M : FinMatroid n)
    (ht1 : 1 ≤ t) (htn : t < n)
    (hcard : ∀ B, M.IsBasis B → cardPred n B = t)
    (hlb : M.HasLinearRankLowerBound t)
    (hEdmPack : EdmondsPackingHyp) :
    ∃ (B : Fin (n / t) → (Fin n → Prop)),
      (∀ j, M.IsBasis (B j)) ∧
      (∀ j₁ j₂ x, B j₁ x → B j₂ x → j₁ = j₂) := by
  let m := n / t
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le ht1).mpr (by omega)
  have hmt : m * t ≤ n := by
    have := Nat.mul_div_le n t; rw [Nat.mul_comm] at this; exact this
  have hru : M.rank (fun _ => True) = t := M.rank_univ_eq hcard
  have hcond : ∀ A : Fin n → Prop,
      m * (M.rank (fun _ => True) - M.rank (fun x => ¬ A x)) ≤ cardPred n A := by
    intro A
    rw [hru]
    rcases hlb (fun x => ¬ A x) with ⟨B, hB, hB_lb⟩
    have hBrk := M.card_inter_le_rank hB (fun x => ¬ A x)
    have hlb_rk : t * cardPred n (fun x => ¬ A x) ≤ n * M.rank (fun x => ¬ A x) :=
      Nat.le_trans hB_lb (Nat.mul_le_mul_left n hBrk)
    have hcompl : cardPred n A + cardPred n (fun x => ¬ A x) = n := by
      have h := cardPred_compl A; omega
    have hmul : t * (m * (t - M.rank (fun x => ¬ A x))) ≤ t * cardPred n A := by
      have h1 : t * (m * (t - M.rank (fun x => ¬ A x))) = (m * t) * (t - M.rank (fun x => ¬ A x)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm t m]
      have h2 : (m * t) * (t - M.rank (fun x => ¬ A x)) ≤ n * (t - M.rank (fun x => ¬ A x)) :=
        Nat.mul_le_mul_right _ hmt
      have h3 : n * (t - M.rank (fun x => ¬ A x)) = n * t - n * M.rank (fun x => ¬ A x) :=
        Nat.mul_sub_left_distrib n t _
      have h4 : t * cardPred n A + t * cardPred n (fun x => ¬ A x) = n * t := by
        rw [← Nat.mul_add, hcompl, Nat.mul_comm]
      omega
    exact Nat.le_of_mul_le_mul_left hmul ht1
  rcases hEdmPack n m M hm1 hcond with ⟨f, hf⟩
  let Bs : Fin m → (Fin n → Prop) := fun j => Classical.choose (hf j)
  have hBs_spec : ∀ j, M.IsBasis (Bs j) ∧ ∀ x, Bs j x → f x = j :=
    fun j => Classical.choose_spec (hf j)
  refine ⟨Bs, fun j => (hBs_spec j).1, ?_⟩
  intro j₁ j₂ x hx1 hx2
  rw [← (hBs_spec j₁).2 x hx1, (hBs_spec j₂).2 x hx2]

/-- Derivation in Lean of the two-covering-bases corollary from `EdmondsPartitionHyp`
    (Edmonds 1965, Theorem 1). -/
theorem edmonds_covering_bases {n t : Nat} (M : FinMatroid n)
    (_ht1 : 1 ≤ t) (htn : t < n) (h2t : n ≤ 2 * t)
    (hlb : M.HasLinearRankLowerBound t)
    (hEdmPart : EdmondsPartitionHyp) :
    ∃ B₀ B₁, M.IsBasis B₀ ∧ M.IsBasis B₁ ∧ ∀ x, B₀ x ∨ B₁ x := by
  have hn : 0 < n := by omega
  have hcond : ∀ A : Fin n → Prop, cardPred n A ≤ 2 * M.rank A := by
    intro A
    rcases hlb A with ⟨B, hB, hB_lb⟩
    have hBrk := M.card_inter_le_rank hB A
    have hlb_rk : t * cardPred n A ≤ n * M.rank A :=
      Nat.le_trans hB_lb (Nat.mul_le_mul_left n hBrk)
    have hmul : n * cardPred n A ≤ n * (2 * M.rank A) := by
      calc n * cardPred n A
          ≤ (2 * t) * cardPred n A := Nat.mul_le_mul_right _ h2t
        _ = 2 * (t * cardPred n A) := Nat.mul_assoc 2 t _
        _ ≤ 2 * (n * M.rank A) := Nat.mul_le_mul_left 2 hlb_rk
        _ = n * (2 * M.rank A) := by rw [Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left hmul hn
  rcases hEdmPart n 2 M (by omega) hcond with ⟨f, hf⟩
  rcases hf ⟨0, by omega⟩ with ⟨B₀, hB₀, hsub0⟩
  rcases hf ⟨1, by omega⟩ with ⟨B₁, hB₁, hsub1⟩
  refine ⟨B₀, B₁, hB₀, hB₁, fun x => ?_⟩
  have hlt := (f x).isLt
  match hfx : (f x).val with
  | 0 => exact Or.inl (hsub0 x (Fin.ext hfx))
  | 1 => exact Or.inr (hsub1 x (Fin.ext hfx))
  | _ + 2 => omega

end Griggs
