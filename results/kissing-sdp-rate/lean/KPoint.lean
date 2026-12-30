import Product
import Tail
import Density
import KernelTools
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `k`-point SDP programs and product-measure feasibility (`KPoint.lean`)

Formalizes Section 3 and the `k`-point half of Section 4 of the paper:
- Independent `m`-tuples on `S^{n-1}` and product stratum measures
  `λ_m = (L^m / m!) ∏_{i<j} b(x_i ⬝ x_j) dμ^m`.
- Concrete definitions of:
  1. Bekker–de Oliveira Filho's `k`-point program `Δ_k` (`boVal`, [BO, §3, after (1)]),
  2. de Laat et al.'s primal `k`-point program (`dlPrimalVal`, [dL, §2 eq. (3)]),
  3. de Laat et al.'s dual `k`-point program (`dlDualVal`, [dL, §2 eq. (4)]).
- Anchored quadratic-form positivity (`anchored_psd_nonneg`), combinatorial disintegration
  of union sums (`bo_product_anchored_eq`), primal lower bounds (`L ≤ boVal`,
  `1 + L ≤ dlPrimalVal`), weak duality (`dlPrimalVal ≤ dlDualVal`), reduction
  `boVal ≤ dlPrimalVal`, and Delsarte upper bound `dlDualVal ≤ delsartePolyVal`.
-/

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace

namespace KissingSDP

/-! ### Part 1: Independent tuples, pairwise product weights, and stratum measures -/

/-- A slot in `{∅} ∪ S^{n-1}` equipped with the disjoint-union compact Hausdorff topology. -/
abbrev Slot (n : ℕ) := Unit ⊕ Sphere n

/-- An index slot in `{∅} ∪ Fin m`. -/
abbrev IdxSlot (m : ℕ) := Unit ⊕ Fin m

/-- Convert an index slot in `Unit ⊕ Fin m` to a subset of `Fin m` of size `0` or `1`. -/
def slotToFinset {m : ℕ} : IdxSlot m → Finset (Fin m)
  | Sum.inl () => ∅
  | Sum.inr i => {i}

/-- Extending a continuous map on `A × (X × Y)` by a constant `z₀` on empty slots is continuous. -/
lemma continuous_slot_extend {A X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : A → X × Y → Z}
    (hf : Continuous (fun p : A × (X × Y) => f p.1 p.2)) (z₀ : Z) :
    Continuous (fun p : A × ((Unit ⊕ X) × (Unit ⊕ Y)) =>
      match p.2 with
      | (Sum.inr x, Sum.inr y) => f p.1 (x, y)
      | _ => z₀) := by
  let e1 : A × ((Unit ⊕ X) × (Unit ⊕ Y)) ≃ₜ ((A × (Unit ⊕ X)) × Unit) ⊕ ((A × (Unit ⊕ X)) × Y) :=
    (Homeomorph.prodAssoc A (Unit ⊕ X) (Unit ⊕ Y)).symm.trans Homeomorph.prodSumDistrib
  have hcomp : Continuous ((fun p : A × ((Unit ⊕ X) × (Unit ⊕ Y)) =>
      match p.2 with | (Sum.inr x, Sum.inr y) => f p.1 (x, y) | _ => z₀) ∘ e1.symm) := by
    rw [continuous_sum_dom]
    constructor
    · exact continuous_const.congr fun ⟨⟨_, u⟩, _⟩ => by cases u <;> rfl
    · let e2 : (A × (Unit ⊕ X)) × Y ≃ₜ ((A × Unit) × Y) ⊕ ((A × X) × Y) :=
        (Homeomorph.prodSumDistrib.prodCongr (Homeomorph.refl Y)).trans Homeomorph.sumProdDistrib
      have hcomp2 : Continuous (((fun p : A × ((Unit ⊕ X) × (Unit ⊕ Y)) =>
          match p.2 with | (Sum.inr x, Sum.inr y) => f p.1 (x, y) | _ => z₀) ∘
            e1.symm ∘ Sum.inr) ∘ e2.symm) := by
        rw [continuous_sum_dom]
        constructor
        · exact continuous_const
        · exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      simpa [Function.comp_def] using hcomp2.comp e2.continuous
  simpa [Function.comp_def] using hcomp.comp e1.continuous

/-- Set of ordered `m`-tuples of unit vectors with all distinct pairwise inner products `≤ s`. -/
def IndepTupleSet (n : ℕ) (s : ℝ) (m : ℕ) : Set (Fin m → Sphere n) :=
  { x | ∀ i j : Fin m, i ≠ j → sphereDot (x i) (x j) ≤ s }

lemma isClosed_indepTupleSet (n : ℕ) (s : ℝ) (m : ℕ) :
    IsClosed (IndepTupleSet n s m) := by
  have h : IndepTupleSet n s m =
      ⋂ (i : Fin m), ⋂ (j : Fin m), ⋂ (_ : i ≠ j),
        { x : Fin m → Sphere n | sphereDot (x i) (x j) ≤ s } := by
    ext x; simp [IndepTupleSet]
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  have hpair : Continuous (fun x : Fin m → Sphere n => (x i, x j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact isClosed_le (continuous_sphereDot.comp hpair) continuous_const

lemma isCompact_indepTupleSet (n : ℕ) (s : ℝ) (m : ℕ) :
    IsCompact (IndepTupleSet n s m) :=
  (isClosed_indepTupleSet n s m).isCompact

lemma measurableSet_indepTupleSet (n : ℕ) (s : ℝ) (m : ℕ) :
    MeasurableSet (IndepTupleSet n s m) :=
  (isClosed_indepTupleSet n s m).measurableSet

/-- Admissible singleton slots `x ∈ S^{n-1}` for an anchor `Q : Fin q → Sphere n` at threshold `s`:
either `x` already appears in `Q` or `Q r ⬝ x ≤ s` for all `r` (so `Q ∪ {x}` stays independent). -/
def AdmissibleDLSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) : Set (Sphere n) :=
  { x : Sphere n | (∃ r : Fin q, x = Q r) ∨ ∀ r : Fin q, sphereDot (Q r) x ≤ s }

/-- Admissible slots `I_1(Q) ⊆ {∅} ∪ S^{n-1}` for an anchor `Q : Fin q → Sphere n` at threshold `s`:
the empty slot is always admissible, and `{x}` is admissible iff `x ∈ AdmissibleDLSlots n s Q`. -/
def AdmissibleBOSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) : Set (Slot n) :=
  { U : Slot n | match U with | Sum.inl () => True | Sum.inr x => x ∈ AdmissibleDLSlots n s Q }

/-- Compact domain of independent anchors and pairs of admissible slots for Bekker–de Oliveira
Filho's `k`-point kernels (`IndepTupleSet n s q` paired with `I_1(Q) × I_1(Q)`). -/
def BOKernelDomain (n : ℕ) (s : ℝ) (q : ℕ) : Set ((Fin q → Sphere n) × (Slot n × Slot n)) :=
  { p | p.1 ∈ IndepTupleSet n s q ∧
        p.2.1 ∈ AdmissibleBOSlots n s p.1 ∧
        p.2.2 ∈ AdmissibleBOSlots n s p.1 }

/-- Compact domain of independent anchors and pairs of admissible singleton slots for de Laat
et al.'s `k`-point kernels (`IndepTupleSet n s q` paired with `AdmissibleDLSlots Q × AdmissibleDLSlots Q`). -/
def DLKernelDomain (n : ℕ) (s : ℝ) (q : ℕ) : Set ((Fin q → Sphere n) × (Sphere n × Sphere n)) :=
  { p | p.1 ∈ IndepTupleSet n s q ∧
        p.2.1 ∈ AdmissibleDLSlots n s p.1 ∧
        p.2.2 ∈ AdmissibleDLSlots n s p.1 }

lemma isClosed_admissibleDLSlots_joint (n : ℕ) (s : ℝ) (q : ℕ) :
    IsClosed { p : (Fin q → Sphere n) × Sphere n | p.2 ∈ AdmissibleDLSlots n s p.1 } := by
  have hrew : { p : (Fin q → Sphere n) × Sphere n | p.2 ∈ AdmissibleDLSlots n s p.1 } =
      (⋃ r : Fin q, { p : (Fin q → Sphere n) × Sphere n | p.2 = p.1 r }) ∪
      (⋂ r : Fin q, { p : (Fin q → Sphere n) × Sphere n | sphereDot (p.1 r) p.2 ≤ s }) := by
    ext p; simp [AdmissibleDLSlots]
  rw [hrew]
  refine (isClosed_iUnion_of_finite fun r => ?_).union (isClosed_iInter fun r => ?_)
  · exact isClosed_eq continuous_snd ((continuous_apply r).comp continuous_fst)
  · have hpair : Continuous (fun p : (Fin q → Sphere n) × Sphere n => (p.1 r, p.2)) :=
      ((continuous_apply r).comp continuous_fst).prodMk continuous_snd
    exact isClosed_le (continuous_sphereDot.comp hpair) continuous_const

lemma isClosed_admissibleBOSlots_joint (n : ℕ) (s : ℝ) (q : ℕ) :
    IsClosed { p : (Fin q → Sphere n) × Slot n | p.2 ∈ AdmissibleBOSlots n s p.1 } := by
  let e : (Fin q → Sphere n) × Slot n ≃ₜ ((Fin q → Sphere n) × Unit) ⊕ ((Fin q → Sphere n) × Sphere n) :=
    Homeomorph.prodSumDistrib
  have hpre : e.symm ⁻¹' { p : (Fin q → Sphere n) × Slot n | p.2 ∈ AdmissibleBOSlots n s p.1 } =
      Sum.inl '' Set.univ ∪
      Sum.inr '' { p : (Fin q → Sphere n) × Sphere n | p.2 ∈ AdmissibleDLSlots n s p.1 } := by
    ext z
    cases z with
    | inl a =>
      rcases a with ⟨Q, ⟨⟩⟩
      change (Sum.inl () : Slot n) ∈ AdmissibleBOSlots n s Q ↔ _
      simp [AdmissibleBOSlots]
    | inr b =>
      rcases b with ⟨Q, x⟩
      change (Sum.inr x : Slot n) ∈ AdmissibleBOSlots n s Q ↔ _
      simp [AdmissibleBOSlots]
  have hcl_sum : IsClosed (e.symm ⁻¹' { p : (Fin q → Sphere n) × Slot n | p.2 ∈ AdmissibleBOSlots n s p.1 }) := by
    rw [hpre]
    exact (Topology.IsClosedEmbedding.inl.isClosedMap _ isClosed_univ).union
      (Topology.IsClosedEmbedding.inr.isClosedMap _ (isClosed_admissibleDLSlots_joint n s q))
  have hEq : { p : (Fin q → Sphere n) × Slot n | p.2 ∈ AdmissibleBOSlots n s p.1 } =
      e ⁻¹' (e.symm ⁻¹' { p : (Fin q → Sphere n) × Slot n | p.2 ∈ AdmissibleBOSlots n s p.1 }) := by
    ext p; simp
  rw [hEq]
  exact hcl_sum.preimage e.continuous

lemma isClosed_admissibleDLSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) :
    IsClosed (AdmissibleDLSlots n s Q) :=
  (isClosed_admissibleDLSlots_joint n s q).preimage (continuous_const.prodMk continuous_id)

lemma isCompact_admissibleDLSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) :
    IsCompact (AdmissibleDLSlots n s Q) :=
  (isClosed_admissibleDLSlots n s Q).isCompact

lemma isClosed_admissibleBOSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) :
    IsClosed (AdmissibleBOSlots n s Q) :=
  (isClosed_admissibleBOSlots_joint n s q).preimage (continuous_const.prodMk continuous_id)

lemma isCompact_admissibleBOSlots (n : ℕ) (s : ℝ) {q : ℕ} (Q : Fin q → Sphere n) :
    IsCompact (AdmissibleBOSlots n s Q) :=
  (isClosed_admissibleBOSlots n s Q).isCompact

lemma isClosed_boKernelDomain (n : ℕ) (s : ℝ) (q : ℕ) :
    IsClosed (BOKernelDomain n s q) := by
  have h1 : IsClosed { p : (Fin q → Sphere n) × (Slot n × Slot n) | p.1 ∈ IndepTupleSet n s q } :=
    (isClosed_indepTupleSet n s q).preimage continuous_fst
  have h2 : IsClosed { p : (Fin q → Sphere n) × (Slot n × Slot n) | p.2.1 ∈ AdmissibleBOSlots n s p.1 } :=
    (isClosed_admissibleBOSlots_joint n s q).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h3 : IsClosed { p : (Fin q → Sphere n) × (Slot n × Slot n) | p.2.2 ∈ AdmissibleBOSlots n s p.1 } :=
    (isClosed_admissibleBOSlots_joint n s q).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact h1.inter (h2.inter h3)

lemma isClosed_dlKernelDomain (n : ℕ) (s : ℝ) (q : ℕ) :
    IsClosed (DLKernelDomain n s q) := by
  have h1 : IsClosed { p : (Fin q → Sphere n) × (Sphere n × Sphere n) | p.1 ∈ IndepTupleSet n s q } :=
    (isClosed_indepTupleSet n s q).preimage continuous_fst
  have h2 : IsClosed { p : (Fin q → Sphere n) × (Sphere n × Sphere n) | p.2.1 ∈ AdmissibleDLSlots n s p.1 } :=
    (isClosed_admissibleDLSlots_joint n s q).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h3 : IsClosed { p : (Fin q → Sphere n) × (Sphere n × Sphere n) | p.2.2 ∈ AdmissibleDLSlots n s p.1 } :=
    (isClosed_admissibleDLSlots_joint n s q).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact h1.inter (h2.inter h3)

lemma indepTupleSet_comp_perm {n q : ℕ} {s : ℝ} {Q : Fin q → Sphere n}
    (hQ : Q ∈ IndepTupleSet n s q) (σ : Equiv.Perm (Fin q)) :
    Q ∘ σ ∈ IndepTupleSet n s q := fun i j hij =>
  hQ (σ i) (σ j) (fun h => hij (σ.injective h))

lemma admissibleDLSlots_comp_perm {n q : ℕ} {s : ℝ} {Q : Fin q → Sphere n}
    (σ : Equiv.Perm (Fin q)) {x : Sphere n} :
    x ∈ AdmissibleDLSlots n s (Q ∘ σ) ↔ x ∈ AdmissibleDLSlots n s Q := by
  simp only [AdmissibleDLSlots, Set.mem_setOf_eq, Function.comp_apply]
  constructor
  · rintro (⟨r, hr⟩ | hall)
    · exact Or.inl ⟨σ r, hr⟩
    · exact Or.inr fun r => by simpa using hall (σ.symm r)
  · rintro (⟨r, hr⟩ | hall)
    · exact Or.inl ⟨σ.symm r, by simpa using hr⟩
    · exact Or.inr fun r => hall (σ r)

lemma admissibleBOSlots_comp_perm {n q : ℕ} {s : ℝ} {Q : Fin q → Sphere n}
    (σ : Equiv.Perm (Fin q)) {U : Slot n} :
    U ∈ AdmissibleBOSlots n s (Q ∘ σ) ↔ U ∈ AdmissibleBOSlots n s Q := by
  cases U with
  | inl u => cases u; simp [AdmissibleBOSlots]
  | inr x => exact admissibleDLSlots_comp_perm σ

lemma admissibleBOSlots_idxSlot {n q : ℕ} {s : ℝ} (Q : Fin q → Sphere n) (u : IdxSlot q) :
    Sum.map id Q u ∈ AdmissibleBOSlots n s Q := by
  cases u with
  | inl a => cases a; simp [AdmissibleBOSlots]
  | inr r => exact Or.inl ⟨r, rfl⟩

lemma admissibleBOSlots_of_w_ne_zero {n q : ℕ} {s : ℝ} {b : ℝ → ℝ} (hb_gt : ∀ t > s, b t = 0)
    (Q : Fin q → Sphere n) {x : Sphere n}
    (hw : (∏ r : Fin q, b (sphereDot (Q r) x)) ≠ 0) :
    Sum.inr x ∈ AdmissibleBOSlots n s Q := by
  right
  intro r
  by_contra hgt
  push Not at hgt
  apply hw
  exact Finset.prod_eq_zero (Finset.mem_univ r) (hb_gt _ hgt)

lemma indepTupleSet_orderEmb {n m q : ℕ} {s : ℝ} {x : Fin m → Sphere n}
    (hx : x ∈ IndepTupleSet n s m) (A : Finset (Fin m)) (hcard : A.card = q) :
    (fun r : Fin q => x (A.orderEmbOfFin hcard r)) ∈ IndepTupleSet n s q := fun i j hij =>
  hx _ _ (fun h => hij ((A.orderEmbOfFin hcard).injective h))

lemma admissibleDLSlots_of_indep {n m q : ℕ} {s : ℝ} {x : Fin m → Sphere n}
    (hx : x ∈ IndepTupleSet n s m) (A : Finset (Fin m)) (hcard : A.card = q) (u : Fin m) :
    x u ∈ AdmissibleDLSlots n s (fun r : Fin q => x (A.orderEmbOfFin hcard r)) := by
  by_cases hu : u ∈ A
  · left
    have hmem : u ∈ Set.range (A.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, by dsimp only; rw [hr]⟩
  · right
    intro r
    have hne : A.orderEmbOfFin hcard r ≠ u := fun h => hu (h ▸ Finset.orderEmbOfFin_mem A hcard r)
    exact hx _ _ hne

lemma admissibleBOSlots_of_indep {n m q : ℕ} {s : ℝ} {x : Fin m → Sphere n}
    (hx : x ∈ IndepTupleSet n s m) (A : Finset (Fin m)) (hcard : A.card = q) (u : IdxSlot m) :
    Sum.map id x u ∈ AdmissibleBOSlots n s (fun r : Fin q => x (A.orderEmbOfFin hcard r)) := by
  cases u with
  | inl a => cases a; simp [AdmissibleBOSlots]
  | inr i => exact admissibleDLSlots_of_indep hx A hcard i

/-- The pairwise product `∏_{i < j} b(x_i ⬝ x_j)` over ordered pairs in `Fin m`. -/
noncomputable def pairProd {n : ℕ} (b : ℝ → ℝ) {m : ℕ} (x : Fin m → Sphere n) : ℝ :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), b (sphereDot (x i) (x j))

lemma measurable_pairProd {n : ℕ} {b : ℝ → ℝ} (hb : Measurable b) (m : ℕ) :
    Measurable (pairProd (n := n) b (m := m)) := by
  unfold pairProd
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  have hpair : Continuous (fun x : Fin m → Sphere n => (x i, x j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact hb.comp (continuous_sphereDot.comp hpair).measurable

lemma pairProd_nonneg {n : ℕ} {b : ℝ → ℝ} (hb : ∀ t, 0 ≤ b t) {m : ℕ} (x : Fin m → Sphere n) :
    0 ≤ pairProd b x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hb _

/-- Bound `pairProd b x ≤ (max C 1) ^ (m * m)` valid for all `C ≥ 0`. -/
lemma pairProd_le_max_pow {n : ℕ} {b : ℝ → ℝ} {C : ℝ} (hb0 : ∀ t, 0 ≤ b t) (hbC : ∀ t, b t ≤ C)
    {m : ℕ} (x : Fin m → Sphere n) :
    pairProd b x ≤ (max C 1) ^ (m * m) := by
  have hle : pairProd b x ≤ ∏ _i : Fin m, ∏ _j ∈ Finset.univ.filter (fun j : Fin m => _i < j), max C 1 :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hb0 _)
      (fun _ _ => Finset.prod_le_prod₀ (fun _ _ => hb0 _) fun _ _ => (hbC _).trans (le_max_left _ _))
  have hcard : ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j)).card ≤ m * m := by
    calc ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j)).card
        ≤ ∑ _i : Fin m, m := Finset.sum_le_sum fun i _ =>
          (Finset.card_filter_le _ _).trans (by simp)
      _ = m * m := by simp [mul_comm]
  have hpow : (∏ i : Fin m, ∏ _j ∈ Finset.univ.filter (fun j : Fin m => i < j), max C 1) =
      (max C 1) ^ (∑ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j)).card) := by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [hpow] at hle
  exact hle.trans (pow_le_pow_right₀ (le_max_right C 1) hcard)

/-- `pairProd b x = 0` outside `IndepTupleSet n s m` whenever `b t = 0` for `t > s`. -/
lemma pairProd_eq_zero_of_not_indep {n : ℕ} {s : ℝ} {b : ℝ → ℝ} (hb0 : ∀ t > s, b t = 0)
    {m : ℕ} {x : Fin m → Sphere n} (hx : x ∉ IndepTupleSet n s m) :
    pairProd b x = 0 := by
  simp only [IndepTupleSet, Set.mem_setOf_eq, not_forall, not_le] at hx
  obtain ⟨i, j, hij, hgt⟩ := hx
  unfold pairProd
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) ?_
    exact hb0 _ hgt
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) ?_
    rw [sphereDot_symm]
    exact hb0 _ hgt

/-- `pairProd` equals the product over all 2-element subsets of `Fin m`, hence is
invariant under every permutation `σ : Equiv.Perm (Fin m)`. -/
lemma pairProd_eq_powersetCard {n : ℕ} (b : ℝ → ℝ) {m : ℕ} (x : Fin m → Sphere n) :
    pairProd b x =
      ∏ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
        if hp : p.card = 2 then
          b (sphereDot (x (p.orderEmbOfFin hp 0)) (x (p.orderEmbOfFin hp 1)))
        else 1 := by
  set S : Finset (Fin m × Fin m) := Finset.univ.sigma (fun i => Finset.univ.filter (fun j : Fin m => i < j))
    |>.map ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; simp at h; simp [h]⟩
  have h1 : pairProd b x = ∏ p ∈ S, b (sphereDot (x p.1) (x p.2)) := by
    unfold pairProd
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  rw [h1]
  refine Finset.prod_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hp
    obtain ⟨⟨i', j'⟩, hlt, heq⟩ := hp
    cases heq
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
  · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hp₁ hp₂
    obtain ⟨⟨i₁', j₁'⟩, h1, heq1⟩ := hp₁
    obtain ⟨⟨i₂', j₂'⟩, h2, heq2⟩ := hp₂
    cases heq1; cases heq2
    dsimp only at h1 h2
    have hmem1 : i₁' ∈ ({i₂', j₂'} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self i₁' {j₁'}
    have hmem2 : j₁' ∈ ({i₂', j₂'} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁')
    have hmem3 : i₂' ∈ ({i₁', j₁'} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self i₂' {j₂'}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
    rcases hmem1 with rfl | rfl
    · rcases hmem2 with h | rfl
      · exact absurd h (ne_of_gt h1)
      · rfl
    · rcases hmem3 with h | rfl
      · exact absurd h (ne_of_lt h2)
      · exact absurd (lt_trans h2 h1) (lt_irrefl _)
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    let e := t.orderEmbOfFin ht.2
    refine ⟨(e 0, e 1), ?_, ?_⟩
    · simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and]
      exact ⟨⟨e 0, e 1⟩, e.strictMono (by decide : (0 : Fin 2) < 1), rfl⟩
    · ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Finset.orderEmbOfFin_mem t ht.2 0
        · exact Finset.orderEmbOfFin_mem t ht.2 1
      · intro ha
        have hrange : Set.range e = (t : Set (Fin m)) := Finset.range_orderEmbOfFin t ht.2
        have : a ∈ Set.range e := hrange ▸ ha
        obtain ⟨k, rfl⟩ := this
        fin_cases k
        · left; rfl
        · right; rfl
  · intro ⟨i, j⟩ hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hp
    obtain ⟨⟨i', j'⟩, hlt, heq⟩ := hp
    cases heq
    have hcard : ({i', j'} : Finset (Fin m)).card = 2 := Finset.card_pair (ne_of_lt hlt)
    simp only [hcard, ↓reduceDIte]
    set e := ({i', j'} : Finset (Fin m)).orderEmbOfFin hcard
    have h0mem : e 0 ∈ ({i', j'} : Finset (Fin m)) := Finset.orderEmbOfFin_mem _ _ 0
    have h1mem : e 1 ∈ ({i', j'} : Finset (Fin m)) := Finset.orderEmbOfFin_mem _ _ 1
    have h01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
    rcases h0mem with h0 | h0 <;> rcases h1mem with h1 | h1
    · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
    · rw [h0, h1]
    · rw [h0, h1] at h01; exact absurd (lt_trans hlt h01) (lt_irrefl _)
    · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)

lemma pairProd_comp_equiv {n : ℕ} (b : ℝ → ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (x : Fin m → Sphere n) :
    pairProd b (x ∘ σ) = pairProd b x := by
  rw [pairProd_eq_powersetCard, pairProd_eq_powersetCard]
  refine Finset.prod_bij (fun p _ => p.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_powersetCard] at hp ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hp.2]⟩
  · intro p₁ _ p₂ _ heq
    exact Finset.map_injective σ.toEmbedding heq
  · intro q hq
    rw [Finset.mem_powersetCard] at hq
    refine ⟨q.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hq.2]⟩
    · ext a; simp
  · intro p hp
    rw [Finset.mem_powersetCard] at hp
    have hcard' : (p.map σ.toEmbedding).card = 2 := by rw [Finset.card_map, hp.2]
    simp only [hp.2, hcard', ↓reduceDIte]
    set e := p.orderEmbOfFin hp.2
    set e' := (p.map σ.toEmbedding).orderEmbOfFin hcard'
    have h0 : σ (e 0) ∈ p.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨e 0, Finset.orderEmbOfFin_mem p hp.2 0, rfl⟩
    have h1 : σ (e 1) ∈ p.map σ.toEmbedding :=
      Finset.mem_map.mpr ⟨e 1, Finset.orderEmbOfFin_mem p hp.2 1, rfl⟩
    have hne : σ (e 0) ≠ σ (e 1) := fun h =>
      (ne_of_lt (e.strictMono (by decide : (0 : Fin 2) < 1))) (σ.injective h)
    have hrange : Set.range e' = ((p.map σ.toEmbedding : Finset (Fin m)) : Set (Fin m)) :=
      Finset.range_orderEmbOfFin _ _
    have h0' : σ (e 0) ∈ Set.range e' := hrange ▸ h0
    have h1' : σ (e 1) ∈ Set.range e' := hrange ▸ h1
    obtain ⟨k0, hk0⟩ := h0'
    obtain ⟨k1, hk1⟩ := h1'
    fin_cases k0 <;> fin_cases k1
    · exfalso; exact hne (hk0.symm.trans hk1)
    · have h0e : e' 0 = σ (e 0) := hk0
      have h1e : e' 1 = σ (e 1) := hk1
      dsimp only [Function.comp_apply]; rw [h0e, h1e]
    · have h0e : e' 1 = σ (e 0) := hk0
      have h1e : e' 0 = σ (e 1) := hk1
      dsimp only [Function.comp_apply]; rw [h0e, h1e, sphereDot_symm]
    · exfalso; exact hne (hk0.symm.trans hk1)

/-- Splitting `pairProd` on `Fin (q + 1)` into the first `q` coordinates and the last coordinate. -/
lemma pairProd_snoc {n q : ℕ} (b : ℝ → ℝ) (Q : Fin q → Sphere n) (y : Sphere n) :
    pairProd b (Fin.snoc Q y) =
      pairProd b Q * ∏ r : Fin q, b (sphereDot (Q r) y) := by
  unfold pairProd
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => Fin.last q < j),
      b (sphereDot (Fin.snoc (α := fun _ => Sphere n) Q y (Fin.last q))
        (Fin.snoc (α := fun _ => Sphere n) Q y j))) = 1 := by
    have hempty : Finset.univ.filter (fun j : Fin (q + 1) => Fin.last q < j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_lt.mpr (Fin.le_last j)
    rw [hempty, Finset.prod_empty]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => i.castSucc < j) =
      insert (Fin.last q) ((Finset.univ.filter (fun j : Fin q => i < j)).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
  have hnotmem : Fin.last q ∉ (Finset.univ.filter (fun j : Fin q => i < j)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_map, Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.snoc_castSucc]

/-- Splitting `pairProd` on `Fin (q + 2)` into the first `q` coordinates and the last two. -/
lemma pairProd_snoc_snoc {n q : ℕ} (b : ℝ → ℝ) (Q : Fin q → Sphere n) (y z : Sphere n) :
    pairProd b (Fin.snoc (Fin.snoc Q y) z) =
      pairProd b Q * (∏ r : Fin q, b (sphereDot (Q r) y)) *
        (∏ r : Fin q, b (sphereDot (Q r) z)) * b (sphereDot y z) := by
  rw [pairProd_snoc, pairProd_snoc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Permutation invariance of product measure integrals on `Fin m → Sphere n`. -/
lemma integral_pi_perm {n m : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    (σ : Equiv.Perm (Fin m)) (F : (Fin m → Sphere n) → ℝ) :
    ∫ x, F (x ∘ σ) ∂(Measure.pi fun _ : Fin m => μ) =
      ∫ x, F x ∂(Measure.pi fun _ : Fin m => μ) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => μ) σ.symm
  rw [← hmp.integral_comp (MeasurableEquiv.piCongrLeft _ σ.symm).measurableEmbedding F]
  congr 1; funext x; congr 1; funext i
  change x (σ i) = Equiv.piCongrLeft (fun _ => Sphere n) σ.symm x i
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- Peeling off the last coordinate of `Measure.pi` on `Fin (q + 1) → Sphere n`. -/
lemma integral_pi_snoc {n q : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    (F : (Fin (q + 1) → Sphere n) → ℝ) (hF : Integrable F (Measure.pi fun _ : Fin (q + 1) => μ)) :
    ∫ y, F y ∂(Measure.pi fun _ : Fin (q + 1) => μ) =
      ∫ Q : Fin q → Sphere n, ∫ z : Sphere n, F (Fin.snoc Q z) ∂μ
        ∂(Measure.pi fun _ : Fin q => μ) := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (q + 1) => μ) (Fin.last q)).symm
  have he_eq : ∀ (p : Sphere n × (Fin q → Sphere n)),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => Sphere n) (Fin.last q)).symm p =
        Fin.snoc p.2 p.1 := fun ⟨z, Q⟩ => by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove]
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
  have hcomp : ∫ y, F y ∂(Measure.pi fun _ : Fin (q + 1) => μ) =
      ∫ p : Sphere n × (Fin q → Sphere n), F (Fin.snoc p.2 p.1)
        ∂(μ.prod (Measure.pi fun _ : Fin q => μ)) := by
    rw [← hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding F]
    congr 1; ext p; exact congr_arg F (he_eq p)
  rw [hcomp]
  have hint_prod : Integrable (fun p : Sphere n × (Fin q → Sphere n) => F (Fin.snoc p.2 p.1))
      (μ.prod (Measure.pi fun _ : Fin q => μ)) := by
    have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding).mpr hF
    exact h1.congr (Filter.Eventually.of_forall fun p => congr_arg F (he_eq p))
  exact integral_prod_symm _ hint_prod

/-- The product stratum measure `(L^m / m!) ∏_{i<j} b(x_i ⬝ x_j) dμ^m` on `Fin m → Sphere n`. -/
noncomputable def prodStratumMeasure {n : ℕ} (μ : Measure (Sphere n)) (L : ℝ) (b : ℝ → ℝ)
    (m : ℕ) : Measure (Fin m → Sphere n) :=
  (Measure.pi fun _ : Fin m => μ).withDensity
    (fun x => ENNReal.ofReal ((L ^ m / (Nat.factorial m : ℝ)) * pairProd b x))

lemma prodStratumMeasure_isFinite {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} {C : ℝ} (hb_meas : Measurable b)
    (hb0 : ∀ t, 0 ≤ b t) (hbC : ∀ t, b t ≤ C) (m : ℕ) :
    IsFiniteMeasure (prodStratumMeasure μ L b m) := by
  constructor
  rw [prodStratumMeasure, withDensity_apply _ MeasurableSet.univ]
  set B : ℝ := (L ^ m / (Nat.factorial m : ℝ)) * (max C 1) ^ (m * m)
  calc (∫⁻ x in Set.univ, ENNReal.ofReal ((L ^ m / (Nat.factorial m : ℝ)) * pairProd b x)
        ∂Measure.pi fun _ : Fin m => μ)
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal B ∂Measure.pi fun _ : Fin m => μ := by
        refine setLIntegral_mono' MeasurableSet.univ fun x _ => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (pairProd_le_max_pow hb0 hbC x) (by positivity)
    _ = ENNReal.ofReal B * (Measure.pi fun _ : Fin m => μ) Set.univ := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma prodStratumMeasure_compl_indep {n : ℕ} (μ : Measure (Sphere n))
    {s L : ℝ} {b : ℝ → ℝ} (hb_gt : ∀ t > s, b t = 0) (m : ℕ) :
    prodStratumMeasure μ L b m (IndepTupleSet n s m)ᶜ = 0 := by
  rw [prodStratumMeasure, withDensity_apply _ (measurableSet_indepTupleSet n s m).compl]
  have hzero : ∀ x ∈ (IndepTupleSet n s m)ᶜ,
      ENNReal.ofReal ((L ^ m / (Nat.factorial m : ℝ)) * pairProd b x) = 0 := by
    intro x hx
    rw [pairProd_eq_zero_of_not_indep hb_gt hx, mul_zero, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun (measurableSet_indepTupleSet n s m).compl hzero, lintegral_zero]

lemma integral_prodStratumMeasure {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} (hb_meas : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    (m : ℕ) (f : (Fin m → Sphere n) → ℝ) :
    ∫ x, f x ∂(prodStratumMeasure μ L b m) =
      (L ^ m / (Nat.factorial m : ℝ)) *
        ∫ x, pairProd b x * f x ∂(Measure.pi fun _ : Fin m => μ) := by
  rw [prodStratumMeasure, integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_const_mul]
    congr 1; ext x
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pairProd_nonneg hb0 x)), smul_eq_mul]
    ring
  · exact (measurable_const.mul (measurable_pairProd hb_meas m)).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma prodStratumMeasure_univ_zero {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} (hb_meas : Measurable b) (hb0 : ∀ t, 0 ≤ b t) :
    (prodStratumMeasure μ L b 0 Set.univ).toReal = 1 := by
  have h1 : (prodStratumMeasure μ L b 0 Set.univ).toReal =
      ∫ _ : Fin 0 → Sphere n, (1 : ℝ) ∂(prodStratumMeasure μ L b 0) := by
    simp [Measure.real]
  rw [h1, integral_prodStratumMeasure μ hL hb_meas hb0 0 (fun _ => 1)]
  simp [pairProd]

lemma prodStratumMeasure_univ_one {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} (hb_meas : Measurable b) (hb0 : ∀ t, 0 ≤ b t) :
    (prodStratumMeasure μ L b 1 Set.univ).toReal = L := by
  have h1 : (prodStratumMeasure μ L b 1 Set.univ).toReal =
      ∫ _ : Fin 1 → Sphere n, (1 : ℝ) ∂(prodStratumMeasure μ L b 1) := by
    simp [Measure.real]
  rw [h1, integral_prodStratumMeasure μ hL hb_meas hb0 1 (fun _ => 1)]
  have hpp : ∀ x : Fin 1 → Sphere n, pairProd b x = 1 := fun x => by
    unfold pairProd
    refine Finset.prod_eq_one fun i _ => ?_
    have hempty : Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := by
      ext j; fin_cases i; fin_cases j; simp
    rw [hempty, Finset.prod_empty]
  simp [hpp]

lemma prodStratumMeasure_univ_two {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} (hb_meas : Measurable b) (hb0 : ∀ t, 0 ≤ b t)
    (hb_int1 : ∫ t, b t ∂ν = 1) :
    (prodStratumMeasure μ L b 2 Set.univ).toReal = L ^ 2 / 2 := by
  have h1 : (prodStratumMeasure μ L b 2 Set.univ).toReal =
      ∫ _ : Fin 2 → Sphere n, (1 : ℝ) ∂(prodStratumMeasure μ L b 2) := by
    simp [Measure.real]
  rw [h1, integral_prodStratumMeasure μ hL hb_meas hb0 2 (fun _ => 1)]
  have hpp : ∀ x : Fin 2 → Sphere n, pairProd b x = b (sphereDot (x 0) (x 1)) := fun x => by
    unfold pairProd
    rw [Fin.prod_univ_two]
    have h0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
    have h1' : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
    rw [h0, h1', Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp_rw [hpp, mul_one]
  have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have heq : ∫ x : Fin 2 → Sphere n, b (sphereDot (x 0) (x 1)) ∂(Measure.pi fun _ : Fin 2 => μ) =
      ∫ p : Sphere n × Sphere n, b (sphereDot p.1 p.2) ∂(μ.prod μ) :=
    hmp.integral_comp (MeasurableEquiv.piFinTwo _).measurableEmbedding (fun p => b (sphereDot p.1 p.2))
  rw [heq, ← integral_map continuous_sphereDot.measurable.aemeasurable hb_meas.aestronglyMeasurable,
    hlaw, hb_int1, mul_one]
  norm_num

/-! ### Part 2: Bekker–de Oliveira Filho (`BO`) and de Laat et al. (`dL`) programs -/

/-- Auxiliary globally continuous, globally permutation-invariant kernel (no PSD requirement),
used internally via Tietze extension for the linear Fubini disintegration `bo_product_anchored_eq`. -/
private structure GlobalBOKernel (n k : ℕ) where
  val : ∀ q : Fin (k - 1), (Fin q.1 → Sphere n) → Slot n × Slot n → ℝ
  continuous : ∀ q, Continuous (fun p : (Fin q.1 → Sphere n) × (Slot n × Slot n) =>
    val q p.1 p.2)
  perm_inv : ∀ q (σ : Equiv.Perm (Fin q.1)) Q uv, val q (Q ∘ σ) uv = val q Q uv

private noncomputable def unionSumBOAtGlobal {n : ℕ} (k : ℕ) (H : GlobalBOKernel n k)
    (q : Fin (k - 1)) (m : ℕ) (x : Fin m → Sphere n) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = q.1),
    ∑ u : IdxSlot m, ∑ v : IdxSlot m,
      if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
        if hcard : A.card = q.1 then
          H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
        else 0
      else 0

private noncomputable def unionSumBOGlobal {n : ℕ} (k : ℕ) (H : GlobalBOKernel n k) (m : ℕ)
    (x : Fin m → Sphere n) : ℝ :=
  ∑ q : Fin (k - 1), unionSumBOAtGlobal k H q m x

private lemma continuous_unionSumBOAtGlobal {n : ℕ} (k : ℕ) (H : GlobalBOKernel n k)
    (q : Fin (k - 1)) (m : ℕ) :
    Continuous (unionSumBOAtGlobal k H q m) := by
  unfold unionSumBOAtGlobal
  refine continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun v _ => ?_
  split_ifs with h1 hcard
  · have hmap : ∀ w : IdxSlot m, Continuous (fun x : Fin m → Sphere n => Sum.map id x w) := fun w => by
      cases w with
      | inl _ => exact continuous_const
      | inr i => exact continuous_inr.comp (continuous_apply i)
    have hpi : Continuous (fun x : Fin m → Sphere n => fun r => x (A.orderEmbOfFin hcard r)) :=
      continuous_pi fun r => continuous_apply _
    exact (H.continuous q).comp (hpi.prodMk ((hmap u).prodMk (hmap v)))
  · exact continuous_const
  · exact continuous_const

/-- The Bekker–de Oliveira Filho test cone [BO, §3, p. 3]. At each independent anchor,
continuity, permutation invariance and positivity use **all** slots, including
those incompatible with that anchor. Anchors are ordered representatives. -/
structure BOKernel (n : ℕ) (s : ℝ) (k : ℕ) where
  val : ∀ q : Fin (k - 1), (Fin q.1 → Sphere n) → Slot n × Slot n → ℝ
  continuousOn : ∀ q, ContinuousOn
    (fun p : (Fin q.1 → Sphere n) × (Slot n × Slot n) => val q p.1 p.2)
    (IndepTupleSet n s q.1 ×ˢ Set.univ)
  perm_inv : ∀ q (σ : Equiv.Perm (Fin q.1)) (Q : Fin q.1 → Sphere n),
    Q ∈ IndepTupleSet n s q.1 →
    ∀ u v,
      val q (Q ∘ σ) (u, v) = val q Q (u, v)
  psd : ∀ q (Q : Fin q.1 → Sphere n), Q ∈ IndepTupleSet n s q.1 →
    IsPSDKernelOn (val q Q) Set.univ

/-- Auxiliary larger cone: only slots compatible with the anchor are tested. -/
structure LocalBOKernel (n : ℕ) (s : ℝ) (k : ℕ) where
  val : ∀ q : Fin (k - 1), (Fin q.1 → Sphere n) → Slot n × Slot n → ℝ
  continuousOn : ∀ q, ContinuousOn
    (fun p : (Fin q.1 → Sphere n) × (Slot n × Slot n) => val q p.1 p.2)
    (BOKernelDomain n s q.1)
  perm_inv : ∀ q (σ : Equiv.Perm (Fin q.1)) (Q : Fin q.1 → Sphere n),
    Q ∈ IndepTupleSet n s q.1 →
    ∀ u ∈ AdmissibleBOSlots n s Q, ∀ v ∈ AdmissibleBOSlots n s Q,
      val q (Q ∘ σ) (u, v) = val q Q (u, v)
  psd : ∀ q (Q : Fin q.1 → Sphere n), Q ∈ IndepTupleSet n s q.1 →
    IsPSDKernelOn (val q Q) (AdmissibleBOSlots n s Q)

/-- Restrict a literature test to the compatible slots without changing its values. -/
def BOKernel.restrict {n k : ℕ} {s : ℝ} (H : BOKernel n s k) : LocalBOKernel n s k where
  val := H.val
  continuousOn := fun q => (H.continuousOn q).mono fun _ hp => ⟨hp.1, Set.mem_univ _⟩
  perm_inv := fun q σ Q hQ u _ v _ => H.perm_inv q σ Q hQ u v
  psd := fun q Q hQ =>
    ⟨fun u _ v _ => (H.psd q Q hQ).1 u (Set.mem_univ _) v (Set.mem_univ _),
     fun m x c _ => (H.psd q Q hQ).2 m x c fun _ => Set.mem_univ _⟩

/-- Every `LocalBOKernel n s k` extends (via Tietze extension on the compact domain `BOKernelDomain`
followed by permutation averaging) to a globally continuous, globally permutation-invariant
`GlobalBOKernel n k` that agrees with `H` on all independent anchors and admissible slots. -/
private lemma LocalBOKernel.exists_global_ext {n : ℕ} {s : ℝ} {k : ℕ} (H : LocalBOKernel n s k) :
    ∃ G : GlobalBOKernel n k, ∀ q (Q : Fin q.1 → Sphere n), Q ∈ IndepTupleSet n s q.1 →
      ∀ u ∈ AdmissibleBOSlots n s Q, ∀ v ∈ AdmissibleBOSlots n s Q,
        G.val q Q (u, v) = H.val q Q (u, v) := by
  have hex : ∀ q : Fin (k - 1),
      ∃ g : C((Fin q.1 → Sphere n) × (Slot n × Slot n), ℝ),
        ∀ p ∈ BOKernelDomain n s q.1, g p = H.val q p.1 p.2 := by
    intro q
    let f_sub : C(BOKernelDomain n s q.1, ℝ) :=
      ⟨fun p => H.val q p.1.1 p.1.2, (H.continuousOn q).domRestrict⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isClosed_boKernelDomain n s q.1) f_sub
    refine ⟨g, fun p hp => ?_⟩
    exact congrArg (fun φ => φ ⟨p, hp⟩) hg
  choose g hg using hex
  let cardPerm : ∀ q : Fin (k - 1), ℝ := fun q => (Fintype.card (Equiv.Perm (Fin q.1)) : ℝ)
  have hcard_pos : ∀ q : Fin (k - 1), 0 < cardPerm q := fun q => by
    dsimp [cardPerm]
    exact Nat.cast_pos.mpr Fintype.card_pos
  let G : GlobalBOKernel n k :=
    { val := fun q Q uv => (cardPerm q)⁻¹ * ∑ σ : Equiv.Perm (Fin q.1), g q (Q ∘ σ, uv)
      continuous := fun q => by
        refine continuous_const.mul (continuous_finsetSum _ fun σ _ => ?_)
        have hperm : Continuous (fun Q : Fin q.1 → Sphere n => Q ∘ σ) :=
          continuous_pi fun r => continuous_apply (σ r)
        exact (g q).continuous.comp ((hperm.comp continuous_fst).prodMk continuous_snd)
      perm_inv := fun q τ Q uv => by
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
        rfl }
  refine ⟨G, fun q Q hQ u hu v hv => ?_⟩
  dsimp only [G]
  have hterm : ∀ σ : Equiv.Perm (Fin q.1), g q (Q ∘ σ, (u, v)) = H.val q Q (u, v) := fun σ => by
    have hmem : (Q ∘ σ, (u, v)) ∈ BOKernelDomain n s q.1 :=
      ⟨indepTupleSet_comp_perm hQ σ,
       (admissibleBOSlots_comp_perm σ).mpr hu,
       (admissibleBOSlots_comp_perm σ).mpr hv⟩
    rw [hg q _ hmem, H.perm_inv q σ Q hQ u hu v hv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [cardPerm]
  field_simp [(hcard_pos q).ne']

/-- The `q`-anchor component of Bekker–de Oliveira Filho's union-sum operator `(B_k H)(S)`. -/
noncomputable def unionSumBOAt {n : ℕ} {s : ℝ} (k : ℕ) (H : LocalBOKernel n s k) (q : Fin (k - 1)) (m : ℕ)
    (x : Fin m → Sphere n) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = q.1),
    ∑ u : IdxSlot m, ∑ v : IdxSlot m,
      if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
        if hcard : A.card = q.1 then
          H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
        else 0
      else 0

/-- The union-sum operator `(B_k H)(S)` of Bekker–de Oliveira Filho [BO, §3, after (1)]
evaluated on an ordered `m`-tuple `x : Fin m → Sphere n`. -/
noncomputable def unionSumBO {n : ℕ} {s : ℝ} (k : ℕ) (H : LocalBOKernel n s k) (m : ℕ)
    (x : Fin m → Sphere n) : ℝ :=
  ∑ q : Fin (k - 1), unionSumBOAt k H q m x

/-- Feasibility in Bekker–de Oliveira Filho's `k`-point program [BO, §3, after (1)]. -/
def BOFeasible (n : ℕ) (s : ℝ) (k : ℕ) (Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)) : Prop :=
  (∀ m, IsFiniteMeasure (Λ m)) ∧
  (∀ m, Λ m (IndepTupleSet n s m.1)ᶜ = 0) ∧
  (Λ ⟨0, Nat.zero_lt_succ k⟩ Set.univ).toReal = 1 ∧
  ∀ H : BOKernel n s k, 0 ≤ ∑ m : Fin (k + 1), ∫ x, unionSumBO k H.restrict m.1 x ∂(Λ m)

/-- The Bekker–de Oliveira Filho `k`-point bound `Δ_k` on `S^{n-1}` at threshold `s`. -/
noncomputable def boVal (n : ℕ) (s : ℝ) (k : ℕ) (hk : 2 ≤ k) : ℝ :=
  sSup { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal }

/-- The de Laat et al. test cone [dL, §2, p. 4]. At each independent anchor,
continuity, permutation invariance and positivity use **all** slots, including
those incompatible with that anchor. Anchors are ordered representatives. -/
structure DLKernel (n : ℕ) (s : ℝ) (k : ℕ) where
  val : ∀ q : Fin (k - 1), (Fin q.1 → Sphere n) → Sphere n × Sphere n → ℝ
  continuousOn : ∀ q, ContinuousOn
    (fun p : (Fin q.1 → Sphere n) × (Sphere n × Sphere n) => val q p.1 p.2)
    (IndepTupleSet n s q.1 ×ˢ Set.univ)
  perm_inv : ∀ q (σ : Equiv.Perm (Fin q.1)) (Q : Fin q.1 → Sphere n),
    Q ∈ IndepTupleSet n s q.1 →
    ∀ u v,
      val q (Q ∘ σ) (u, v) = val q Q (u, v)
  psd : ∀ q (Q : Fin q.1 → Sphere n), Q ∈ IndepTupleSet n s q.1 →
    IsPSDKernelOn (val q Q) Set.univ

/-- Auxiliary larger cone: only slots compatible with the anchor are tested. -/
structure LocalDLKernel (n : ℕ) (s : ℝ) (k : ℕ) where
  val : ∀ q : Fin (k - 1), (Fin q.1 → Sphere n) → Sphere n × Sphere n → ℝ
  continuousOn : ∀ q, ContinuousOn
    (fun p : (Fin q.1 → Sphere n) × (Sphere n × Sphere n) => val q p.1 p.2)
    (DLKernelDomain n s q.1)
  perm_inv : ∀ q (σ : Equiv.Perm (Fin q.1)) (Q : Fin q.1 → Sphere n),
    Q ∈ IndepTupleSet n s q.1 →
    ∀ u ∈ AdmissibleDLSlots n s Q, ∀ v ∈ AdmissibleDLSlots n s Q,
      val q (Q ∘ σ) (u, v) = val q Q (u, v)
  psd : ∀ q (Q : Fin q.1 → Sphere n), Q ∈ IndepTupleSet n s q.1 →
    IsPSDKernelOn (val q Q) (AdmissibleDLSlots n s Q)

/-- Restrict a literature test to the compatible slots without changing its values. -/
def DLKernel.restrict {n k : ℕ} {s : ℝ} (H : DLKernel n s k) : LocalDLKernel n s k where
  val := H.val
  continuousOn := fun q => (H.continuousOn q).mono fun _ hp => ⟨hp.1, Set.mem_univ _⟩
  perm_inv := fun q σ Q hQ u _ v _ => H.perm_inv q σ Q hQ u v
  psd := fun q Q hQ =>
    ⟨fun u _ v _ => (H.psd q Q hQ).1 u (Set.mem_univ _) v (Set.mem_univ _),
     fun m x c _ => (H.psd q Q hQ).2 m x c fun _ => Set.mem_univ _⟩

/-- Extending a `DLKernel n s k` by zero on empty slots yields a valid `BOKernel n s k`. -/
def DLKernel.toBO {n : ℕ} {s : ℝ} {k : ℕ} (H : DLKernel n s k) : BOKernel n s k where
  val := fun q Q uv => match uv with
    | (Sum.inr x, Sum.inr y) => H.val q Q (x, y)
    | _ => 0
  continuousOn := fun q => by
    -- Only extend in the anchor coordinate. Positivity below uses H directly.
    let D := IndepTupleSet n s q.1 ×ˢ (Set.univ : Set (Sphere n × Sphere n))
    let f_sub : C(D, ℝ) :=
      ⟨fun p => H.val q p.1.1 p.1.2, (H.continuousOn q).domRestrict⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
      ((isClosed_indepTupleSet n s q.1).prod isClosed_univ) f_sub
    have hg_ext : Continuous (fun p : (Fin q.1 → Sphere n) × (Slot n × Slot n) =>
        match p.2 with
        | (Sum.inr x, Sum.inr y) => g (p.1, (x, y))
        | _ => 0) :=
      (continuous_slot_extend (f := fun Q xy => g (Q, xy)) g.continuous 0).congr fun ⟨_, u, v⟩ => by
        cases u <;> cases v <;> rfl
    refine hg_ext.continuousOn.congr fun p hp => ?_
    rcases p with ⟨Q, u, v⟩
    cases u with
    | inl _ => rfl
    | inr x =>
      cases v with
      | inl _ => rfl
      | inr y =>
        have hmem : (Q, (x, y)) ∈ D := ⟨hp.1, Set.mem_univ _⟩
        exact (congrArg (fun φ => φ ⟨(Q, (x, y)), hmem⟩) hg).symm
  perm_inv := fun q σ Q hQ u v => by
    cases u with
    | inl _ => rfl
    | inr x =>
      cases v with
      | inl _ => rfl
      | inr y => exact H.perm_inv q σ Q hQ x y
  psd := fun q Q hQ => by
    refine ⟨fun u hu v hv => ?_, fun r x c hx => ?_⟩
    · cases u with
      | inl _ => cases v <;> rfl
      | inr a =>
        cases v with
        | inl _ => rfl
        | inr b => exact (H.psd q Q hQ).1 a (Set.mem_univ _) b (Set.mem_univ _)
    · by_cases hr : r = 0
      · subst hr; simp
      · by_cases hne : ∃ i : Fin r, ∃ a : Sphere n, x i = Sum.inr a
        · obtain ⟨i₀, a₀, hi₀⟩ := hne
          have hsum_eq : (∑ i : Fin r, ∑ j : Fin r, c i * c j *
              match (x i, x j) with | (Sum.inr a, Sum.inr b) => H.val q Q (a, b) | _ => 0) =
              ∑ i : Fin r, ∑ j : Fin r,
                (match x i with | Sum.inr _ => c i | Sum.inl _ => 0) *
                (match x j with | Sum.inr _ => c j | Sum.inl _ => 0) *
                H.val q Q (Sum.elim (fun _ => a₀) id (x i), Sum.elim (fun _ => a₀) id (x j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            cases hxi : x i <;> cases hxj : x j <;> simp
          rw [hsum_eq]
          exact (H.psd q Q hQ).2 r _ _ fun _ => Set.mem_univ _
        · push Not at hne
          have hzero : ∀ i j : Fin r,
              (match (x i, x j) with | (Sum.inr a, Sum.inr b) => H.val q Q (a, b) | _ => 0) = 0 := by
            intro i j; cases hxi : x i with
            | inl _ => rfl
            | inr a => exact absurd hxi (hne i a)
          simp [hzero]

/-- The union-sum operator `(B_k H)(S)` of de Laat et al. [dL, §2 eq. (2)] with singleton slots. -/
noncomputable def unionSumDL {n : ℕ} {s : ℝ} (k : ℕ) (H : LocalDLKernel n s k) (m : ℕ)
    (x : Fin m → Sphere n) : ℝ :=
  ∑ q : Fin (k - 1),
    ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = q.1),
      ∑ u : Fin m, ∑ v : Fin m,
        if A ∪ ({u} : Finset (Fin m)) ∪ ({v} : Finset (Fin m)) = Finset.univ then
          if hcard : A.card = q.1 then
            H.val q (fun r => x (A.orderEmbOfFin hcard r)) (x u, x v)
          else 0
        else 0

/-- Primal feasibility in de Laat et al.'s `k`-point program [dL, §2 eq. (3)] (nonempty sets). -/
def DLPrimalFeasible (n : ℕ) (s : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)) : Prop :=
  (∀ m, IsFiniteMeasure (Λ m)) ∧
  (∀ m, Λ m (IndepTupleSet n s m.1)ᶜ = 0) ∧
  (Λ ⟨0, by omega⟩ = 0) ∧
  (Λ ⟨1, by omega⟩ Set.univ).toReal = 1 ∧
  ∀ H : DLKernel n s k,
    0 ≤ ∑ m : Fin (k + 1), if 1 ≤ m.1 then ∫ x, unionSumDL k H.restrict m.1 x ∂(Λ m) else 0

/-- Primal supremum (3) of de Laat et al. [dL, §2]. -/
noncomputable def dlPrimalVal (n : ℕ) (s : ℝ) (k : ℕ) (hk : 2 ≤ k) : ℝ :=
  sSup { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
    v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal }

/-- Dual feasibility in de Laat et al.'s `k`-point program [dL, §2 eq. (4)]. -/
def DLDualFeasible (n : ℕ) (s : ℝ) (k : ℕ) (c : ℝ) (H : DLKernel n s k) : Prop :=
  ∀ m : Fin (k + 1), 1 ≤ m.1 → ∀ x ∈ IndepTupleSet n s m.1,
    unionSumDL k H.restrict m.1 x ≤ if m.1 = 1 then c else if m.1 = 2 then -2 else 0

/-- Dual infimum (4) of de Laat et al. [dL, §2]. -/
noncomputable def dlDualVal (n : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ c H, DLDualFeasible n s k c H ∧ v = 1 + c }

/-! ### Comparison with the larger cone on compatible slots -/

def LocalBOFeasible (n : ℕ) (s : ℝ) (k : ℕ) (Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)) : Prop :=
  (∀ m, IsFiniteMeasure (Λ m)) ∧
  (∀ m, Λ m (IndepTupleSet n s m.1)ᶜ = 0) ∧
  (Λ ⟨0, Nat.zero_lt_succ k⟩ Set.univ).toReal = 1 ∧
  ∀ H : LocalBOKernel n s k, 0 ≤ ∑ m : Fin (k + 1), ∫ x, unionSumBO k H m.1 x ∂(Λ m)

def LocalDLPrimalFeasible (n : ℕ) (s : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)) : Prop :=
  (∀ m, IsFiniteMeasure (Λ m)) ∧
  (∀ m, Λ m (IndepTupleSet n s m.1)ᶜ = 0) ∧
  (Λ ⟨0, by omega⟩ = 0) ∧
  (Λ ⟨1, by omega⟩ Set.univ).toReal = 1 ∧
  ∀ H : LocalDLKernel n s k,
    0 ≤ ∑ m : Fin (k + 1), if 1 ≤ m.1 then ∫ x, unionSumDL k H m.1 x ∂(Λ m) else 0

def LocalDLDualFeasible (n : ℕ) (s : ℝ) (k : ℕ) (c : ℝ) (H : LocalDLKernel n s k) : Prop :=
  ∀ m : Fin (k + 1), 1 ≤ m.1 → ∀ x ∈ IndepTupleSet n s m.1,
    unionSumDL k H m.1 x ≤ if m.1 = 1 then c else if m.1 = 2 then -2 else 0


/-- More tests constrain a primal measure more strongly. The restriction map
keeps the union sum definitionally unchanged, even before integration. -/
theorem LocalBOFeasible.toBO {n k : ℕ} {s : ℝ} {Λ}
    (h : LocalBOFeasible n s k Λ) : BOFeasible n s k Λ :=
  ⟨h.1, h.2.1, h.2.2.1, fun H => h.2.2.2 H.restrict⟩

theorem LocalDLPrimalFeasible.toDL {n k : ℕ} {s : ℝ} {hk : 2 ≤ k} {Λ}
    (h : LocalDLPrimalFeasible n s k hk Λ) : DLPrimalFeasible n s k hk Λ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun H => h.2.2.2.2 H.restrict⟩

/-- More tests supply more dual witnesses, with exactly the same objective. -/
theorem DLDualFeasible.toLocal {n k : ℕ} {s c : ℝ} {H : DLKernel n s k}
    (h : DLDualFeasible n s k c H) : LocalDLDualFeasible n s k c H.restrict := h

theorem local_boVal_le {n k : ℕ} {s : ℝ} (hk : 2 ≤ k)
    (hb : BddAbove { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal })
    (hne : ({ v : ℝ | ∃ Λ, LocalBOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal }).Nonempty) :
    sSup { v : ℝ | ∃ Λ, LocalBOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal } ≤ boVal n s k hk := by
  apply csSup_le_csSup hb hne
  intro v
  exact fun ⟨Λ, h, hv⟩ => ⟨Λ, h.toBO, hv⟩

theorem local_dlPrimalVal_le {n k : ℕ} {s : ℝ} (hk : 2 ≤ k)
    (hb : BddAbove { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
    v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal })
    (hne : ({ v : ℝ | ∃ Λ, LocalDLPrimalFeasible n s k hk Λ ∧
    v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal }).Nonempty) :
    sSup { v : ℝ | ∃ Λ, LocalDLPrimalFeasible n s k hk Λ ∧
    v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal } ≤ dlPrimalVal n s k hk := by
  apply csSup_le_csSup hb hne
  intro v
  exact fun ⟨Λ, h, hv⟩ => ⟨Λ, h.toDL, hv⟩

theorem local_dlDualVal_le {n k : ℕ} {s : ℝ}
    (hb : BddBelow { v : ℝ | ∃ c H, LocalDLDualFeasible n s k c H ∧ v = 1 + c })
    (hne : ({ v : ℝ | ∃ c H, DLDualFeasible n s k c H ∧ v = 1 + c }).Nonempty) :
    sInf { v : ℝ | ∃ c H, LocalDLDualFeasible n s k c H ∧ v = 1 + c } ≤ dlDualVal n s k := by
  apply csInf_le_csInf hb hne
  intro v
  exact fun ⟨c, H, h, hv⟩ => ⟨c, H.restrict, h.toLocal, hv⟩

/-- Restriction preserves both primal tests and the dual cost (Lemma 4).
All summands are evaluated at slots contained in the independent union. -/
theorem slot_restriction {n k : ℕ} {s : ℝ} (hk : 2 ≤ k) :
    (∀ Λ, LocalBOFeasible n s k Λ → BOFeasible n s k Λ) ∧
    (∀ Λ, LocalDLPrimalFeasible n s k hk Λ → DLPrimalFeasible n s k hk Λ) ∧
    (∀ c (H : DLKernel n s k), DLDualFeasible n s k c H →
      LocalDLDualFeasible n s k c H.restrict) :=
  ⟨fun _ h => h.toBO, fun _ h => h.toDL, fun _ _ h => h.toLocal⟩

/-! ### Part 3: Anchored quadratic form and positivity for continuous PSD kernels -/

/-- The anchored four-term bilinear functional (Section 3, eq. (5)) at anchor `Q : Fin q → Sphere n`
acting on a kernel `K_mat : Slot n × Slot n → ℝ`. -/
noncomputable def anchoredFunctional {n q : ℕ} (μ : Measure (Sphere n)) (L : ℝ) (b : ℝ → ℝ)
    (Q : Fin q → Sphere n) (K_mat : Slot n × Slot n → ℝ) : ℝ :=
  let w : Sphere n → ℝ := fun x => ∏ r : Fin q, b (sphereDot (Q r) x)
  (∑ u : IdxSlot q, ∑ v : IdxSlot q, K_mat (Sum.map id Q u, Sum.map id Q v))
  + L * (∫ x, w x * (∑ v : IdxSlot q, K_mat (Sum.inr x, Sum.map id Q v)) ∂μ)
  + L * (∫ x, w x * (∑ u : IdxSlot q, K_mat (Sum.map id Q u, Sum.inr x)) ∂μ)
  + L * (∫ x, w x * K_mat (Sum.inr x, Sum.inr x) ∂μ)
  + L ^ 2 * (∫ x, ∫ y, w x * w y * b (sphereDot x y) * K_mat (Sum.inr x, Sum.inr y) ∂μ ∂μ)

/-- Rank-one positivity of `anchoredFunctional`, directly invoking `ProductWitness.anchored`
and `ProductWitness.spectral` from `Product.lean`. -/
theorem anchored_rank_one_nonneg {n q : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hsmall : L * ρ * C ^ q ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ)
    (Q : Fin q → Sphere n) (f : Slot n → ℝ)
    (hf_meas : Measurable (fun x : Sphere n => f (Sum.inr x)))
    (hf_bd : ∃ Bf, ∀ x : Sphere n, |f (Sum.inr x)| ≤ Bf) :
    0 ≤ anchoredFunctional μ L b Q (fun p => f p.1 * f p.2) := by
  let w : Sphere n → ℝ := fun x => ∏ r : Fin q, b (sphereDot (Q r) x)
  let g : Sphere n → ℝ := fun x => f (Sum.inr x)
  let a : ℝ := ∑ u : IdxSlot q, f (Sum.map id Q u)
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ C ^ q := fun x => by
    refine ⟨Finset.prod_nonneg fun r _ => (hb_bounds _).1, ?_⟩
    calc ∏ r : Fin q, b (sphereDot (Q r) x)
        ≤ ∏ _r : Fin q, C := Finset.prod_le_prod₀ (fun r _ => (hb_bounds _).1) (fun r _ => (hb_bounds _).2)
      _ = C ^ q := by simp
  have hw_meas : Measurable w :=
    Finset.measurable_prod _ fun r _ =>
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
  obtain ⟨Bf, hBf⟩ := hf_bd
  set B := max Bf 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hwf2_int : Integrable (fun x => w x * (g x) ^ 2) μ := by
    refine Integrable.of_bound (hw_meas.mul (hf_meas.pow_const 2)).aestronglyMeasurable
      (C ^ q * B ^ 2) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1, abs_of_nonneg (sq_nonneg _),
        ← sq_abs]
      exact mul_le_mul (hw_bounds x).2
        (sq_le_sq' (by linarith [abs_nonneg (g x)]) ((hBf x).trans (le_max_left _ _)))
        (sq_nonneg _) (pow_nonneg hC q)
  have hwg2_int : Integrable (fun x => (w x * g x) ^ 2) μ := by
    refine Integrable.of_bound ((hw_meas.mul hf_meas).pow_const 2).aestronglyMeasurable
      ((C ^ q * B) ^ 2) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul,
        abs_of_nonneg (hw_bounds x).1]
      have h1 : w x * |g x| ≤ C ^ q * B :=
        mul_le_mul (hw_bounds x).2 ((hBf x).trans (le_max_left _ _)) (abs_nonneg _) (pow_nonneg hC q)
      exact sq_le_sq' (by linarith [mul_nonneg (hw_bounds x).1 (abs_nonneg (g x))]) h1
  have hu_mem : MemLp (fun x => w x * g x) 2 μ := by
    refine MemLp.of_bound (hw_meas.mul hf_meas).aestronglyMeasurable (C ^ q * B) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
      exact mul_le_mul (hw_bounds x).2 ((hBf x).trans (le_max_left _ _)) (abs_nonneg _) (pow_nonneg hC q)
  let u : Lp ℝ 2 μ := hu_mem.toLp (fun x => w x * g x)
  set T := kernelOp μ hlaw b hb_meas hb_bd
  set J := constProj μ hlaw
  have hsp := ProductWitness.spectral T J hspec u u
  have hinner_T : ⟪u, T u⟫ = ∫ x, ∫ y, w x * w y * b (sphereDot x y) * (g x * g y) ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp, kernelOp_apply_ae μ hlaw b hb_meas hb_bd u] with x hux hTx
    rw [hux, hTx, real_inner_eq_re_inner, RCLike.re_to_real]
    change (kernelFun μ b (u : Sphere n → ℝ) x) * (w x * g x) = _
    unfold kernelFun
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp] with y huy
    rw [huy]; ring
  have hinner_J : ⟪u, J u⟫ = (∫ x, w x * g x ∂μ) ^ 2 := by
    rw [L2.inner_def]
    have hconst : ∀ x, kernelFun μ (fun _ => 1) (u : Sphere n → ℝ) x = ∫ y, w y * g y ∂μ := fun x => by
      unfold kernelFun
      simp only [one_mul]
      exact integral_congr_ae hu_mem.coeFn_toLp
    have h1 : ∫ x, ⟪(u : Sphere n → ℝ) x, (J u : Sphere n → ℝ) x⟫ ∂μ =
        ∫ x, (∫ y, w y * g y ∂μ) * (w x * g x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp,
        kernelOp_apply_ae μ hlaw (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩ u] with x hux hJx
      change ⟪(u : Sphere n → ℝ) x, (kernelOp μ hlaw (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩ u : Sphere n → ℝ) x⟫ = _
      rw [hux, hJx, hconst x, real_inner_eq_re_inner, RCLike.re_to_real]
      rfl
    rw [h1, integral_const_mul, sq]
  have hnorm_u : ‖u‖ * ‖u‖ = ∫ x, (w x * g x) ^ 2 ∂μ := by
    rw [← sq, lp_norm_sq_eq_integral u]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp] with x hux
    rw [hux]
  have hpair : (∫ x, w x * g x ∂μ) ^ 2 - ρ * (∫ x, (w x * g x) ^ 2 ∂μ) ≤
      ∫ x, ∫ y, w x * w y * b (sphereDot x y) * (g x * g y) ∂μ ∂μ := by
    rw [hinner_T, hinner_J, mul_assoc, hnorm_u] at hsp
    linarith [(abs_le.mp hsp).1]
  have hanch := ProductWitness.anchored w g L ρ (C ^ q) a
    (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (g x * g y) ∂μ ∂μ)
    hw_bounds hL hρ hsmall hwf2_int hwg2_int hpair
  have heq : anchoredFunctional μ L b Q (fun p => f p.1 * f p.2) =
      a ^ 2 + 2 * a * L * (∫ x, w x * g x ∂μ) + L * (∫ x, w x * (g x) ^ 2 ∂μ) +
        L ^ 2 * (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (g x * g y) ∂μ ∂μ) := by
    unfold anchoredFunctional
    have ht1 : (∑ u : IdxSlot q, ∑ v : IdxSlot q, f (Sum.map id Q u) * f (Sum.map id Q v)) = a ^ 2 := by
      dsimp only [a]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have ht2 : ∫ x, w x * (∑ v : IdxSlot q, g x * f (Sum.map id Q v)) ∂μ = a * ∫ x, w x * g x ∂μ := by
      have : (fun x => w x * (∑ v : IdxSlot q, g x * f (Sum.map id Q v))) =
          fun x => a * (w x * g x) := by
        ext x; simp only [a, ← Finset.mul_sum]; ring
      rw [this, integral_const_mul]
    have ht3 : ∫ x, w x * (∑ u : IdxSlot q, f (Sum.map id Q u) * g x) ∂μ = a * ∫ x, w x * g x ∂μ := by
      have : (fun x => w x * (∑ u : IdxSlot q, f (Sum.map id Q u) * g x)) =
          fun x => a * (w x * g x) := by
        ext x; simp only [a, ← Finset.sum_mul]; ring
      rw [this, integral_const_mul]
    have ht4 : ∫ x, w x * (g x * g x) ∂μ = ∫ x, w x * (g x) ^ 2 ∂μ := by
      congr 1; ext x; rw [sq]
    dsimp only
    rw [ht1, ht2, ht3, ht4]
    ring
  rw [heq]; exact hanch

/-- Positivity of `anchoredFunctional` for EVERY continuous PSD kernel `K_mat` on `Slot n`
(Section 3, lines 222–232), via `psd_functional_nonneg_of_rank_one`. -/
theorem anchored_psd_nonneg {n q : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hsmall : L * ρ * C ^ q ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ)
    (Q : Fin q → Sphere n)
    {K_mat : Slot n × Slot n → ℝ}
    (hK_cont : Continuous K_mat) (hK_psd : IsPSDKernel K_mat) :
    0 ≤ anchoredFunctional μ L b Q K_mat := by
  let w : Sphere n → ℝ := fun x => ∏ r : Fin q, b (sphereDot (Q r) x)
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ C ^ q := fun x =>
    ⟨Finset.prod_nonneg fun _ _ => (hb_bounds _).1,
     (Finset.prod_le_prod₀ (fun _ _ => (hb_bounds _).1) (fun _ _ => (hb_bounds _).2)).trans (by simp)⟩
  have hw_meas : Measurable w :=
    Finset.measurable_prod _ fun r _ =>
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
  have hcard_slot : (Fintype.card (IdxSlot q) : ℝ) = (q + 1 : ℝ) := by
    simp [IdxSlot, add_comm]
  set M_mass : ℝ := ((q + 1 : ℝ) ^ 2) + 2 * L * C ^ q * (q + 1 : ℝ) + L * C ^ q +
    L ^ 2 * C ^ (2 * q + 1)
  have hM_nn : 0 ≤ M_mass := by positivity
  have hint_cont : ∀ (F : Slot n × Slot n → ℝ), Continuous F →
      Integrable (fun x => w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) μ ∧
      Integrable (fun x => w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) μ ∧
      Integrable (fun x => w x * F (Sum.inr x, Sum.inr x)) μ ∧
      Integrable (fun p : Sphere n × Sphere n =>
        w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2)) (μ.prod μ) := by
    intro F hF
    obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    set B := max BF 0
    have hFB : ∀ p, |F p| ≤ B := fun p =>
      (show |F p| ≤ BF by simpa [Real.norm_eq_abs] using hBF p (Set.mem_univ p)).trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Integrable.of_bound (hw_meas.mul (Finset.measurable_sum _ fun v _ =>
        (hF.comp (continuous_inr.prodMk continuous_const)).measurable)).aestronglyMeasurable
        (C ^ q * ((q + 1 : ℝ) * B)) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        have hsum : |∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ≤ (q + 1 : ℝ) * B := by
          calc |∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)|
              ≤ ∑ v : IdxSlot q, |F (Sum.inr x, Sum.map id Q v)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v : IdxSlot q, B := Finset.sum_le_sum fun _ _ => hFB _
            _ = (q + 1 : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]
        exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound (hw_meas.mul (Finset.measurable_sum _ fun u _ =>
        (hF.comp (continuous_const.prodMk continuous_inr)).measurable)).aestronglyMeasurable
        (C ^ q * ((q + 1 : ℝ) * B)) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        have hsum : |∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ≤ (q + 1 : ℝ) * B := by
          calc |∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)|
              ≤ ∑ u : IdxSlot q, |F (Sum.map id Q u, Sum.inr x)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u : IdxSlot q, B := Finset.sum_le_sum fun _ _ => hFB _
            _ = (q + 1 : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]
        exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound (hw_meas.mul
        (hF.comp (continuous_inr.prodMk continuous_inr)).measurable).aestronglyMeasurable
        (C ^ q * B) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        exact mul_le_mul (hw_bounds x).2 (hFB _) (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound
        ((((hw_meas.comp measurable_fst).mul (hw_meas.comp measurable_snd)).mul
          (hb_meas.comp continuous_sphereDot.measurable)).mul
          (hF.comp ((continuous_inr.comp continuous_fst).prodMk
            (continuous_inr.comp continuous_snd))).measurable).aestronglyMeasurable
        (C ^ (2 * q + 1) * B) ?_
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_bounds p.1).1,
          abs_of_nonneg (hw_bounds p.2).1, abs_of_nonneg (hb_bounds _).1]
        have h1 : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ (2 * q + 1) := by
          have hww : w p.1 * w p.2 ≤ C ^ q * C ^ q :=
            mul_le_mul (hw_bounds p.1).2 (hw_bounds p.2).2 (hw_bounds p.2).1 (pow_nonneg hC q)
          have hwwb : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C :=
            mul_le_mul hww (hb_bounds _).2 (hb_bounds _).1 (by positivity)
          calc w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C := hwwb
            _ = C ^ (2 * q + 1) := by rw [pow_succ, ← pow_add, two_mul]
        exact mul_le_mul h1 (hFB _) (abs_nonneg _) (by positivity)
  refine psd_functional_nonneg_of_rank_one (anchoredFunctional μ L b Q) hM_nn ?_ ?_ ?_ ?_
    hK_cont hK_psd
  · intro F G hF hG
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    obtain ⟨hG1, hG2, hG3, hG4⟩ := hint_cont G hG
    unfold anchoredFunctional
    dsimp only
    have hs1 : (∑ u : IdxSlot q, ∑ v : IdxSlot q, (F (Sum.map id Q u, Sum.map id Q v) + G (Sum.map id Q u, Sum.map id Q v))) =
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)) +
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, G (Sum.map id Q u, Sum.map id Q v)) := by
      simp_rw [Finset.sum_add_distrib]
    have hs2 : ∫ x, w x * ∑ v : IdxSlot q, (F (Sum.inr x, Sum.map id Q v) + G (Sum.inr x, Sum.map id Q v)) ∂μ =
        (∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ) +
        (∫ x, w x * ∑ v : IdxSlot q, G (Sum.inr x, Sum.map id Q v) ∂μ) := by
      simp_rw [Finset.sum_add_distrib, mul_add]
      exact integral_add hF1 hG1
    have hs3 : ∫ x, w x * ∑ u : IdxSlot q, (F (Sum.map id Q u, Sum.inr x) + G (Sum.map id Q u, Sum.inr x)) ∂μ =
        (∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ) +
        (∫ x, w x * ∑ u : IdxSlot q, G (Sum.map id Q u, Sum.inr x) ∂μ) := by
      simp_rw [Finset.sum_add_distrib, mul_add]
      exact integral_add hF2 hG2
    have hs4 : ∫ x, w x * (F (Sum.inr x, Sum.inr x) + G (Sum.inr x, Sum.inr x)) ∂μ =
        (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ) + (∫ x, w x * G (Sum.inr x, Sum.inr x) ∂μ) := by
      simp_rw [mul_add]; exact integral_add hF3 hG3
    have hs5 : (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (F (Sum.inr x, Sum.inr y) + G (Sum.inr x, Sum.inr y)) ∂μ ∂μ) =
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ) +
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * G (Sum.inr x, Sum.inr y) ∂μ ∂μ) := by
      rw [← integral_prod _ hF4, ← integral_prod _ hG4, ← integral_add hF4 hG4]
      have hFG : Integrable (fun p : Sphere n × Sphere n =>
          w p.1 * w p.2 * b (sphereDot p.1 p.2) * (F (Sum.inr p.1, Sum.inr p.2) + G (Sum.inr p.1, Sum.inr p.2)))
          (μ.prod μ) :=
        (hF4.add hG4).congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
      rw [← integral_prod _ hFG]
      congr 1; ext p; ring
    rw [hs1, hs2, hs3, hs4, hs5]; ring
  · intro F G hF hG
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    obtain ⟨hG1, hG2, hG3, hG4⟩ := hint_cont G hG
    unfold anchoredFunctional
    dsimp only
    have hs1 : (∑ u : IdxSlot q, ∑ v : IdxSlot q, (F (Sum.map id Q u, Sum.map id Q v) - G (Sum.map id Q u, Sum.map id Q v))) =
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)) -
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, G (Sum.map id Q u, Sum.map id Q v)) := by
      simp_rw [Finset.sum_sub_distrib]
    have hs2 : ∫ x, w x * ∑ v : IdxSlot q, (F (Sum.inr x, Sum.map id Q v) - G (Sum.inr x, Sum.map id Q v)) ∂μ =
        (∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ) -
        (∫ x, w x * ∑ v : IdxSlot q, G (Sum.inr x, Sum.map id Q v) ∂μ) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub]
      exact integral_sub hF1 hG1
    have hs3 : ∫ x, w x * ∑ u : IdxSlot q, (F (Sum.map id Q u, Sum.inr x) - G (Sum.map id Q u, Sum.inr x)) ∂μ =
        (∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ) -
        (∫ x, w x * ∑ u : IdxSlot q, G (Sum.map id Q u, Sum.inr x) ∂μ) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub]
      exact integral_sub hF2 hG2
    have hs4 : ∫ x, w x * (F (Sum.inr x, Sum.inr x) - G (Sum.inr x, Sum.inr x)) ∂μ =
        (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ) - (∫ x, w x * G (Sum.inr x, Sum.inr x) ∂μ) := by
      simp_rw [mul_sub]; exact integral_sub hF3 hG3
    have hs5 : (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (F (Sum.inr x, Sum.inr y) - G (Sum.inr x, Sum.inr y)) ∂μ ∂μ) =
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ) -
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * G (Sum.inr x, Sum.inr y) ∂μ ∂μ) := by
      rw [← integral_prod _ hF4, ← integral_prod _ hG4, ← integral_sub hF4 hG4]
      have hFG : Integrable (fun p : Sphere n × Sphere n =>
          w p.1 * w p.2 * b (sphereDot p.1 p.2) * (F (Sum.inr p.1, Sum.inr p.2) - G (Sum.inr p.1, Sum.inr p.2)))
          (μ.prod μ) :=
        (hF4.sub hG4).congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; ring)
      rw [← integral_prod _ hFG]
      congr 1; ext p; ring
    rw [hs1, hs2, hs3, hs4, hs5]; ring
  · intro F hF CF hCF
    have hCF0 : 0 ≤ CF := (abs_nonneg (F (Sum.inl (), Sum.inl ()))).trans (hCF _)
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    unfold anchoredFunctional
    dsimp only
    have hb1 : |∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)| ≤
        ((q + 1 : ℝ) ^ 2) * CF := by
      calc |∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)|
          ≤ ∑ u : IdxSlot q, |∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : IdxSlot q, ((q + 1 : ℝ) * CF) := Finset.sum_le_sum fun u _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ => hCF _).trans (by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
        _ = ((q + 1 : ℝ) ^ 2) * CF := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot, sq]; ring
    have hb2 : |∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ| ≤
        C ^ q * (q + 1 : ℝ) * CF := by
      calc |∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ|
          ≤ ∫ x, |w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * (q + 1 : ℝ) * CF ∂μ := by
            refine integral_mono hF1.norm (integrable_const _) fun x => ?_
            rw [abs_mul, abs_of_nonneg (hw_bounds x).1, mul_assoc]
            have hsum : |∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ≤ (q + 1 : ℝ) * CF :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun _ _ => hCF _).trans (by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
            exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * (q + 1 : ℝ) * CF := by simp
    have hb3 : |∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ| ≤
        C ^ q * (q + 1 : ℝ) * CF := by
      calc |∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ|
          ≤ ∫ x, |w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * (q + 1 : ℝ) * CF ∂μ := by
            refine integral_mono hF2.norm (integrable_const _) fun x => ?_
            rw [abs_mul, abs_of_nonneg (hw_bounds x).1, mul_assoc]
            have hsum : |∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ≤ (q + 1 : ℝ) * CF :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun _ _ => hCF _).trans (by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
            exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * (q + 1 : ℝ) * CF := by simp
    have hb4 : |∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ| ≤ C ^ q * CF := by
      calc |∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ|
          ≤ ∫ x, |w x * F (Sum.inr x, Sum.inr x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * CF ∂μ := by
            refine integral_mono hF3.norm (integrable_const _) fun x => ?_
            rw [abs_mul, abs_of_nonneg (hw_bounds x).1]
            exact mul_le_mul (hw_bounds x).2 (hCF _) (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * CF := by simp
    have hb5 : |∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ| ≤
        C ^ (2 * q + 1) * CF := by
      rw [← integral_prod _ hF4]
      calc |∫ p : Sphere n × Sphere n, w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2) ∂(μ.prod μ)|
          ≤ ∫ p : Sphere n × Sphere n, |w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2)| ∂(μ.prod μ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n × Sphere n, C ^ (2 * q + 1) * CF ∂(μ.prod μ) := by
            refine integral_mono hF4.norm (integrable_const _) fun p => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_bounds p.1).1,
              abs_of_nonneg (hw_bounds p.2).1, abs_of_nonneg (hb_bounds _).1]
            have h1 : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ (2 * q + 1) := by
              have hww : w p.1 * w p.2 ≤ C ^ q * C ^ q :=
                mul_le_mul (hw_bounds p.1).2 (hw_bounds p.2).2 (hw_bounds p.2).1 (pow_nonneg hC q)
              have hwwb : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C :=
                mul_le_mul hww (hb_bounds _).2 (hb_bounds _).1 (by positivity)
              calc w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C := hwwb
                _ = C ^ (2 * q + 1) := by rw [pow_succ, ← pow_add, two_mul]
            exact mul_le_mul h1 (hCF _) (abs_nonneg _) (by positivity)
        _ = C ^ (2 * q + 1) * CF := by simp
    have htri := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ)
        + L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ)
        + L * (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ))
      (L ^ 2 * (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ))
    have htri2 := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ)
        + L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ))
      (L * (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ))
    have htri3 := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ))
      (L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ))
    have htri4 := abs_add_le
      (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
      (L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ))
    simp only [abs_mul, abs_of_nonneg hL, abs_of_nonneg (sq_nonneg L)] at htri htri2 htri3 htri4
    have hm2 := mul_le_mul_of_nonneg_left hb2 hL
    have hm3 := mul_le_mul_of_nonneg_left hb3 hL
    have hm4 := mul_le_mul_of_nonneg_left hb4 hL
    have hm5 := mul_le_mul_of_nonneg_left hb5 (sq_nonneg L)
    simp only [M_mass]; linarith
  · intro f hf_cont
    obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hf_cont.comp continuous_inr).continuousOn
    refine anchored_rank_one_nonneg μ hlaw hL hρ hC hsmall hb_meas hb_bounds hb_bd hspec Q f
      (hf_cont.comp continuous_inr).measurable ⟨Bf, fun x => by
        simpa [Real.norm_eq_abs] using hBf x (Set.mem_univ x)⟩

/-- If two kernels agree on `I_1(Q) × I_1(Q)` and `b t = 0` for `t > s`, their `anchoredFunctional`
values at `Q` are equal. -/
lemma anchoredFunctional_congr_on_admissible {n q : ℕ} {s : ℝ}
    (μ : Measure (Sphere n)) {L : ℝ} {b : ℝ → ℝ} (hb_gt : ∀ t > s, b t = 0)
    (Q : Fin q → Sphere n) {K₁ K₂ : Slot n × Slot n → ℝ}
    (hEq : ∀ u ∈ AdmissibleBOSlots n s Q, ∀ v ∈ AdmissibleBOSlots n s Q, K₁ (u, v) = K₂ (u, v)) :
    anchoredFunctional μ L b Q K₁ = anchoredFunctional μ L b Q K₂ := by
  unfold anchoredFunctional
  dsimp only
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            hEq _ (admissibleBOSlots_idxSlot Q u) _ (admissibleBOSlots_idxSlot Q v)
        · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          by_cases hw : (∏ r : Fin q, b (sphereDot (Q r) x)) = 0
          · simp [hw]
          · congr 1; refine Finset.sum_congr rfl fun v _ =>
              hEq _ (admissibleBOSlots_of_w_ne_zero hb_gt Q hw) _ (admissibleBOSlots_idxSlot Q v)
      · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hw : (∏ r : Fin q, b (sphereDot (Q r) x)) = 0
        · simp [hw]
        · congr 1; refine Finset.sum_congr rfl fun u _ =>
            hEq _ (admissibleBOSlots_idxSlot Q u) _ (admissibleBOSlots_of_w_ne_zero hb_gt Q hw)
    · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hw : (∏ r : Fin q, b (sphereDot (Q r) x)) = 0
      · simp [hw]
      · rw [hEq _ (admissibleBOSlots_of_w_ne_zero hb_gt Q hw) _
          (admissibleBOSlots_of_w_ne_zero hb_gt Q hw)]
  · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hwx : (∏ r : Fin q, b (sphereDot (Q r) x)) = 0
    · simp [hwx]
    · by_cases hwy : (∏ r : Fin q, b (sphereDot (Q r) y)) = 0
      · simp [hwy]
      · rw [hEq _ (admissibleBOSlots_of_w_ne_zero hb_gt Q hwx) _
          (admissibleBOSlots_of_w_ne_zero hb_gt Q hwy)]

/-- Positivity of `anchoredFunctional` for any kernel that is continuous and PSD only on the
compact admissible slot set `I_1(Q) = AdmissibleBOSlots n s Q` (blocker (d)). -/
theorem anchored_psd_nonneg_on {n q : ℕ} {s : ℝ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hsmall : L * ρ * C ^ q ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ)
    (Q : Fin q → Sphere n)
    {K_mat : Slot n × Slot n → ℝ}
    (hK_cont : ContinuousOn K_mat (AdmissibleBOSlots n s Q ×ˢ AdmissibleBOSlots n s Q))
    (hK_psd : IsPSDKernelOn K_mat (AdmissibleBOSlots n s Q)) :
    0 ≤ anchoredFunctional μ L b Q K_mat := by
  set S : Set (Slot n) := AdmissibleBOSlots n s Q
  have hS_cl : IsClosed S := isClosed_admissibleBOSlots n s Q
  have hS_comp : IsCompact S := isCompact_admissibleBOSlots n s Q
  let w : Sphere n → ℝ := fun x => ∏ r : Fin q, b (sphereDot (Q r) x)
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ C ^ q := fun x =>
    ⟨Finset.prod_nonneg fun _ _ => (hb_bounds _).1,
     (Finset.prod_le_prod₀ (fun _ _ => (hb_bounds _).1) (fun _ _ => (hb_bounds _).2)).trans (by simp)⟩
  have hw_meas : Measurable w :=
    Finset.measurable_prod _ fun r _ =>
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
  have hcard_slot : (Fintype.card (IdxSlot q) : ℝ) = (q + 1 : ℝ) := by
    simp [IdxSlot, add_comm]
  set M_mass : ℝ := ((q + 1 : ℝ) ^ 2) + 2 * L * C ^ q * (q + 1 : ℝ) + L * C ^ q +
    L ^ 2 * C ^ (2 * q + 1)
  have hM_nn : 0 ≤ M_mass := by positivity
  -- Extend K_mat continuously to Slot n × Slot n via Tietze (preserves anchoredFunctional).
  obtain ⟨K_ext_c, hK_ext_eq⟩ := ContinuousMap.exists_restrict_eq (hS_cl.prod hS_cl)
    ⟨fun p : (S ×ˢ S) => K_mat p.1, hK_cont.domRestrict⟩
  have hK_agree : ∀ u ∈ S, ∀ v ∈ S, K_ext_c (u, v) = K_mat (u, v) := fun u hu v hv =>
    congrArg (fun φ => φ ⟨(u, v), ⟨hu, hv⟩⟩) hK_ext_eq
  rw [← anchoredFunctional_congr_on_admissible μ hb_gt Q hK_agree]
  have hint_cont : ∀ (F : Slot n × Slot n → ℝ), Continuous F →
      Integrable (fun x => w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) μ ∧
      Integrable (fun x => w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) μ ∧
      Integrable (fun x => w x * F (Sum.inr x, Sum.inr x)) μ ∧
      Integrable (fun p : Sphere n × Sphere n =>
        w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2)) (μ.prod μ) := by
    intro F hF
    obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    set B := max BF 0
    have hFB : ∀ p, |F p| ≤ B := fun p =>
      (show |F p| ≤ BF by simpa [Real.norm_eq_abs] using hBF p (Set.mem_univ p)).trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Integrable.of_bound (hw_meas.mul (Finset.measurable_sum _ fun v _ =>
        (hF.comp (continuous_inr.prodMk continuous_const)).measurable)).aestronglyMeasurable
        (C ^ q * ((q + 1 : ℝ) * B)) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        have hsum : |∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ≤ (q + 1 : ℝ) * B :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hFB _).trans (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
        exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound (hw_meas.mul (Finset.measurable_sum _ fun u _ =>
        (hF.comp (continuous_const.prodMk continuous_inr)).measurable)).aestronglyMeasurable
        (C ^ q * ((q + 1 : ℝ) * B)) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        have hsum : |∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ≤ (q + 1 : ℝ) * B :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hFB _).trans (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
        exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound (hw_meas.mul
        (hF.comp (continuous_inr.prodMk continuous_inr)).measurable).aestronglyMeasurable
        (C ^ q * B) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bounds x).1]
        exact mul_le_mul (hw_bounds x).2 (hFB _) (abs_nonneg _) (pow_nonneg hC q)
    · refine Integrable.of_bound
        ((((hw_meas.comp measurable_fst).mul (hw_meas.comp measurable_snd)).mul
          (hb_meas.comp continuous_sphereDot.measurable)).mul
          (hF.comp ((continuous_inr.comp continuous_fst).prodMk
            (continuous_inr.comp continuous_snd))).measurable).aestronglyMeasurable
        (C ^ (2 * q + 1) * B) ?_
      exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_bounds p.1).1,
          abs_of_nonneg (hw_bounds p.2).1, abs_of_nonneg (hb_bounds _).1]
        have h1 : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ (2 * q + 1) := by
          have hww : w p.1 * w p.2 ≤ C ^ q * C ^ q :=
            mul_le_mul (hw_bounds p.1).2 (hw_bounds p.2).2 (hw_bounds p.2).1 (pow_nonneg hC q)
          have hwwb : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C :=
            mul_le_mul hww (hb_bounds _).2 (hb_bounds _).1 (by positivity)
          calc w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C := hwwb
            _ = C ^ (2 * q + 1) := by rw [pow_succ, ← pow_add, two_mul]
        exact mul_le_mul h1 (hFB _) (abs_nonneg _) (by positivity)
  have h_add : ∀ (F G : Slot n × Slot n → ℝ), Continuous F → Continuous G →
      anchoredFunctional μ L b Q (fun p => F p + G p) =
        anchoredFunctional μ L b Q F + anchoredFunctional μ L b Q G := by
    intro F G hF hG
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    obtain ⟨hG1, hG2, hG3, hG4⟩ := hint_cont G hG
    unfold anchoredFunctional; dsimp only
    have hs1 : (∑ u : IdxSlot q, ∑ v : IdxSlot q, (F (Sum.map id Q u, Sum.map id Q v) + G (Sum.map id Q u, Sum.map id Q v))) =
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)) +
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, G (Sum.map id Q u, Sum.map id Q v)) := by
      simp_rw [Finset.sum_add_distrib]
    have hs2 : ∫ x, w x * ∑ v : IdxSlot q, (F (Sum.inr x, Sum.map id Q v) + G (Sum.inr x, Sum.map id Q v)) ∂μ =
        (∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ) +
        (∫ x, w x * ∑ v : IdxSlot q, G (Sum.inr x, Sum.map id Q v) ∂μ) := by
      simp_rw [Finset.sum_add_distrib, mul_add]; exact integral_add hF1 hG1
    have hs3 : ∫ x, w x * ∑ u : IdxSlot q, (F (Sum.map id Q u, Sum.inr x) + G (Sum.map id Q u, Sum.inr x)) ∂μ =
        (∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ) +
        (∫ x, w x * ∑ u : IdxSlot q, G (Sum.map id Q u, Sum.inr x) ∂μ) := by
      simp_rw [Finset.sum_add_distrib, mul_add]; exact integral_add hF2 hG2
    have hs4 : ∫ x, w x * (F (Sum.inr x, Sum.inr x) + G (Sum.inr x, Sum.inr x)) ∂μ =
        (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ) + (∫ x, w x * G (Sum.inr x, Sum.inr x) ∂μ) := by
      simp_rw [mul_add]; exact integral_add hF3 hG3
    have hs5 : (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (F (Sum.inr x, Sum.inr y) + G (Sum.inr x, Sum.inr y)) ∂μ ∂μ) =
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ) +
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * G (Sum.inr x, Sum.inr y) ∂μ ∂μ) := by
      rw [← integral_prod _ hF4, ← integral_prod _ hG4, ← integral_add hF4 hG4]
      have hFG : Integrable (fun p : Sphere n × Sphere n =>
          w p.1 * w p.2 * b (sphereDot p.1 p.2) * (F (Sum.inr p.1, Sum.inr p.2) + G (Sum.inr p.1, Sum.inr p.2)))
          (μ.prod μ) :=
        (hF4.add hG4).congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
      rw [← integral_prod _ hFG]; congr 1; ext p; ring
    rw [hs1, hs2, hs3, hs4, hs5]; ring
  have h_sub : ∀ (F G : Slot n × Slot n → ℝ), Continuous F → Continuous G →
      anchoredFunctional μ L b Q (fun p => F p - G p) =
        anchoredFunctional μ L b Q F - anchoredFunctional μ L b Q G := by
    intro F G hF hG
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    obtain ⟨hG1, hG2, hG3, hG4⟩ := hint_cont G hG
    unfold anchoredFunctional; dsimp only
    have hs1 : (∑ u : IdxSlot q, ∑ v : IdxSlot q, (F (Sum.map id Q u, Sum.map id Q v) - G (Sum.map id Q u, Sum.map id Q v))) =
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)) -
        (∑ u : IdxSlot q, ∑ v : IdxSlot q, G (Sum.map id Q u, Sum.map id Q v)) := by
      simp_rw [Finset.sum_sub_distrib]
    have hs2 : ∫ x, w x * ∑ v : IdxSlot q, (F (Sum.inr x, Sum.map id Q v) - G (Sum.inr x, Sum.map id Q v)) ∂μ =
        (∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ) -
        (∫ x, w x * ∑ v : IdxSlot q, G (Sum.inr x, Sum.map id Q v) ∂μ) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub]; exact integral_sub hF1 hG1
    have hs3 : ∫ x, w x * ∑ u : IdxSlot q, (F (Sum.map id Q u, Sum.inr x) - G (Sum.map id Q u, Sum.inr x)) ∂μ =
        (∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ) -
        (∫ x, w x * ∑ u : IdxSlot q, G (Sum.map id Q u, Sum.inr x) ∂μ) := by
      simp_rw [Finset.sum_sub_distrib, mul_sub]; exact integral_sub hF2 hG2
    have hs4 : ∫ x, w x * (F (Sum.inr x, Sum.inr x) - G (Sum.inr x, Sum.inr x)) ∂μ =
        (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ) - (∫ x, w x * G (Sum.inr x, Sum.inr x) ∂μ) := by
      simp_rw [mul_sub]; exact integral_sub hF3 hG3
    have hs5 : (∫ x, ∫ y, w x * w y * b (sphereDot x y) * (F (Sum.inr x, Sum.inr y) - G (Sum.inr x, Sum.inr y)) ∂μ ∂μ) =
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ) -
        (∫ x, ∫ y, w x * w y * b (sphereDot x y) * G (Sum.inr x, Sum.inr y) ∂μ ∂μ) := by
      rw [← integral_prod _ hF4, ← integral_prod _ hG4, ← integral_sub hF4 hG4]
      have hFG : Integrable (fun p : Sphere n × Sphere n =>
          w p.1 * w p.2 * b (sphereDot p.1 p.2) * (F (Sum.inr p.1, Sum.inr p.2) - G (Sum.inr p.1, Sum.inr p.2)))
          (μ.prod μ) :=
        (hF4.sub hG4).congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; ring)
      rw [← integral_prod _ hFG]; congr 1; ext p; ring
    rw [hs1, hs2, hs3, hs4, hs5]; ring
  have h_bound_on : ∀ (F : Slot n × Slot n → ℝ), Continuous F → ∀ (CF : ℝ), 0 ≤ CF →
      (∀ u ∈ S, ∀ v ∈ S, |F (u, v)| ≤ CF) → |anchoredFunctional μ L b Q F| ≤ M_mass * CF := by
    intro F hF CF hCF0 hCF
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hint_cont F hF
    unfold anchoredFunctional; dsimp only
    have hb1 : |∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)| ≤
        ((q + 1 : ℝ) ^ 2) * CF := by
      calc |∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)|
          ≤ ∑ u : IdxSlot q, |∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : IdxSlot q, ((q + 1 : ℝ) * CF) := Finset.sum_le_sum fun u _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun v _ =>
                hCF _ (admissibleBOSlots_idxSlot Q u) _ (admissibleBOSlots_idxSlot Q v)).trans (by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
        _ = ((q + 1 : ℝ) ^ 2) * CF := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot, sq]; ring
    have hb2 : |∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ| ≤
        C ^ q * (q + 1 : ℝ) * CF := by
      calc |∫ x, w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v) ∂μ|
          ≤ ∫ x, |w x * ∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * (q + 1 : ℝ) * CF ∂μ := by
            refine integral_mono hF1.norm (integrable_const _) fun x => ?_
            by_cases hwx : w x = 0
            · simp [hwx]; positivity
            · rw [abs_mul, abs_of_nonneg (hw_bounds x).1, mul_assoc]
              have hxS : Sum.inr x ∈ S := admissibleBOSlots_of_w_ne_zero hb_gt Q hwx
              have hsum : |∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)| ≤ (q + 1 : ℝ) * CF :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun v _ => hCF _ hxS _ (admissibleBOSlots_idxSlot Q v)).trans (by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
              exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * (q + 1 : ℝ) * CF := by simp
    have hb3 : |∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ| ≤
        C ^ q * (q + 1 : ℝ) * CF := by
      calc |∫ x, w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x) ∂μ|
          ≤ ∫ x, |w x * ∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * (q + 1 : ℝ) * CF ∂μ := by
            refine integral_mono hF2.norm (integrable_const _) fun x => ?_
            by_cases hwx : w x = 0
            · simp [hwx]; positivity
            · rw [abs_mul, abs_of_nonneg (hw_bounds x).1, mul_assoc]
              have hxS : Sum.inr x ∈ S := admissibleBOSlots_of_w_ne_zero hb_gt Q hwx
              have hsum : |∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)| ≤ (q + 1 : ℝ) * CF :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun u _ => hCF _ (admissibleBOSlots_idxSlot Q u) _ hxS).trans (by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_slot]))
              exact mul_le_mul (hw_bounds x).2 hsum (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * (q + 1 : ℝ) * CF := by simp
    have hb4 : |∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ| ≤ C ^ q * CF := by
      calc |∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ|
          ≤ ∫ x, |w x * F (Sum.inr x, Sum.inr x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n, C ^ q * CF ∂μ := by
            refine integral_mono hF3.norm (integrable_const _) fun x => ?_
            by_cases hwx : w x = 0
            · simp [hwx]; positivity
            · rw [abs_mul, abs_of_nonneg (hw_bounds x).1]
              have hxS : Sum.inr x ∈ S := admissibleBOSlots_of_w_ne_zero hb_gt Q hwx
              exact mul_le_mul (hw_bounds x).2 (hCF _ hxS _ hxS) (abs_nonneg _) (pow_nonneg hC q)
        _ = C ^ q * CF := by simp
    have hb5 : |∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ| ≤
        C ^ (2 * q + 1) * CF := by
      rw [← integral_prod _ hF4]
      calc |∫ p : Sphere n × Sphere n, w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2) ∂(μ.prod μ)|
          ≤ ∫ p : Sphere n × Sphere n, |w p.1 * w p.2 * b (sphereDot p.1 p.2) * F (Sum.inr p.1, Sum.inr p.2)| ∂(μ.prod μ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Sphere n × Sphere n, C ^ (2 * q + 1) * CF ∂(μ.prod μ) := by
            refine integral_mono hF4.norm (integrable_const _) fun p => ?_
            by_cases hwx : w p.1 = 0
            · simp [hwx]; positivity
            · by_cases hwy : w p.2 = 0
              · simp [hwy]; positivity
              · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_bounds p.1).1,
                  abs_of_nonneg (hw_bounds p.2).1, abs_of_nonneg (hb_bounds _).1]
                have h1 : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ (2 * q + 1) := by
                  have hww : w p.1 * w p.2 ≤ C ^ q * C ^ q :=
                    mul_le_mul (hw_bounds p.1).2 (hw_bounds p.2).2 (hw_bounds p.2).1 (pow_nonneg hC q)
                  have hwwb : w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C :=
                    mul_le_mul hww (hb_bounds _).2 (hb_bounds _).1 (by positivity)
                  calc w p.1 * w p.2 * b (sphereDot p.1 p.2) ≤ C ^ q * C ^ q * C := hwwb
                    _ = C ^ (2 * q + 1) := by rw [pow_succ, ← pow_add, two_mul]
                have hxS : Sum.inr p.1 ∈ S := admissibleBOSlots_of_w_ne_zero hb_gt Q hwx
                have hyS : Sum.inr p.2 ∈ S := admissibleBOSlots_of_w_ne_zero hb_gt Q hwy
                exact mul_le_mul h1 (hCF _ hxS _ hyS) (abs_nonneg _) (by positivity)
        _ = C ^ (2 * q + 1) * CF := by simp
    have htri := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ)
        + L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ)
        + L * (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ))
      (L ^ 2 * (∫ x, ∫ y, w x * w y * b (sphereDot x y) * F (Sum.inr x, Sum.inr y) ∂μ ∂μ))
    have htri2 := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ)
        + L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ))
      (L * (∫ x, w x * F (Sum.inr x, Sum.inr x) ∂μ))
    have htri3 := abs_add_le
      ((∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
        + L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ))
      (L * (∫ x, w x * (∑ u : IdxSlot q, F (Sum.map id Q u, Sum.inr x)) ∂μ))
    have htri4 := abs_add_le
      (∑ u : IdxSlot q, ∑ v : IdxSlot q, F (Sum.map id Q u, Sum.map id Q v))
      (L * (∫ x, w x * (∑ v : IdxSlot q, F (Sum.inr x, Sum.map id Q v)) ∂μ))
    simp only [abs_mul, abs_of_nonneg hL, abs_of_nonneg (sq_nonneg L)] at htri htri2 htri3 htri4
    have hm2 := mul_le_mul_of_nonneg_left hb2 hL
    have hm3 := mul_le_mul_of_nonneg_left hb3 hL
    have hm4 := mul_le_mul_of_nonneg_left hb4 hL
    have hm5 := mul_le_mul_of_nonneg_left hb5 (sq_nonneg L)
    simp only [M_mass]; linarith
  -- Now prove 0 ≤ anchoredFunctional μ L b Q K_ext_c by uniform ε-approximation on S ×ˢ S.
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -anchoredFunctional μ L b Q K_ext_c
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set δ : ℝ := Real.sqrt (ε / (2 * (M_mass + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = ε / (2 * (M_mass + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨N, f, hf_cont, hf_approx⟩ := continuous_psd_uniform_approx_on hS_comp hK_cont hK_psd hδ_pos
  -- Extend each f r continuously to Slot n via Tietze.
  have hf_ext_ex : ∀ r : Fin N, ∃ g : C(Slot n, ℝ), ∀ u : S, g u.1 = f r u := fun r => by
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hS_cl ⟨f r, hf_cont r⟩
    exact ⟨g, fun u => by simpa using congrArg (fun φ => φ u) hg⟩
  choose g hg using hf_ext_ex
  let F_approx : Slot n × Slot n → ℝ := fun p => ∑ r : Fin N, g r p.1 * g r p.2
  have hF_approx_cont : Continuous F_approx :=
    continuous_finsetSum _ fun r _ =>
      ((g r).continuous.comp continuous_fst).mul ((g r).continuous.comp continuous_snd)
  have hF_approx_nn : 0 ≤ anchoredFunctional μ L b Q F_approx := by
    have hsum_eq : ∀ (sF : Finset (Fin N)),
        anchoredFunctional μ L b Q (fun p => ∑ r ∈ sF, g r p.1 * g r p.2) =
          ∑ r ∈ sF, anchoredFunctional μ L b Q (fun p => g r p.1 * g r p.2) := by
      intro sF
      induction sF using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold anchoredFunctional; simp
      | cons a sF' ha ih =>
        simp_rw [Finset.sum_cons]
        rw [h_add (fun p => g a p.1 * g a p.2) (fun p => ∑ r ∈ sF', g r p.1 * g r p.2)
          (((g a).continuous.comp continuous_fst).mul ((g a).continuous.comp continuous_snd))
          (continuous_finsetSum _ fun r _ =>
            ((g r).continuous.comp continuous_fst).mul ((g r).continuous.comp continuous_snd)), ih]
    rw [show F_approx = fun p => ∑ r ∈ (Finset.univ : Finset (Fin N)), g r p.1 * g r p.2 from rfl,
      hsum_eq Finset.univ]
    refine Finset.sum_nonneg fun r _ => ?_
    obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((g r).continuous.comp continuous_inr).continuousOn
    exact anchored_rank_one_nonneg μ hlaw hL hρ hC hsmall hb_meas hb_bounds hb_bd hspec Q (g r)
      ((g r).continuous.comp continuous_inr).measurable ⟨Bg, fun x => by
        simpa [Real.norm_eq_abs] using hBg x (Set.mem_univ x)⟩
  have hdiff_bd : |anchoredFunctional μ L b Q K_ext_c - anchoredFunctional μ L b Q F_approx| ≤
      M_mass * δ ^ 2 := by
    rw [← h_sub K_ext_c F_approx K_ext_c.continuous hF_approx_cont]
    refine h_bound_on (fun p => K_ext_c p - F_approx p) (K_ext_c.continuous.sub hF_approx_cont)
      (δ ^ 2) (sq_nonneg δ) fun u hu v hv => ?_
    rw [hK_agree u hu v hv]
    have heq : F_approx (u, v) = ∑ r : Fin N, f r ⟨u, hu⟩ * f r ⟨v, hv⟩ := by
      simp only [F_approx]
      exact Finset.sum_congr rfl fun r _ => by rw [hg r ⟨u, hu⟩, hg r ⟨v, hv⟩]
    rw [heq]
    exact hf_approx ⟨u, hu⟩ ⟨v, hv⟩
  have hM_le : M_mass * δ ^ 2 ≤ ε / 2 := by
    rw [hδ_sq]
    have hden : 0 < 2 * (M_mass + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h1 := (abs_le.mp hdiff_bd).1
  linarith

/-! ### Part 4: Combinatorial disintegration of `unionSumBO` against `prodStratumMeasure` -/

/-- Internal combinatorial disintegration for globally continuous, permutation-invariant kernels. -/
private theorem bo_product_anchored_eq_global {n k : ℕ} (hk : 2 ≤ k)
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (H : GlobalBOKernel n k) :
    (∑ m : Fin (k + 1), ∫ x, unionSumBOGlobal k H m.1 x ∂(prodStratumMeasure μ L b m.1)) =
      ∑ q : Fin (k - 1), (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q * anchoredFunctional μ L b Q (H.val q Q)
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
  have hb0 : ∀ t, 0 ≤ b t := fun t => (hb_bounds t).1
  have hbC : ∀ t, b t ≤ C := fun t => (hb_bounds t).2
  -- First swap ∑ m and ∑ q using integrability of continuous unionSumBOAtGlobal against finite prodStratumMeasure.
  have hswap : (∑ m : Fin (k + 1), ∫ x, unionSumBOGlobal k H m.1 x ∂(prodStratumMeasure μ L b m.1)) =
      ∑ q : Fin (k - 1), ∑ m : Fin (k + 1),
        ∫ x, unionSumBOAtGlobal k H q m.1 x ∂(prodStratumMeasure μ L b m.1) := by
    have h1 : ∀ m : Fin (k + 1),
        ∫ x, unionSumBOGlobal k H m.1 x ∂(prodStratumMeasure μ L b m.1) =
          ∑ q : Fin (k - 1), ∫ x, unionSumBOAtGlobal k H q m.1 x ∂(prodStratumMeasure μ L b m.1) := by
      intro m
      have : IsFiniteMeasure (prodStratumMeasure μ L b m.1) :=
        prodStratumMeasure_isFinite μ hL hb_meas hb0 hbC m.1
      unfold unionSumBOGlobal
      refine integral_finsetSum Finset.univ fun q _ => ?_
      have hc := continuous_unionSumBOAtGlobal k H q m.1
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x => hB x (Set.mem_univ x))
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- For fixed q : Fin (k - 1), only m ∈ {q, q+1, q+2} are nonzero.
  have hqlt : q.1 < k - 1 := q.2
  set m0 : Fin (k + 1) := ⟨q.1, by omega⟩
  set m1 : Fin (k + 1) := ⟨q.1 + 1, by omega⟩
  set m2 : Fin (k + 1) := ⟨q.1 + 2, by omega⟩
  have hm01 : m0 ≠ m1 := by intro h; have := congr_arg Fin.val h; dsimp [m0, m1] at this; omega
  have hm02 : m0 ≠ m2 := by intro h; have := congr_arg Fin.val h; dsimp [m0, m2] at this; omega
  have hm12 : m1 ≠ m2 := by intro h; have := congr_arg Fin.val h; dsimp [m1, m2] at this; omega
  have hzero_other : ∀ m : Fin (k + 1), m ∉ ({m0, m1, m2} : Finset (Fin (k + 1))) →
      ∀ x : Fin m.1 → Sphere n, unionSumBOAtGlobal k H q m.1 x = 0 := by
    intro m hm x
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hne0 : m.1 ≠ q.1 := fun h => hm.1 (Fin.ext h)
    have hne1 : m.1 ≠ q.1 + 1 := fun h => hm.2.1 (Fin.ext h)
    have hne2 : m.1 ≠ q.1 + 2 := fun h => hm.2.2 (Fin.ext h)
    unfold unionSumBOAtGlobal
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [Finset.mem_filter] at hA
    have hcardA : A.card = q.1 := hA.2
    have hqm : q.1 ≤ m.1 := by
      have h1 := Finset.card_le_univ A
      rw [hcardA, Fintype.card_fin] at h1
      exact h1
    have hgt : q.1 + 2 < m.1 := by omega
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    have hcard_u : (slotToFinset u).card ≤ 1 := by cases u <;> simp [slotToFinset]
    have hcard_v : (slotToFinset v).card ≤ 1 := by cases v <;> simp [slotToFinset]
    have hne_univ : A ∪ slotToFinset u ∪ slotToFinset v ≠ Finset.univ := by
      intro heq
      have hcard := congr_arg Finset.card heq
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      have hle : (A ∪ slotToFinset u ∪ slotToFinset v).card ≤ q.1 + 2 := by
        calc (A ∪ slotToFinset u ∪ slotToFinset v).card
            ≤ (A ∪ slotToFinset u).card + (slotToFinset v).card := Finset.card_union_le _ _
          _ ≤ A.card + (slotToFinset u).card + (slotToFinset v).card := by
              linarith [Finset.card_union_le A (slotToFinset u)]
          _ ≤ q.1 + 1 + 1 := by omega
          _ = q.1 + 2 := by ring
      omega
    simp only [hne_univ, ↓reduceIte]
  have hsplit3 : (∑ m : Fin (k + 1), ∫ x, unionSumBOAtGlobal k H q m.1 x ∂(prodStratumMeasure μ L b m.1)) =
      (∫ x, unionSumBOAtGlobal k H q q.1 x ∂(prodStratumMeasure μ L b q.1)) +
      (∫ x, unionSumBOAtGlobal k H q (q.1 + 1) x ∂(prodStratumMeasure μ L b (q.1 + 1))) +
      (∫ x, unionSumBOAtGlobal k H q (q.1 + 2) x ∂(prodStratumMeasure μ L b (q.1 + 2))) := by
    let S3 : Finset (Fin (k + 1)) := {m0, m1, m2}
    rw [← Finset.sum_subset (Finset.subset_univ S3)]
    · rw [Finset.sum_insert (by simp [S3, hm01, hm02]),
        Finset.sum_insert (by simp [hm12]), Finset.sum_singleton]
      ring
    · intro m _ hm
      simp_rw [hzero_other m hm, integral_zero]
  rw [hsplit3]
  -- Bound on H.val q for integrability of all terms.
  obtain ⟨BH, hBH⟩ := isCompact_univ.exists_bound_of_continuousOn (H.continuous q).continuousOn
  set BH0 := max BH 0
  have hH_bd : ∀ Q uv, |H.val q Q uv| ≤ BH0 := fun Q uv =>
    (show |H.val q Q uv| ≤ BH by simpa [Real.norm_eq_abs] using hBH (Q, uv) (Set.mem_univ _)).trans (le_max_left _ _)
  -- Helper: integrability of pairProd * bounded measurable on Measure.pi.
  have hpi_int : ∀ {m : ℕ} (f : (Fin m → Sphere n) → ℝ) (B : ℝ),
      AEStronglyMeasurable f (Measure.pi fun _ : Fin m => μ) → (∀ x, |f x| ≤ B) →
      Integrable (fun x => pairProd b x * f x) (Measure.pi fun _ : Fin m => μ) := by
    intro m f B hf hBf
    refine Integrable.of_bound
      ((measurable_pairProd hb_meas m).aestronglyMeasurable.mul hf)
      ((max C 1) ^ (m * m) * max B 0) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairProd_nonneg hb0 x)]
      exact mul_le_mul (pairProd_le_max_pow hb0 hbC x) ((hBf x).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
  -- === Term 0: m = q.1 ===
  have hT0 : ∫ x, unionSumBOAtGlobal k H q q.1 x ∂(prodStratumMeasure μ L b q.1) =
      (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q *
          (∑ u : IdxSlot q.1, ∑ v : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.map id Q v))
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
    rw [integral_prodStratumMeasure μ hL hb_meas hb0 q.1]
    congr 1; congr 1; ext Q; congr 1
    unfold unionSumBOAtGlobal
    have huniv_mem : (Finset.univ : Finset (Fin q.1)) ∈
        (Finset.univ : Finset (Finset (Fin q.1))).filter (fun A => A.card = q.1) := by
      simp
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin q.1))]
    · have hcard_u : (Finset.univ : Finset (Fin q.1)).card = q.1 := by simp
      have hemb_id : ∀ r : Fin q.1,
          (Finset.univ : Finset (Fin q.1)).orderEmbOfFin hcard_u r = r := fun r => by
        have h1 := ((Finset.univ : Finset (Fin q.1)).orderEmbOfFin hcard_u).strictMono.id_le r
        have h2 : ∀ d : ℕ, ∀ j : Fin q.1, q.1 - 1 - j.1 = d →
            ((Finset.univ : Finset (Fin q.1)).orderEmbOfFin hcard_u j).1 ≤ j.1 := by
          intro d
          induction d with
          | zero => intro j hj; have := ((Finset.univ : Finset (Fin q.1)).orderEmbOfFin hcard_u j).2; omega
          | succ d ih =>
            intro j hj
            have hlast : j.1 + 1 < q.1 := by omega
            let j' : Fin q.1 := ⟨j.1 + 1, hlast⟩
            have hlt := ((Finset.univ : Finset (Fin q.1)).orderEmbOfFin hcard_u).strictMono
              (show j < j' by exact Nat.lt_succ_self _)
            have hle' := ih j' (by dsimp [j']; omega)
            exact Nat.lt_of_lt_of_le hlt hle' |> Nat.le_of_lt_succ
        exact Fin.ext (le_antisymm (h2 (q.1 - 1 - r.1) r rfl) h1)
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have huniv_u : (Finset.univ : Finset (Fin q.1)) ∪ slotToFinset u ∪ slotToFinset v = Finset.univ := by
        ext r; simp
      simp only [huniv_u, ↓reduceIte, hcard_u, ↓reduceDIte, hemb_id]
    · intro A hA hAne
      rw [Finset.mem_filter] at hA
      exact absurd (Finset.eq_univ_of_card A (by simpa using hA.2)) hAne
    · intro h; exact absurd huniv_mem h
  -- === Term 1: m = q.1 + 1 ===
  let F1 : (Fin (q.1 + 1) → Sphere n) → ℝ := fun y =>
    let Q := Fin.init y
    let z := y (Fin.last q.1)
    (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v')) +
    (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr z)) +
    H.val q Q (Sum.inr z, Sum.inr z)
  have hF1_cont : Continuous F1 := by
    have hinit : Continuous (fun y : Fin (q.1 + 1) → Sphere n => Fin.init y) :=
      continuous_pi fun r => continuous_apply r.castSucc
    have hlast : Continuous (fun y : Fin (q.1 + 1) → Sphere n => y (Fin.last q.1)) :=
      continuous_apply (Fin.last q.1)
    have hmap : ∀ w : IdxSlot q.1, Continuous (fun y : Fin (q.1 + 1) → Sphere n => Sum.map id (Fin.init y) w) :=
      fun w => by cases w with
        | inl _ => exact continuous_const
        | inr r => exact continuous_inr.comp (continuous_apply r.castSucc)
    exact ((continuous_finsetSum _ fun v' _ =>
      (H.continuous q).comp (hinit.prodMk ((continuous_inr.comp hlast).prodMk (hmap v')))).add
      (continuous_finsetSum _ fun u' _ =>
        (H.continuous q).comp (hinit.prodMk ((hmap u').prodMk (continuous_inr.comp hlast))))).add
      ((H.continuous q).comp (hinit.prodMk ((continuous_inr.comp hlast).prodMk (continuous_inr.comp hlast))))
  have hT1 : ∫ x, unionSumBOAtGlobal k H q (q.1 + 1) x ∂(prodStratumMeasure μ L b (q.1 + 1)) =
      (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q *
          (L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
                (∑ v : IdxSlot q.1, H.val q Q (Sum.inr x, Sum.map id Q v)) ∂μ)
          + L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
                (∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr x)) ∂μ)
          + L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
                H.val q Q (Sum.inr x, Sum.inr x) ∂μ))
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
    rw [integral_prodStratumMeasure μ hL hb_meas hb0 (q.1 + 1)]
    -- Rewrite unionSumBOAtGlobal at m = q + 1 as a sum over the missing index i : Fin (q + 1).
    have h_u1_eq : ∀ x : Fin (q.1 + 1) → Sphere n,
        unionSumBOAtGlobal k H q (q.1 + 1) x =
          ∑ i : Fin (q.1 + 1),
            let A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
            let hA : A.card = q.1 := by simp [A]
            let eA := A.orderEmbOfFin hA
            let Q := fun r => x (eA r)
            (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr (x i), Sum.map id Q v')) +
            (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr (x i))) +
            H.val q Q (Sum.inr (x i), Sum.inr (x i)) := by
      intro x
      unfold unionSumBOAtGlobal
      symm
      refine Finset.sum_bij (fun i _ => (Finset.univ : Finset (Fin (q.1 + 1))).erase i) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp⟩
      · intro i₁ _ i₂ _ heq
        by_contra hne
        have h1 : i₂ ∈ (Finset.univ : Finset (Fin (q.1 + 1))).erase i₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
        rw [heq] at h1
        exact (Finset.notMem_erase i₂ _) h1
      · intro A hA
        rw [Finset.mem_filter] at hA
        have hc1 : Aᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hA.2]; omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
        refine ⟨i, Finset.mem_univ i, ?_⟩
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have : j ∉ A ↔ j ∈ Aᶜ := (Finset.mem_compl).symm
        rw [hi, Finset.mem_singleton] at this
        tauto
      · intro i _
        symm
        set A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
        have hA : A.card = q.1 := by simp [A]
        set eA := A.orderEmbOfFin hA
        have hcond : ∀ u v : IdxSlot (q.1 + 1),
            (A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ) ↔
              (u = Sum.inr i ∨ v = Sum.inr i) := fun u v => by
          constructor
          · intro heq
            have hi_mem : i ∈ A ∪ slotToFinset u ∪ slotToFinset v := heq ▸ Finset.mem_univ i
            simp only [Finset.mem_union, A, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
              false_or] at hi_mem
            rcases hi_mem with hu | hv
            · cases u with
              | inl _ => simp [slotToFinset] at hu
              | inr j => simp [slotToFinset] at hu; left; rw [hu]
            · cases v with
              | inl _ => simp [slotToFinset] at hv
              | inr j => simp [slotToFinset] at hv; right; rw [hv]
          · rintro (rfl | rfl)
            · ext j; by_cases hj : j = i
              · subst hj; simp [slotToFinset]
              · simp [A, hj]
            · ext j; by_cases hj : j = i
              · subst hj; simp [slotToFinset]
              · simp [A, hj]
        have h_lhs_rew : (∑ u : IdxSlot (q.1 + 1), ∑ v : IdxSlot (q.1 + 1),
            if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
              if hcard : A.card = q.1 then
                H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
              else 0
            else 0) =
            ∑ u : IdxSlot (q.1 + 1), ∑ v : IdxSlot (q.1 + 1),
              if u = Sum.inr i ∨ v = Sum.inr i then
                H.val q (fun r => x (eA r)) (Sum.map id x u, Sum.map id x v)
              else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [hcond u v, hA, ↓reduceDIte, eA]
        rw [h_lhs_rew]
        have hbi_not_i : ∀ (g : IdxSlot (q.1 + 1) → ℝ),
            (∑ w ∈ (Finset.univ : Finset (IdxSlot (q.1 + 1))).erase (Sum.inr i), g w) =
              ∑ w' : IdxSlot q.1, g (Sum.map id eA w') := fun g => by
          symm
          refine Finset.sum_bij (fun w' _ => Sum.map id eA w') ?_ ?_ ?_ ?_
          · intro w' _
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            cases w' with
            | inl _ => simp
            | inr r =>
              simp only [Sum.map_inr, ne_eq, Sum.inr.injEq]
              have hmem := Finset.orderEmbOfFin_mem A hA r
              exact (Finset.mem_erase.mp hmem).1
          · intro w1 _ w2 _ heq
            cases w1 <;> cases w2 <;> simp at heq ⊢
            exact heq
          · intro w hw
            rw [Finset.mem_erase] at hw
            cases w with
            | inl u0 => exact ⟨Sum.inl u0, Finset.mem_univ _, rfl⟩
            | inr j =>
              have hji : j ≠ i := fun h => hw.1 (by rw [h])
              have hjA : j ∈ (A : Set (Fin (q.1 + 1))) := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
              rw [← Finset.range_orderEmbOfFin A hA] at hjA
              obtain ⟨r, hr⟩ := hjA
              exact ⟨Sum.inr r, Finset.mem_univ _, by simp [eA, hr]⟩
          · intro _ _; rfl
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inr i : IdxSlot (q.1 + 1)))]
        have h_u_eq : (∑ v : IdxSlot (q.1 + 1),
            if (Sum.inr i : IdxSlot (q.1 + 1)) = Sum.inr i ∨ v = Sum.inr i then
              H.val q (fun r => x (eA r)) (Sum.map id x (Sum.inr i), Sum.map id x v)
            else 0) =
            H.val q (fun r => x (eA r)) (Sum.inr (x i), Sum.inr (x i)) +
              ∑ v' : IdxSlot q.1, H.val q (fun r => x (eA r))
                (Sum.inr (x i), Sum.map id (fun r => x (eA r)) v') := by
          simp only [true_or, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inr i : IdxSlot (q.1 + 1)))]
          congr 1
          rw [hbi_not_i]
          refine Finset.sum_congr rfl fun v' _ => ?_
          cases v' <;> rfl
        have h_u_ne : (∑ u ∈ (Finset.univ : Finset (IdxSlot (q.1 + 1))).erase (Sum.inr i),
            ∑ v : IdxSlot (q.1 + 1),
              if u = Sum.inr i ∨ v = Sum.inr i then
                H.val q (fun r => x (eA r)) (Sum.map id x u, Sum.map id x v)
              else 0) =
            ∑ u' : IdxSlot q.1, H.val q (fun r => x (eA r))
              (Sum.map id (fun r => x (eA r)) u', Sum.inr (x i)) := by
          have hinner : ∀ u ∈ (Finset.univ : Finset (IdxSlot (q.1 + 1))).erase (Sum.inr i),
              (∑ v : IdxSlot (q.1 + 1),
                if u = Sum.inr i ∨ v = Sum.inr i then
                  H.val q (fun r => x (eA r)) (Sum.map id x u, Sum.map id x v)
                else 0) =
              H.val q (fun r => x (eA r)) (Sum.map id x u, Sum.inr (x i)) := by
            intro u hu
            have hne : u ≠ Sum.inr i := (Finset.mem_erase.mp hu).1
            rw [Finset.sum_eq_single (Sum.inr i : IdxSlot (q.1 + 1))]
            · simp
            · intro v _ hv; simp [hne, hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl hinner, hbi_not_i]
          refine Finset.sum_congr rfl fun u' _ => ?_
          cases u' <;> rfl
        rw [h_u_eq, h_u_ne]; dsimp only [eA]; ring
    simp_rw [h_u1_eq, Finset.mul_sum]
    -- Each summand i has the same integral by permutation σ_i!
    have hterm_i : ∀ i : Fin (q.1 + 1),
        (∫ x, pairProd b x *
          (let A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
           let hA : A.card = q.1 := by simp [A]
           let eA := A.orderEmbOfFin hA
           let Q := fun r => x (eA r)
           (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr (x i), Sum.map id Q v')) +
           (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr (x i))) +
           H.val q Q (Sum.inr (x i), Sum.inr (x i))) ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ)) =
        ∫ y, pairProd b y * F1 y ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ) := by
      intro i
      set A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
      have hA : A.card = q.1 := by simp [A]
      set eA := A.orderEmbOfFin hA
      let fσ : Fin (q.1 + 1) → Fin (q.1 + 1) := Fin.lastCases i (fun r => eA r)
      have hfσ_inj : Function.Injective fσ := by
        intro a b
        revert a b
        refine Fin.lastCases ?_ (fun r => ?_) <;> refine Fin.lastCases ?_ (fun s => ?_)
        · intro _; rfl
        · intro hab
          simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          have := Finset.orderEmbOfFin_mem A hA s
          rw [← hab] at this
          exact absurd this (Finset.notMem_erase i _)
        · intro hab
          simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          have := Finset.orderEmbOfFin_mem A hA r
          rw [hab] at this
          exact absurd this (Finset.notMem_erase i _)
        · intro hab
          simp only [fσ, Fin.lastCases_castSucc] at hab
          exact congr_arg Fin.castSucc (eA.injective hab)
      let σ : Equiv.Perm (Fin (q.1 + 1)) := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
      have hσ_eq : ∀ x : Fin (q.1 + 1) → Sphere n,
          pairProd b x *
            ((∑ v' : IdxSlot q.1, H.val q (fun r => x (eA r)) (Sum.inr (x i), Sum.map id (fun r => x (eA r)) v')) +
             (∑ u' : IdxSlot q.1, H.val q (fun r => x (eA r)) (Sum.map id (fun r => x (eA r)) u', Sum.inr (x i))) +
             H.val q (fun r => x (eA r)) (Sum.inr (x i), Sum.inr (x i))) =
          pairProd b (x ∘ σ) * F1 (x ∘ σ) := fun x => by
        rw [pairProd_comp_equiv b σ x]
        congr 1
        have hinit : Fin.init (x ∘ σ) = fun r => x (eA r) := by
          ext r; simp [Fin.init, σ, fσ]
        have hlast : (x ∘ σ) (Fin.last q.1) = x i := by simp [σ, fσ]
        dsimp only [F1]; rw [hinit, hlast]
      rw [show (∫ x, pairProd b x *
          (let A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
           let hA : A.card = q.1 := by simp [A]
           let eA := A.orderEmbOfFin hA
           let Q := fun r => x (eA r)
           (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr (x i), Sum.map id Q v')) +
           (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr (x i))) +
           H.val q Q (Sum.inr (x i), Sum.inr (x i))) ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ)) =
          ∫ x, pairProd b (x ∘ σ) * F1 (x ∘ σ) ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ) from
        integral_congr_ae (Filter.Eventually.of_forall hσ_eq)]
      exact integral_pi_perm μ σ (fun y => pairProd b y * F1 y)
    have h_int_sum : ∫ x, (∑ i : Fin (q.1 + 1), pairProd b x *
        (let A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
         let hA : A.card = q.1 := by simp [A]
         let eA := A.orderEmbOfFin hA
         let Q := fun r => x (eA r)
         (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr (x i), Sum.map id Q v')) +
         (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr (x i))) +
         H.val q Q (Sum.inr (x i), Sum.inr (x i)))) ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ) =
        ∑ i : Fin (q.1 + 1), ∫ x, pairProd b x *
        (let A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
         let hA : A.card = q.1 := by simp [A]
         let eA := A.orderEmbOfFin hA
         let Q := fun r => x (eA r)
         (∑ v' : IdxSlot q.1, H.val q Q (Sum.inr (x i), Sum.map id Q v')) +
         (∑ u' : IdxSlot q.1, H.val q Q (Sum.map id Q u', Sum.inr (x i))) +
         H.val q Q (Sum.inr (x i), Sum.inr (x i))) ∂(Measure.pi fun _ : Fin (q.1 + 1) => μ) := by
      refine integral_finsetSum Finset.univ fun i _ => ?_
      set A := (Finset.univ : Finset (Fin (q.1 + 1))).erase i
      have hA : A.card = q.1 := by simp [A]
      set eA := A.orderEmbOfFin hA
      have hc : Continuous (fun x : Fin (q.1 + 1) → Sphere n =>
          (∑ v' : IdxSlot q.1, H.val q (fun r => x (eA r)) (Sum.inr (x i), Sum.map id (fun r => x (eA r)) v')) +
          (∑ u' : IdxSlot q.1, H.val q (fun r => x (eA r)) (Sum.map id (fun r => x (eA r)) u', Sum.inr (x i))) +
          H.val q (fun r => x (eA r)) (Sum.inr (x i), Sum.inr (x i))) := by
        have hQ : Continuous (fun x : Fin (q.1 + 1) → Sphere n => fun r => x (eA r)) :=
          continuous_pi fun r => continuous_apply (eA r)
        have hmap : ∀ w : IdxSlot q.1, Continuous (fun x : Fin (q.1 + 1) → Sphere n =>
            Sum.map id (fun r => x (eA r)) w) := fun w => by
          cases w with | inl _ => exact continuous_const | inr r => exact continuous_inr.comp (continuous_apply (eA r))
        exact ((continuous_finsetSum _ fun v' _ =>
          (H.continuous q).comp (hQ.prodMk ((continuous_inr.comp (continuous_apply i)).prodMk (hmap v')))).add
          (continuous_finsetSum _ fun u' _ =>
            (H.continuous q).comp (hQ.prodMk ((hmap u').prodMk (continuous_inr.comp (continuous_apply i)))))).add
          ((H.continuous q).comp (hQ.prodMk ((continuous_inr.comp (continuous_apply i)).prodMk (continuous_inr.comp (continuous_apply i)))))
      obtain ⟨B1, hB1⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact hpi_int _ B1 hc.aestronglyMeasurable (fun x => by simpa [Real.norm_eq_abs] using hB1 x (Set.mem_univ x))
    rw [h_int_sum]
    simp_rw [hterm_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Peel off the last coordinate of ∫ pairProd * F1.
    obtain ⟨BF1, hBF1⟩ := isCompact_univ.exists_bound_of_continuousOn hF1_cont.continuousOn
    have hF1_int : Integrable (fun y => pairProd b y * F1 y) (Measure.pi fun _ : Fin (q.1 + 1) => μ) :=
      hpi_int F1 BF1 hF1_cont.aestronglyMeasurable (fun y => by simpa [Real.norm_eq_abs] using hBF1 y (Set.mem_univ y))
    rw [integral_pi_snoc μ _ hF1_int]
    -- Factor out L and simplify (L^(q+1) / (q+1)!) * (q+1) = (L^q / q!) * L.
    have hfac1 : (L ^ (q.1 + 1) / (Nat.factorial (q.1 + 1) : ℝ)) * ((q.1 + 1 : ℕ) : ℝ) =
        (L ^ q.1 / (Nat.factorial q.1 : ℝ)) * L := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hq1 : ((q.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfq : (Nat.factorial q.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q.1)
      field_simp [hq1, hfq]
    rw [← mul_assoc, hfac1, mul_assoc, ← integral_const_mul]
    congr 1; congr 1; ext Q
    have h_inner_eq : ∫ z : Sphere n, pairProd b (Fin.snoc Q z) * F1 (Fin.snoc Q z) ∂μ =
        pairProd b Q *
          ((∫ z, (∏ r : Fin q.1, b (sphereDot (Q r) z)) *
                (∑ v : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v)) ∂μ) +
           (∫ z, (∏ r : Fin q.1, b (sphereDot (Q r) z)) *
                (∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr z)) ∂μ) +
           (∫ z, (∏ r : Fin q.1, b (sphereDot (Q r) z)) *
                H.val q Q (Sum.inr z, Sum.inr z) ∂μ)) := by
      let w : Sphere n → ℝ := fun z => ∏ r : Fin q.1, b (sphereDot (Q r) z)
      have hw_meas : Measurable w := Finset.measurable_prod _ fun r _ =>
        hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
      have hw_bd : ∀ z, 0 ≤ w z ∧ w z ≤ C ^ q.1 := fun z =>
        ⟨Finset.prod_nonneg fun _ _ => hb0 _,
         (Finset.prod_le_prod₀ (fun _ _ => hb0 _) (fun _ _ => hbC _)).trans (by simp)⟩
      have hint_w : ∀ (g : Sphere n → ℝ), Continuous g → Integrable (fun z => w z * g z) μ := fun g hg => by
        obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
        refine Integrable.of_bound (hw_meas.mul hg.measurable).aestronglyMeasurable
          (C ^ q.1 * max Bg 0) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bd z).1]
        exact mul_le_mul (hw_bd z).2 ((show |g z| ≤ Bg by simpa [Real.norm_eq_abs] using hBg z (Set.mem_univ z)).trans (le_max_left _ _))
          (abs_nonneg _) (pow_nonneg hC q.1)
      have h1 : Integrable (fun z => w z * ∑ v : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v)) μ :=
        hint_w _ (continuous_finsetSum _ fun v _ =>
          (H.continuous q).comp (continuous_const.prodMk (continuous_inr.prodMk continuous_const)))
      have h2 : Integrable (fun z => w z * ∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr z)) μ :=
        hint_w _ (continuous_finsetSum _ fun u _ =>
          (H.continuous q).comp (continuous_const.prodMk (continuous_const.prodMk continuous_inr)))
      have h3 : Integrable (fun z => w z * H.val q Q (Sum.inr z, Sum.inr z)) μ :=
        hint_w _ ((H.continuous q).comp (continuous_const.prodMk (continuous_inr.prodMk continuous_inr)))
      have heq_z : (fun z => pairProd b (Fin.snoc Q z) * F1 (Fin.snoc Q z)) =
          fun z => pairProd b Q *
            (w z * (∑ v : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v)) +
             w z * (∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr z)) +
             w z * H.val q Q (Sum.inr z, Sum.inr z)) := by
        ext z
        rw [pairProd_snoc]
        dsimp only [F1, w]
        simp only [Fin.init_snoc, Fin.snoc_last]
        ring
      have hadd1 := integral_add h1 h2
      have hadd2 := integral_add (h1.add h2) h3
      dsimp only [Pi.add_apply] at hadd1 hadd2
      rw [heq_z, integral_const_mul, hadd2, hadd1]
    rw [h_inner_eq]
    simp_rw [← Finset.mul_sum]; ring
  -- === Term 2: m = q.1 + 2 ===
  let F2 : (Fin (q.1 + 2) → Sphere n) → ℝ := fun y =>
    H.val q (fun r => y r.castSucc.castSucc)
      (Sum.inr (y (Fin.last q.1).castSucc), Sum.inr (y (Fin.last (q.1 + 1))))
  have hF2_cont : Continuous F2 :=
    (H.continuous q).comp ((continuous_pi fun r => continuous_apply r.castSucc.castSucc).prodMk
      ((continuous_inr.comp (continuous_apply (Fin.last q.1).castSucc)).prodMk
        (continuous_inr.comp (continuous_apply (Fin.last (q.1 + 1))))))
  have hT2 : ∫ x, unionSumBOAtGlobal k H q (q.1 + 2) x ∂(prodStratumMeasure μ L b (q.1 + 2)) =
      (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q *
          (L ^ 2 * ∫ x, ∫ y, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
            (∏ r : Fin q.1, b (sphereDot (Q r) y)) * b (sphereDot x y) *
              H.val q Q (Sum.inr x, Sum.inr y) ∂μ ∂μ)
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
    rw [integral_prodStratumMeasure μ hL hb_meas hb0 (q.1 + 2)]
    set pairs : Finset (Fin (q.1 + 2) × Fin (q.1 + 2)) :=
      Finset.univ.filter fun p => p.1 ≠ p.2
    let termPair : (Fin (q.1 + 2) × Fin (q.1 + 2)) → (Fin (q.1 + 2) → Sphere n) → ℝ := fun p x =>
      if hp : p.1 ≠ p.2 then
        let A := ((Finset.univ : Finset (Fin (q.1 + 2))).erase p.1).erase p.2
        let hA : A.card = q.1 := by
          have hp2 : p.2 ∈ (Finset.univ : Finset (Fin (q.1 + 2))).erase p.1 :=
            Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        H.val q (fun r => x (A.orderEmbOfFin hA r)) (Sum.inr (x p.1), Sum.inr (x p.2))
      else 0
    have h_u2_eq : ∀ x : Fin (q.1 + 2) → Sphere n,
        unionSumBOAtGlobal k H q (q.1 + 2) x = ∑ p ∈ pairs, termPair p x := by
      intro x
      unfold unionSumBOAtGlobal
      -- Swap A inside u and v.
      rw [Finset.sum_comm]
      have hswap2 : (∑ u : IdxSlot (q.1 + 2),
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
            ∑ v : IdxSlot (q.1 + 2),
              if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
                if hcard : A.card = q.1 then
                  H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
                else 0
              else 0) =
          ∑ u : IdxSlot (q.1 + 2), ∑ v : IdxSlot (q.1 + 2),
            ∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
              if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
                if hcard : A.card = q.1 then
                  H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
                else 0
              else 0 :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hswap2]
      -- Terms with u = inl () or v = inl () vanish by cardinality.
      have hvanish_card : ∀ (u v : IdxSlot (q.1 + 2)),
          (slotToFinset u ∪ slotToFinset v).card ≤ 1 →
          (∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
            if A ∪ slotToFinset u ∪ slotToFinset v = Finset.univ then
              if hcard : A.card = q.1 then
                H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x u, Sum.map id x v)
              else 0
            else 0) = 0 := by
        intro u v huv
        refine Finset.sum_eq_zero fun A hA => ?_
        rw [Finset.mem_filter] at hA
        have hAc : A.card = q.1 := hA.2
        have hne : A ∪ slotToFinset u ∪ slotToFinset v ≠ Finset.univ := by
          intro heq
          have hc := congr_arg Finset.card heq
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          have hle : (A ∪ slotToFinset u ∪ slotToFinset v).card ≤ A.card + (slotToFinset u ∪ slotToFinset v).card := by
            rw [Finset.union_assoc]
            exact Finset.card_union_le _ _
          omega
        simp only [hne, ↓reduceIte]
      rw [Fintype.sum_sum_type]
      have h_u_inl : (∑ u : Unit, ∑ v : IdxSlot (q.1 + 2),
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
            if A ∪ slotToFinset (Sum.inl u) ∪ slotToFinset v = Finset.univ then
              if hcard : A.card = q.1 then
                H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x (Sum.inl u), Sum.map id x v)
              else 0
            else 0) = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v _ =>
        hvanish_card (Sum.inl ()) v (by cases v <;> simp [slotToFinset])
      rw [h_u_inl, zero_add]
      have h_v_split : ∀ i : Fin (q.1 + 2),
          (∑ v : IdxSlot (q.1 + 2),
            ∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
              if A ∪ slotToFinset (Sum.inr i) ∪ slotToFinset v = Finset.univ then
                if hcard : A.card = q.1 then
                  H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x (Sum.inr i), Sum.map id x v)
                else 0
              else 0) =
          ∑ j : Fin (q.1 + 2), termPair (i, j) x := by
        intro i
        rw [Fintype.sum_sum_type]
        have h_v_inl : (∑ v : Unit,
            ∑ A ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1),
              if A ∪ slotToFinset (Sum.inr i) ∪ slotToFinset (Sum.inl v) = Finset.univ then
                if hcard : A.card = q.1 then
                  H.val q (fun r => x (A.orderEmbOfFin hcard r)) (Sum.map id x (Sum.inr i), Sum.map id x (Sum.inl v))
                else 0
              else 0) = 0 := Finset.sum_eq_zero fun _ _ =>
          hvanish_card (Sum.inr i) (Sum.inl ()) (by simp [slotToFinset])
        rw [h_v_inl, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          have hv0 := hvanish_card (Sum.inr i) (Sum.inr i) (by simp [slotToFinset])
          rw [hv0]; simp [termPair]
        · set A0 := ((Finset.univ : Finset (Fin (q.1 + 2))).erase i).erase j
          have hj_in : j ∈ (Finset.univ : Finset (Fin (q.1 + 2))).erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          have hA0_card : A0.card = q.1 := by
            rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            omega
          have hA0_mem : A0 ∈ (Finset.univ : Finset (Finset (Fin (q.1 + 2)))).filter (fun A => A.card = q.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0_card⟩
          rw [Finset.sum_eq_single A0]
          · have hunion : A0 ∪ slotToFinset (Sum.inr i) ∪ slotToFinset (Sum.inr j) = Finset.univ := by
              ext r; simp only [A0, slotToFinset, Finset.mem_union, Finset.mem_erase,
                Finset.mem_singleton, Finset.mem_univ, iff_true]
              by_cases hrj : r = j
              · right; exact hrj
              · by_cases hri : r = i
                · left; right; exact hri
                · left; left; exact ⟨hrj, hri, trivial⟩
            simp only [hunion, ↓reduceIte, hA0_card, ↓reduceDIte, Sum.map_inr]
            dsimp only [termPair]
            rw [dif_pos hij]
          · intro A hA hAne
            rw [Finset.mem_filter] at hA
            have hAc : A.card = q.1 := hA.2
            have hne_u : A ∪ slotToFinset (Sum.inr i) ∪ slotToFinset (Sum.inr j) ≠ Finset.univ := by
              intro heq
              have hcard_u : (A ∪ ({i, j} : Finset (Fin (q.1 + 2)))).card = q.1 + 2 := by
                have hrew : A ∪ ({i, j} : Finset (Fin (q.1 + 2))) =
                    A ∪ slotToFinset (Sum.inr i) ∪ slotToFinset (Sum.inr j) := by
                  ext r; simp [slotToFinset, or_assoc]
                rw [hrew, heq, Finset.card_univ, Fintype.card_fin]
              have hdisj : Disjoint A ({i, j} : Finset (Fin (q.1 + 2))) := by
                by_contra hnd
                rw [Finset.not_disjoint_iff] at hnd
                obtain ⟨r, hrA, hrij⟩ := hnd
                have hinter : 1 ≤ (A ∩ {i, j}).card := Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨hrA, hrij⟩⟩
                have hadd := Finset.card_union_add_card_inter A ({i, j} : Finset (Fin (q.1 + 2)))
                have hp2 : ({i, j} : Finset (Fin (q.1 + 2))).card = 2 := Finset.card_pair hij
                omega
              have hAeq : A = A0 := by
                ext r
                simp only [A0, Finset.mem_erase, Finset.mem_univ, and_true]
                constructor
                · intro hrA
                  have hnot : r ∉ ({i, j} : Finset (Fin (q.1 + 2))) :=
                    Finset.disjoint_left.mp hdisj hrA
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  exact ⟨hnot.2, hnot.1⟩
                · rintro ⟨hrj, hri⟩
                  have hrmem : r ∈ A ∪ slotToFinset (Sum.inr i) ∪ slotToFinset (Sum.inr j) :=
                    heq ▸ Finset.mem_univ r
                  simp only [slotToFinset, Finset.mem_union, Finset.mem_singleton] at hrmem
                  tauto
              exact hAne hAeq
            simp only [hne_u, ↓reduceIte]
          · intro h; exact absurd hA0_mem h
      simp_rw [h_v_split]
      rw [← Finset.sum_product']
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro p _ hp
      have heq : p.1 = p.2 := by
        by_contra hne
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
      simp only [termPair, heq, ne_eq, not_true_eq_false, ↓reduceDIte]
    simp_rw [h_u2_eq, Finset.mul_sum]
    have h_int_sum : ∫ x, (∑ p ∈ pairs, pairProd b x * termPair p x) ∂(Measure.pi fun _ : Fin (q.1 + 2) => μ) =
        ∑ p ∈ pairs, ∫ x, pairProd b x * termPair p x ∂(Measure.pi fun _ : Fin (q.1 + 2) => μ) := by
      refine integral_finsetSum pairs fun p hp => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hcont_p : Continuous (termPair p) := by
        have hcardp : (((Finset.univ : Finset (Fin (q.1 + 2))).erase p.1).erase p.2).card = q.1 := by
          have hp2 : p.2 ∈ (Finset.univ : Finset (Fin (q.1 + 2))).erase p.1 :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        have hrew : termPair p = fun x =>
            H.val q (fun r : Fin q.1 =>
              x ((((Finset.univ : Finset (Fin (q.1 + 2))).erase p.1).erase p.2).orderEmbOfFin hcardp r))
              (Sum.inr (x p.1), Sum.inr (x p.2)) := by
          ext x; dsimp only [termPair]; rw [dif_pos hne]
        rw [hrew]
        have hpi : Continuous (fun x : Fin (q.1 + 2) → Sphere n =>
            fun r : Fin q.1 =>
              x ((((Finset.univ : Finset (Fin (q.1 + 2))).erase p.1).erase p.2).orderEmbOfFin hcardp r)) :=
          continuous_pi fun r => continuous_apply _
        have hpair : Continuous (fun x : Fin (q.1 + 2) → Sphere n =>
            ((Sum.inr (x p.1) : Slot n), (Sum.inr (x p.2) : Slot n))) :=
          ((continuous_inr (X := Unit)).comp (continuous_apply p.1)).prodMk
            ((continuous_inr (X := Unit)).comp (continuous_apply p.2))
        exact (H.continuous q).comp (hpi.prodMk hpair)
      obtain ⟨Bp, hBp⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_p.continuousOn
      exact hpi_int (termPair p) Bp hcont_p.aestronglyMeasurable
        (fun x => by simpa [Real.norm_eq_abs] using hBp x (Set.mem_univ x))
    rw [h_int_sum]
    -- Every p ∈ pairs has the same integral ∫ pairProd * F2 by permutation σ_p.
    have hterm_p : ∀ p ∈ pairs,
        ∫ x, pairProd b x * termPair p x ∂(Measure.pi fun _ : Fin (q.1 + 2) => μ) =
        ∫ y, pairProd b y * F2 y ∂(Measure.pi fun _ : Fin (q.1 + 2) => μ) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      set A := ((Finset.univ : Finset (Fin (q.1 + 2))).erase p.1).erase p.2
      have hp2 : p.2 ∈ (Finset.univ : Finset (Fin (q.1 + 2))).erase p.1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hA : A.card = q.1 := by
        rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      set eA := A.orderEmbOfFin hA
      let fσ : Fin (q.1 + 2) → Fin (q.1 + 2) :=
        Fin.lastCases p.2 (Fin.lastCases p.1 (fun r => eA r))
      have hfσ_inj : Function.Injective fσ := by
        intro a b
        revert a b
        refine Fin.lastCases ?_ (fun a' => ?_) <;> refine Fin.lastCases ?_ (fun b' => ?_)
        · intro _; rfl
        · revert b'; refine Fin.lastCases ?_ (fun s => ?_)
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            exact absurd hab.symm hne
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have hmem := Finset.orderEmbOfFin_mem A hA s
            rw [← hab] at hmem; exact absurd hmem (Finset.notMem_erase p.2 _)
        · revert a'; refine Fin.lastCases ?_ (fun r => ?_)
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            exact absurd hab hne
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have hmem := Finset.orderEmbOfFin_mem A hA r
            rw [hab] at hmem; exact absurd hmem (Finset.notMem_erase p.2 _)
        · revert a' b'; refine Fin.lastCases ?_ (fun r => ?_) <;> refine Fin.lastCases ?_ (fun s => ?_)
          · intro _; rfl
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have hmem := Finset.orderEmbOfFin_mem A hA s
            rw [← hab] at hmem
            exact absurd (Finset.mem_of_mem_erase hmem) (Finset.notMem_erase p.1 _)
          · intro hab; simp only [fσ, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have hmem := Finset.orderEmbOfFin_mem A hA r
            rw [hab] at hmem
            exact absurd (Finset.mem_of_mem_erase hmem) (Finset.notMem_erase p.1 _)
          · intro hab; simp only [fσ, Fin.lastCases_castSucc] at hab
            exact congr_arg (fun z : Fin q.1 => z.castSucc.castSucc) (eA.injective hab)
      let σ : Equiv.Perm (Fin (q.1 + 2)) := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
      have hσ_eq : ∀ x : Fin (q.1 + 2) → Sphere n,
          pairProd b x * termPair p x = pairProd b (x ∘ σ) * F2 (x ∘ σ) := fun x => by
        rw [pairProd_comp_equiv b σ x]
        congr 1
        dsimp only [termPair, F2, Function.comp_apply]
        rw [dif_pos hne]
        have h1 : ∀ r : Fin q.1, σ r.castSucc.castSucc = eA r := fun r => by simp [σ, fσ]
        have h2 : σ (Fin.last q.1).castSucc = p.1 := by simp [σ, fσ]
        have h3 : σ (Fin.last (q.1 + 1)) = p.2 := by simp [σ, fσ]
        simp_rw [h1, h2, h3]; rfl
      simp_rw [hσ_eq]
      exact integral_pi_perm μ σ (fun y => pairProd b y * F2 y)
    rw [Finset.sum_congr rfl hterm_p, Finset.sum_const, nsmul_eq_mul]
    have hpairs_card : (pairs.card : ℝ) = ((q.1 + 2 : ℕ) : ℝ) * ((q.1 + 1 : ℕ) : ℝ) := by
      have hcard : pairs.card = (q.1 + 2) * (q.1 + 1) := by
        have h1 : pairs = Finset.univ.biUnion fun i : Fin (q.1 + 2) =>
            ((Finset.univ : Finset (Fin (q.1 + 2))).erase i).image (fun j => (i, j)) := by
          ext ⟨i, j⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          exact ⟨fun hij => ⟨i, j, ⟨hij.symm, trivial⟩, rfl, rfl⟩,
            fun ⟨i', j', ⟨hji, _⟩, hi, hj⟩ => by subst hi; subst hj; exact hji.symm⟩
        rw [h1, Finset.card_biUnion]
        · have hterm : ∀ i : Fin (q.1 + 2),
              (((Finset.univ : Finset (Fin (q.1 + 2))).erase i).image (fun j => (i, j))).card =
                q.1 + 1 := fun i => by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            simp
          simp [hterm]
        · intro i₁ _ i₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨j₁, _, rfl⟩ := hp1
          obtain ⟨j₂, _, h⟩ := hp2
          exact hne (Prod.mk.inj h).1.symm
      rw [hcard, Nat.cast_mul]
    rw [hpairs_card]
    -- Peel off the last two coordinates of ∫ pairProd * F2 via integral_pi_snoc twice.
    obtain ⟨BF2, hBF2⟩ := isCompact_univ.exists_bound_of_continuousOn hF2_cont.continuousOn
    have hF2_int : Integrable (fun y => pairProd b y * F2 y) (Measure.pi fun _ : Fin (q.1 + 2) => μ) :=
      hpi_int F2 BF2 hF2_cont.aestronglyMeasurable (fun y => by simpa [Real.norm_eq_abs] using hBF2 y (Set.mem_univ y))
    rw [integral_pi_snoc μ _ hF2_int]
    have hF2_mid_int : Integrable (fun y1 : Fin (q.1 + 1) → Sphere n =>
        ∫ z : Sphere n, pairProd b (Fin.snoc y1 z) * F2 (Fin.snoc y1 z) ∂μ)
        (Measure.pi fun _ : Fin (q.1 + 1) => μ) := by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (q.1 + 2) => μ) (Fin.last (q.1 + 1))).symm
      have he_eq : ∀ p : Sphere n × (Fin (q.1 + 1) → Sphere n),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q.1 + 2) => Sphere n) (Fin.last (q.1 + 1))).symm p =
            Fin.snoc p.2 p.1 := fun ⟨z, y1⟩ => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [MeasurableEquiv.piFinSuccAbove]
        · simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
      have hprod_int : Integrable (fun p : Sphere n × (Fin (q.1 + 1) → Sphere n) =>
          pairProd b (Fin.snoc p.2 p.1) * F2 (Fin.snoc p.2 p.1))
          (μ.prod (Measure.pi fun _ : Fin (q.1 + 1) => μ)) := by
        have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding).mpr hF2_int
        exact h1.congr (Filter.Eventually.of_forall fun p =>
          congr_arg (fun y => pairProd b y * F2 y) (he_eq p))
      exact hprod_int.integral_prod_right
    rw [integral_pi_snoc μ _ hF2_mid_int]
    have hfac2 : (L ^ (q.1 + 2) / (Nat.factorial (q.1 + 2) : ℝ)) *
        (((q.1 + 2 : ℕ) : ℝ) * ((q.1 + 1 : ℕ) : ℝ)) =
        (L ^ q.1 / (Nat.factorial q.1 : ℝ)) * L ^ 2 := by
      have hpow : L ^ (q.1 + 2) = L ^ q.1 * L ^ 2 := by rw [pow_add]
      have hfact : (Nat.factorial (q.1 + 2) : ℝ) =
          ((q.1 + 2 : ℕ) : ℝ) * ((q.1 + 1 : ℕ) : ℝ) * (Nat.factorial q.1 : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, mul_assoc]
      rw [hpow, hfact]
      have hq2 : ((q.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hq1 : ((q.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfq : (Nat.factorial q.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q.1)
      field_simp [hq2, hq1, hfq]
    rw [← mul_assoc, hfac2, mul_assoc, ← integral_const_mul]
    congr 1; congr 1; ext Q
    have h_inner2 : (∫ y : Sphere n, ∫ z : Sphere n,
        pairProd b (Fin.snoc (Fin.snoc Q y) z) * F2 (Fin.snoc (Fin.snoc Q y) z) ∂μ ∂μ) =
        pairProd b Q * ∫ y : Sphere n, ∫ z : Sphere n,
          (∏ r : Fin q.1, b (sphereDot (Q r) y)) * (∏ r : Fin q.1, b (sphereDot (Q r) z)) *
            b (sphereDot y z) * H.val q Q (Sum.inr y, Sum.inr z) ∂μ ∂μ := by
      have heq_yz : ∀ y z : Sphere n,
          pairProd b (Fin.snoc (Fin.snoc Q y) z) * F2 (Fin.snoc (Fin.snoc Q y) z) =
            pairProd b Q * ((∏ r : Fin q.1, b (sphereDot (Q r) y)) *
              (∏ r : Fin q.1, b (sphereDot (Q r) z)) * b (sphereDot y z) *
              H.val q Q (Sum.inr y, Sum.inr z)) := fun y z => by
        rw [pairProd_snoc_snoc]
        have hF2_val : F2 (Fin.snoc (Fin.snoc Q y) z) = H.val q Q (Sum.inr y, Sum.inr z) := by
          dsimp only [F2]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hF2_val]; ring
      simp_rw [heq_yz, integral_const_mul]
    rw [h_inner2]; ring
  -- Combine hT0, hT1, hT2!
  rw [hT0, hT1, hT2]
  have hint_Q0 : Integrable (fun Q : Fin q.1 → Sphere n => pairProd b Q *
      (∑ u : IdxSlot q.1, ∑ v : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.map id Q v)))
      (Measure.pi fun _ : Fin q.1 => μ) := by
    have hc : Continuous (fun Q : Fin q.1 → Sphere n =>
        ∑ u : IdxSlot q.1, ∑ v : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.map id Q v)) := by
      have hmap : ∀ w : IdxSlot q.1, Continuous (fun Q : Fin q.1 → Sphere n => Sum.map id Q w) := fun w => by
        cases w with | inl _ => exact continuous_const | inr r => exact continuous_inr.comp (continuous_apply r)
      exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
        (H.continuous q).comp (continuous_id.prodMk ((hmap u).prodMk (hmap v)))
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hpi_int _ B0 hc.aestronglyMeasurable (fun Q => by simpa [Real.norm_eq_abs] using hB0 Q (Set.mem_univ Q))
  have hint_Q1 : Integrable (fun Q : Fin q.1 → Sphere n => pairProd b Q *
      (L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
            (∑ v : IdxSlot q.1, H.val q Q (Sum.inr x, Sum.map id Q v)) ∂μ)
      + L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
            (∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr x)) ∂μ)
      + L * (∫ x, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
            H.val q Q (Sum.inr x, Sum.inr x) ∂μ)))
      (Measure.pi fun _ : Fin q.1 => μ) := by
    -- Equals L * ∫ z, pairProd b (Fin.snoc Q z) * F1 (Fin.snoc Q z) ∂μ which is integrable by Fubini.
    obtain ⟨BF1, hBF1⟩ := isCompact_univ.exists_bound_of_continuousOn hF1_cont.continuousOn
    have hF1_int : Integrable (fun y => pairProd b y * F1 y) (Measure.pi fun _ : Fin (q.1 + 1) => μ) :=
      hpi_int F1 BF1 hF1_cont.aestronglyMeasurable (fun y => by simpa [Real.norm_eq_abs] using hBF1 y (Set.mem_univ y))
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (q.1 + 1) => μ) (Fin.last q.1)).symm
    have he_eq : ∀ p : Sphere n × (Fin q.1 → Sphere n),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q.1 + 1) => Sphere n) (Fin.last q.1)).symm p =
          Fin.snoc p.2 p.1 := fun ⟨z, Q⟩ => by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove]
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
    have hprod_int : Integrable (fun p : Sphere n × (Fin q.1 → Sphere n) =>
        pairProd b (Fin.snoc p.2 p.1) * F1 (Fin.snoc p.2 p.1))
        (μ.prod (Measure.pi fun _ : Fin q.1 => μ)) := by
      have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding).mpr hF1_int
      exact h1.congr (Filter.Eventually.of_forall fun p =>
        congr_arg (fun y => pairProd b y * F1 y) (he_eq p))
    have hbase := hprod_int.integral_prod_right.const_mul L
    refine hbase.congr (Filter.Eventually.of_forall fun Q => ?_)
    let w : Sphere n → ℝ := fun z => ∏ r : Fin q.1, b (sphereDot (Q r) z)
    have hw_meas : Measurable w := Finset.measurable_prod _ fun r _ =>
      hb_meas.comp (continuous_sphereDot.comp (continuous_const.prodMk continuous_id)).measurable
    have hw_bd : ∀ z, 0 ≤ w z ∧ w z ≤ C ^ q.1 := fun z =>
      ⟨Finset.prod_nonneg fun _ _ => hb0 _,
       (Finset.prod_le_prod₀ (fun _ _ => hb0 _) (fun _ _ => hbC _)).trans (by simp)⟩
    have hint_w : ∀ (g : Sphere n → ℝ), Continuous g → Integrable (fun z => w z * g z) μ := fun g hg => by
      obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
      refine Integrable.of_bound (hw_meas.mul hg.measurable).aestronglyMeasurable
        (C ^ q.1 * max Bg 0) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bd z).1]
      exact mul_le_mul (hw_bd z).2 ((show |g z| ≤ Bg by simpa [Real.norm_eq_abs] using hBg z (Set.mem_univ z)).trans (le_max_left _ _))
        (abs_nonneg _) (pow_nonneg hC q.1)
    have h1 := hint_w (fun z => ∑ v : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v))
      (continuous_finsetSum Finset.univ fun v _ =>
        (H.continuous q).comp (continuous_const.prodMk ((continuous_inr (X := Unit)).prodMk continuous_const)))
    have h2 := hint_w (fun z => ∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr z))
      (continuous_finsetSum Finset.univ fun u _ =>
        (H.continuous q).comp (continuous_const.prodMk (continuous_const.prodMk (continuous_inr (X := Unit)))))
    have h3 := hint_w (fun z => H.val q Q (Sum.inr z, Sum.inr z))
      ((H.continuous q).comp (continuous_const.prodMk
        ((continuous_inr (X := Unit)).prodMk (continuous_inr (X := Unit)))))
    have heq_z : (fun z => pairProd b (Fin.snoc Q z) * F1 (Fin.snoc Q z)) =
        fun z => pairProd b Q *
          (w z * (∑ v : IdxSlot q.1, H.val q Q (Sum.inr z, Sum.map id Q v)) +
           w z * (∑ u : IdxSlot q.1, H.val q Q (Sum.map id Q u, Sum.inr z)) +
           w z * H.val q Q (Sum.inr z, Sum.inr z)) := by
      ext z; rw [pairProd_snoc]; dsimp only [F1, w]; simp only [Fin.init_snoc, Fin.snoc_last]; ring
    dsimp only
    have hadd1 := integral_add h1 h2
    have hadd2 := integral_add (h1.add h2) h3
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [heq_z, integral_const_mul, hadd2, hadd1]; ring
  have hint_Q2 : Integrable (fun Q : Fin q.1 → Sphere n => pairProd b Q *
      (L ^ 2 * ∫ x, ∫ y, (∏ r : Fin q.1, b (sphereDot (Q r) x)) *
        (∏ r : Fin q.1, b (sphereDot (Q r) y)) * b (sphereDot x y) *
          H.val q Q (Sum.inr x, Sum.inr y) ∂μ ∂μ))
      (Measure.pi fun _ : Fin q.1 => μ) := by
    obtain ⟨BF2, hBF2⟩ := isCompact_univ.exists_bound_of_continuousOn hF2_cont.continuousOn
    have hF2_int : Integrable (fun y => pairProd b y * F2 y) (Measure.pi fun _ : Fin (q.1 + 2) => μ) :=
      hpi_int F2 BF2 hF2_cont.aestronglyMeasurable (fun y => by simpa [Real.norm_eq_abs] using hBF2 y (Set.mem_univ y))
    have hmp2 := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (q.1 + 2) => μ) (Fin.last (q.1 + 1))).symm
    have he2 : ∀ p : Sphere n × (Fin (q.1 + 1) → Sphere n),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q.1 + 2) => Sphere n) (Fin.last (q.1 + 1))).symm p =
          Fin.snoc p.2 p.1 := fun ⟨z, y1⟩ => by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove]
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
    have hmid_p : Integrable (fun p : Sphere n × (Fin (q.1 + 1) → Sphere n) =>
        pairProd b (Fin.snoc p.2 p.1) * F2 (Fin.snoc p.2 p.1))
        (μ.prod (Measure.pi fun _ : Fin (q.1 + 1) => μ)) :=
      ((hmp2.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding).mpr hF2_int).congr
        (Filter.Eventually.of_forall fun p => congr_arg (fun y => pairProd b y * F2 y) (he2 p))
    have hmid : Integrable (fun y1 : Fin (q.1 + 1) → Sphere n =>
        ∫ z : Sphere n, pairProd b (Fin.snoc y1 z) * F2 (Fin.snoc y1 z) ∂μ)
        (Measure.pi fun _ : Fin (q.1 + 1) => μ) := hmid_p.integral_prod_right
    have hmp1 := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (q.1 + 1) => μ) (Fin.last q.1)).symm
    have he1 : ∀ p : Sphere n × (Fin q.1 → Sphere n),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q.1 + 1) => Sphere n) (Fin.last q.1)).symm p =
          Fin.snoc p.2 p.1 := fun ⟨y, Q⟩ => by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove]
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
    have hbase_p : Integrable (fun p : Sphere n × (Fin q.1 → Sphere n) =>
        ∫ z : Sphere n, pairProd b (Fin.snoc (Fin.snoc p.2 p.1) z) * F2 (Fin.snoc (Fin.snoc p.2 p.1) z) ∂μ)
        (μ.prod (Measure.pi fun _ : Fin q.1 => μ)) :=
      ((hmp1.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ _).symm.measurableEmbedding).mpr hmid).congr
        (Filter.Eventually.of_forall fun p =>
          congr_arg (fun y1 => ∫ z : Sphere n, pairProd b (Fin.snoc y1 z) * F2 (Fin.snoc y1 z) ∂μ) (he1 p))
    have hbase := hbase_p.integral_prod_right.const_mul (L ^ 2)
    refine hbase.congr (Filter.Eventually.of_forall fun Q => ?_)
    have heq_yz : ∀ y z : Sphere n,
        pairProd b (Fin.snoc (Fin.snoc Q y) z) * F2 (Fin.snoc (Fin.snoc Q y) z) =
          pairProd b Q * ((∏ r : Fin q.1, b (sphereDot (Q r) y)) *
            (∏ r : Fin q.1, b (sphereDot (Q r) z)) * b (sphereDot y z) *
            H.val q Q (Sum.inr y, Sum.inr z)) := fun y z => by
      rw [pairProd_snoc_snoc]
      have hF2_val : F2 (Fin.snoc (Fin.snoc Q y) z) = H.val q Q (Sum.inr y, Sum.inr z) := by
        dsimp only [F2]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hF2_val]; ring
    dsimp only
    simp_rw [heq_yz, integral_const_mul]; ring
  have haddQ1 := integral_add hint_Q0 hint_Q1
  have haddQ2 := integral_add (hint_Q0.add hint_Q1) hint_Q2
  dsimp only [Pi.add_apply] at haddQ1 haddQ2
  rw [← mul_add, ← mul_add, ← haddQ1, ← haddQ2]
  congr 1; congr 1; ext Q
  unfold anchoredFunctional; dsimp only; ring

/-- Exact combinatorial disintegration (Section 3, eq. (5)) for any `LocalBOKernel n s k` restricted to
independent anchors and admissible slots `I_1(Q)`: integrating Bekker–de Oliveira Filho's
union-sum operator against the product stratum measures `λ_m` equals the anchor-averaged
`anchoredFunctional`. -/
theorem bo_product_anchored_eq {n k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0)
    (H : LocalBOKernel n s k) :
    (∑ m : Fin (k + 1), ∫ x, unionSumBO k H m.1 x ∂(prodStratumMeasure μ L b m.1)) =
      ∑ q : Fin (k - 1), (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q * anchoredFunctional μ L b Q (H.val q Q)
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
  obtain ⟨G, hG⟩ := H.exists_global_ext
  have hglob := bo_product_anchored_eq_global hk μ hL hC hb_meas hb_bounds G
  have hlhs : (∑ m : Fin (k + 1), ∫ x, unionSumBO k H m.1 x ∂(prodStratumMeasure μ L b m.1)) =
      ∑ m : Fin (k + 1), ∫ x, unionSumBOGlobal k G m.1 x ∂(prodStratumMeasure μ L b m.1) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (prodStratumMeasure_compl_indep μ hb_gt m.1)] with x hx
    have hx' : x ∈ IndepTupleSet n s m.1 := by simpa using hx
    unfold unionSumBO unionSumBOGlobal unionSumBOAt unionSumBOAtGlobal
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h1 hcard
    · exact (hG q _ (indepTupleSet_orderEmb hx' A hcard) _
        (admissibleBOSlots_of_indep hx' A hcard u) _
        (admissibleBOSlots_of_indep hx' A hcard v)).symm
    · rfl
    · rfl
  have hrhs : (∑ q : Fin (k - 1), (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q * anchoredFunctional μ L b Q (G.val q Q)
          ∂(Measure.pi fun _ : Fin q.1 => μ)) =
      ∑ q : Fin (k - 1), (L ^ q.1 / (Nat.factorial q.1 : ℝ)) *
        ∫ Q : Fin q.1 → Sphere n, pairProd b Q * anchoredFunctional μ L b Q (H.val q Q)
          ∂(Measure.pi fun _ : Fin q.1 => μ) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    dsimp only
    by_cases hQ : Q ∈ IndepTupleSet n s q.1
    · congr 1
      exact anchoredFunctional_congr_on_admissible μ hb_gt Q (hG q Q hQ)
    · rw [pairProd_eq_zero_of_not_indep hb_gt hQ, zero_mul, zero_mul]
  rw [hlhs, hglob, hrhs]

/-- **Product-measure feasibility for Bekker–de Oliveira Filho's `k`-point SDP** (Section 3):
under `L * ρ * C ^ q ≤ 1` for all `q < k - 1`, the product stratum measures `prodStratumMeasure`
are feasible in `boVal`, giving `L ≤ boVal`. -/
theorem bo_product_feasible {n k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsmall : ∀ q : Fin (k - 1), L * ρ * C ^ q.1 ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ) :
    BOFeasible n s k (fun m => prodStratumMeasure μ L b m.1) := by
  apply (slot_restriction hk).1
  have hb0 : ∀ t, 0 ≤ b t := fun t => (hb_bounds t).1
  have hbC : ∀ t, b t ≤ C := fun t => (hb_bounds t).2
  refine ⟨fun m => prodStratumMeasure_isFinite μ hL hb_meas hb0 hbC m.1,
    fun m => prodStratumMeasure_compl_indep μ hb_gt m.1,
    prodStratumMeasure_univ_zero μ hL hb_meas hb0,
    fun H => ?_⟩
  rw [bo_product_anchored_eq hk μ hL hC hb_meas hb_bounds hb_gt H]
  refine Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) ?_
  refine integral_nonneg fun Q => ?_
  dsimp only
  by_cases hQ : Q ∈ IndepTupleSet n s q.1
  · refine mul_nonneg (pairProd_nonneg hb0 Q) ?_
    have hcontQ : ContinuousOn (H.val q Q) (AdmissibleBOSlots n s Q ×ˢ AdmissibleBOSlots n s Q) :=
      (H.continuousOn q).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨hQ, hp.1, hp.2⟩)
    exact anchored_psd_nonneg_on μ hlaw hL hρ hC (hsmall q) hb_meas hb_bounds hb_gt hb_bd hspec Q
      hcontQ (H.psd q Q hQ)
  · simp [pairProd_eq_zero_of_not_indep hb_gt hQ]

theorem boVal_ge_of_product {n k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsmall : ∀ q : Fin (k - 1), L * ρ * C ^ q.1 ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ)
    (h_bdd : BddAbove { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal }) :
    L ≤ boVal n s k hk := by
  have hfeas := bo_product_feasible hk μ hlaw hL hρ hC hsmall hb_meas hb_bounds hb_gt hb_bd hspec
  have h1 := prodStratumMeasure_univ_one μ hL hb_meas (fun t => (hb_bounds t).1)
  exact h1.symm.le.trans (le_csSup h_bdd ⟨fun m => prodStratumMeasure μ L b m.1, hfeas, rfl⟩)

/-- **Product-measure feasibility for de Laat et al.'s primal `k`-point SDP** (Section 4):
restricting `prodStratumMeasure` to `m ≥ 1` and rescaling by `1 / L` gives a feasible solution
in `dlPrimalVal` of objective `1 + L`. -/
theorem dl_product_feasible {n k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    {ν : Measure ℝ} (hlaw : (μ.prod μ).map (fun p : Sphere n × Sphere n => sphereDot p.1 p.2) = ν)
    {L ρ C : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsmall : ∀ q : Fin (k - 1), L * ρ * C ^ q.1 ≤ 1)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_bounds : ∀ t, 0 ≤ b t ∧ b t ≤ C)
    (hb_gt : ∀ t > s, b t = 0) (hb_int1 : ∫ t, b t ∂ν = 1)
    (hb_bd : ∃ M, ∀ t, |b t| ≤ M)
    (hspec : ‖kernelOp μ hlaw b hb_meas hb_bd - constProj μ hlaw‖ ≤ ρ) :
    ∃ Λ, DLPrimalFeasible n s k hk Λ ∧ 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal = 1 + L := by
  have hb0 : ∀ t, 0 ≤ b t := fun t => (hb_bounds t).1
  have hbo := bo_product_feasible hk μ hlaw hL.le hρ hC hsmall hb_meas hb_bounds hb_gt hb_bd hspec
  let Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n) := fun m =>
    if m.1 = 0 then 0 else ENNReal.ofReal (1 / L) • prodStratumMeasure μ L b m.1
  refine ⟨Λ, ?_, ?_⟩
  · refine ⟨?_, ?_, by simp only [Λ, ↓reduceIte], ?_, ?_⟩
    · intro m; dsimp only [Λ]; split_ifs
      · infer_instance
      · have := hbo.1 m
        exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    · intro m; dsimp only [Λ]; split_ifs
      · simp
      · rw [Measure.smul_apply, smul_eq_mul, hbo.2.1 m, mul_zero]
    · simp only [Λ, Nat.one_ne_zero, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / L),
        prodStratumMeasure_univ_one μ hL.le hb_meas hb0]
      field_simp [hL.ne']
    · intro H
      let H_ext : BOKernel n s k := H.toBO
      have hbo_nn := hbo.2.2.2 H_ext
      have h_eq_sum : ∀ r : Fin (k + 1), ∀ x : Fin r.1 → Sphere n,
          unionSumBO k H_ext.restrict r.1 x = if 1 ≤ r.1 then unionSumDL k H.restrict r.1 x else 0 := by
        intro r x
        unfold unionSumBO unionSumBOAt unionSumDL
        simp only [BOKernel.restrict, DLKernel.restrict]
        by_cases hr1 : 1 ≤ r.1
        · rw [if_pos hr1]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun A _ => ?_
          rw [Fintype.sum_sum_type]
          have h1 : (∑ u : Unit, ∑ v : IdxSlot r.1,
              if A ∪ slotToFinset (Sum.inl u) ∪ slotToFinset v = Finset.univ then
                if hcard : A.card = q.1 then
                  H_ext.val q (fun i => x (A.orderEmbOfFin hcard i))
                    (Sum.map id x (Sum.inl u), Sum.map id x v)
                else 0
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            split_ifs <;> simp [H_ext, DLKernel.toBO]
          rw [h1, zero_add]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_sum_type]
          have h2 : (∑ v : Unit,
              if A ∪ slotToFinset (Sum.inr u) ∪ slotToFinset (Sum.inl v) = Finset.univ then
                if hcard : A.card = q.1 then
                  H_ext.val q (fun i => x (A.orderEmbOfFin hcard i))
                    (Sum.map id x (Sum.inr u), Sum.map id x (Sum.inl v))
                else 0
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [H_ext, DLKernel.toBO]
          rw [h2, zero_add]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [slotToFinset, H_ext, DLKernel.toBO]
        · rw [if_neg hr1]
          have hr0 : r.1 = 0 := by omega
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun A _ =>
            Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          cases u with
          | inl _ => split_ifs <;> simp [H_ext, DLKernel.toBO]
          | inr i => exact absurd i.2 (by omega)
      have hterm_eq : ∀ r : Fin (k + 1),
          (if 1 ≤ r.1 then ∫ x, unionSumDL k H.restrict r.1 x ∂(Λ r) else 0) =
            (1 / L) * ∫ x, unionSumBO k H_ext.restrict r.1 x ∂(prodStratumMeasure μ L b r.1) := by
        intro r
        simp_rw [h_eq_sum r]
        by_cases hr1 : 1 ≤ r.1
        · simp only [hr1, ↓reduceIte, Λ, show r.1 ≠ 0 by omega, integral_smul_measure,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / L), smul_eq_mul]
        · simp only [hr1, ↓reduceIte, integral_zero, mul_zero]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      exact mul_nonneg (by positivity) hbo_nn
  · simp only [Λ, Nat.reduceEqDiff, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / L),
      prodStratumMeasure_univ_two μ hlaw hL.le hb_meas hb0 hb_int1]
    field_simp [hL.ne']

/-! ### Part 5: Weak duality, BO ≤ dL, and Delsarte upper bound -/

/-- Pairwise weak duality for de Laat et al. programs (3) and (4). -/
theorem dl_pairwise_duality {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)}
    (hprimal : DLPrimalFeasible n s k hk Λ)
    {c : ℝ} {H : DLKernel n s k} (hdual : DLDualFeasible n s k c H) :
    1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal ≤ 1 + c := by
  obtain ⟨hfin, hsupp, _, h1, hpsd⟩ := hprimal
  have hnonneg := hpsd H
  have hg_ex : ∀ q : Fin (k - 1), ∃ g : C((Fin q.1 → Sphere n) × (Sphere n × Sphere n), ℝ),
      ∀ p ∈ DLKernelDomain n s q.1, g p = H.val q p.1 p.2 := fun q => by
    let f_sub : C(DLKernelDomain n s q.1, ℝ) :=
      ⟨fun p => H.val q p.1.1 p.1.2, (H.restrict.continuousOn q).domRestrict⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isClosed_dlKernelDomain n s q.1) f_sub
    exact ⟨g, fun p hp => congrArg (fun φ => φ ⟨p, hp⟩) hg⟩
  choose g hg using hg_ex
  have hle_m : ∀ m : Fin (k + 1),
      (if 1 ≤ m.1 then ∫ x, unionSumDL k H.restrict m.1 x ∂(Λ m) else 0) ≤
        if m.1 = 1 then c * (Λ m Set.univ).toReal
        else if m.1 = 2 then (-2 : ℝ) * (Λ m Set.univ).toReal
        else 0 := by
    intro m
    have := hfin m
    by_cases hm1 : 1 ≤ m.1
    · rw [if_pos hm1]
      let uGlob : (Fin m.1 → Sphere n) → ℝ := fun x =>
        ∑ q : Fin (k - 1),
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin m.1))).filter (fun A => A.card = q.1),
            ∑ u : Fin m.1, ∑ v : Fin m.1,
              if A ∪ ({u} : Finset (Fin m.1)) ∪ ({v} : Finset (Fin m.1)) = Finset.univ then
                if hcard : A.card = q.1 then
                  g q (fun r => x (A.orderEmbOfFin hcard r), (x u, x v))
                else 0
              else 0
      have hcont_u : Continuous uGlob := by
        refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun A _ =>
          continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
        split_ifs with h1' hcard
        · have hpi : Continuous (fun x : Fin m.1 → Sphere n => fun r => x (A.orderEmbOfFin hcard r)) :=
            continuous_pi fun r => continuous_apply _
          have hpair : Continuous (fun x : Fin m.1 → Sphere n => (x u, x v)) :=
            (continuous_apply u).prodMk (continuous_apply v)
          exact (g q).continuous.comp (hpi.prodMk hpair)
        · exact continuous_const
        · exact continuous_const
      obtain ⟨Bu, hBu⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_u.continuousOn
      have hint_g : Integrable uGlob (Λ m) :=
        Integrable.of_bound hcont_u.aestronglyMeasurable Bu
          (Filter.Eventually.of_forall fun x => hBu x (Set.mem_univ x))
      have hae_eq : uGlob =ᵐ[Λ m] unionSumDL k H.restrict m.1 := by
        filter_upwards [ae_iff.mpr (hsupp m)] with x hx
        have hx' : x ∈ IndepTupleSet n s m.1 := by simpa using hx
        unfold unionSumDL
        dsimp only [uGlob]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun A _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs with h1' hcard
        · exact hg q _ ⟨indepTupleSet_orderEmb hx' A hcard,
            admissibleDLSlots_of_indep hx' A hcard u,
            admissibleDLSlots_of_indep hx' A hcard v⟩
        · rfl
        · rfl
      have hint_u : Integrable (unionSumDL k H.restrict m.1) (Λ m) := hint_g.congr hae_eq
      set rhs_c : ℝ := if m.1 = 1 then c else if m.1 = 2 then -2 else 0
      have h_ae : ∀ᵐ x ∂(Λ m), unionSumDL k H.restrict m.1 x ≤ rhs_c := by
        filter_upwards [ae_iff.mpr (hsupp m)] with x hx
        exact hdual m hm1 x (by simpa using hx)
      have hle := integral_mono_ae hint_u (integrable_const rhs_c) h_ae
      have hrhs_eq : ∫ _ : Fin m.1 → Sphere n, rhs_c ∂(Λ m) =
          if m.1 = 1 then c * (Λ m Set.univ).toReal
          else if m.1 = 2 then (-2 : ℝ) * (Λ m Set.univ).toReal
          else 0 := by
        rw [integral_const, smul_eq_mul, Measure.real]
        simp only [rhs_c]
        split_ifs <;> ring
      linarith
    · rw [if_neg hm1]
      have hm0 : m.1 = 0 := by omega
      simp [hm0]
  have hsum_le : (∑ m : Fin (k + 1), if 1 ≤ m.1 then ∫ x, unionSumDL k H.restrict m.1 x ∂(Λ m) else 0) ≤
      c * (Λ ⟨1, by omega⟩ Set.univ).toReal + (-2) * (Λ ⟨2, by omega⟩ Set.univ).toReal := by
    calc (∑ m : Fin (k + 1), if 1 ≤ m.1 then ∫ x, unionSumDL k H.restrict m.1 x ∂(Λ m) else 0)
        ≤ ∑ m : Fin (k + 1), (if m.1 = 1 then c * (Λ m Set.univ).toReal
            else if m.1 = 2 then (-2 : ℝ) * (Λ m Set.univ).toReal else 0) :=
          Finset.sum_le_sum fun m _ => hle_m m
      _ = c * (Λ ⟨1, by omega⟩ Set.univ).toReal + (-2) * (Λ ⟨2, by omega⟩ Set.univ).toReal := by
          have h12 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩ := by intro h; simp at h
          rw [Finset.sum_eq_add ⟨1, by omega⟩ ⟨2, by omega⟩ h12]
          · simp
          · intro m _ hm
            have hne1 : m.1 ≠ 1 := fun h => hm.1 (Fin.ext h)
            have hne2 : m.1 ≠ 2 := fun h => hm.2 (Fin.ext h)
            simp [hne1, hne2]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, mul_one] at hsum_le
  linarith

/-- Weak duality for de Laat et al. programs (3) and (4): `dlPrimalVal ≤ dlDualVal`. -/
theorem dl_weak_duality {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h_primal_ne : { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
      v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal }.Nonempty)
    (h_dual_ne : { v : ℝ | ∃ c H, DLDualFeasible n s k c H ∧ v = 1 + c }.Nonempty) :
    dlPrimalVal n s k hk ≤ dlDualVal n s k := by
  refine csSup_le h_primal_ne ?_
  rintro _ ⟨Λ, hp, rfl⟩
  refine le_csInf h_dual_ne ?_
  rintro _ ⟨c, H, hd, rfl⟩
  exact dl_pairwise_duality hk hp hd

/-- A single Bekker–de Oliveira Filho feasible measure has singleton mass `≤ dlPrimalVal`. -/
theorem bo_single_le_dl_primal {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {Λ : ∀ m : Fin (k + 1), Measure (Fin m.1 → Sphere n)} (hbo : BOFeasible n s k Λ)
    (h_dl_bdd : BddAbove { v : ℝ | ∃ Λ', DLPrimalFeasible n s k hk Λ' ∧
      v = 1 + 2 * (Λ' ⟨2, by omega⟩ Set.univ).toReal })
    (h_dl_ge1 : ∃ Λ', DLPrimalFeasible n s k hk Λ') :
    (Λ ⟨1, by omega⟩ Set.univ).toReal ≤ dlPrimalVal n s k hk := by
  obtain ⟨hfin, hsupp, h0, hpsd⟩ := hbo
  set m : ℝ := (Λ ⟨1, by omega⟩ Set.univ).toReal
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  by_cases hm0 : m = 0
  · rw [hm0]
    obtain ⟨Λ₀, hΛ₀⟩ := h_dl_ge1
    have h1 : (1 : ℝ) ≤ 1 + 2 * (Λ₀ ⟨2, by omega⟩ Set.univ).toReal := by
      linarith [ENNReal.toReal_nonneg (a := Λ₀ ⟨2, by omega⟩ Set.univ)]
    exact le_trans (by norm_num) (h1.trans (le_csSup h_dl_bdd ⟨Λ₀, hΛ₀, rfl⟩))
  have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
  let f : Slot n → ℝ := Sum.elim (fun _ => -m) (fun _ => 1)
  have hf_cont : Continuous f := continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩
  let H_test : BOKernel n s k :=
    { val := fun q _ uv => if q.1 = 0 then f uv.1 * f uv.2 else 0
      continuousOn := fun q => by
        by_cases hq : q.1 = 0
        · simp only [hq, ↓reduceIte]
          exact (((hf_cont.comp continuous_fst).comp continuous_snd).mul
            ((hf_cont.comp continuous_snd).comp continuous_snd)).continuousOn
        · simp only [hq, ↓reduceIte]; exact continuousOn_const
      perm_inv := fun _ _ _ _ _ _ => rfl
      psd := fun q _ _ => by
        by_cases hq : q.1 = 0
        · simp only [hq, ↓reduceIte]
          refine ⟨fun u _ v _ => mul_comm _ _, fun r x c _ => ?_⟩
          have : (∑ i : Fin r, ∑ j : Fin r, c i * c j * (f (x i) * f (x j))) =
              (∑ i : Fin r, c i * f (x i)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]; exact sq_nonneg _
        · simp only [hq, ↓reduceIte]
          exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩ }
  have htest_nn := hpsd H_test
  have h_eval : ∀ r : Fin (k + 1), ∀ x : Fin r.1 → Sphere n,
      unionSumBO k H_test.restrict r.1 x =
        if r.1 = 0 then m ^ 2
        else if r.1 = 1 then 1 - 2 * m
        else if r.1 = 2 then 2
        else 0 := by
    intro r x
    unfold unionSumBO
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k - 1))]
    · unfold unionSumBOAt
      simp only [BOKernel.restrict]
      have h0mem : (∅ : Finset (Fin r.1)) ∈
          (Finset.univ : Finset (Finset (Fin r.1))).filter (fun A => A.card = 0) := by simp
      rw [Finset.sum_eq_single (∅ : Finset (Fin r.1))]
      · simp only [Finset.card_empty, ↓reduceDIte, H_test, ↓reduceIte, Finset.empty_union]
        rcases r with ⟨rval, hrlt⟩
        match rval with
        | 0 =>
          simp only [↓reduceIte, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
            add_zero, Finset.univ_unique, Finset.sum_singleton, slotToFinset, Sum.map_inl, f,
            Sum.elim_inl]
          have h0u : (∅ : Finset (Fin 0)) = Finset.univ := rfl
          simp only [h0u, Finset.union_idempotent, ↓reduceIte]; ring
        | 1 =>
          simp only [Nat.one_ne_zero, ↓reduceIte, Fintype.sum_sum_type,
            Fintype.sum_unique, slotToFinset, Sum.map_inl, Sum.map_inr, f, Sum.elim_inl, Sum.elim_inr]
          have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
          have hun : ({default} : Finset (Fin 1)) = Finset.univ := by decide
          simp only [Finset.empty_union, Finset.union_empty, Finset.union_idempotent, hne, hun, ↓reduceIte]
          ring
        | 2 =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, Fintype.sum_sum_type, Fin.sum_univ_two,
            Fintype.sum_unique, slotToFinset, Sum.map_inl, Sum.map_inr, f, Sum.elim_inl, Sum.elim_inr]
          have h1 : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
          have h2 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
          have h3 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
          have h4 : ({0} ∪ {1} : Finset (Fin 2)) = Finset.univ := by decide
          have h5 : ({1} ∪ {0} : Finset (Fin 2)) = Finset.univ := by decide
          simp only [Finset.empty_union, Finset.union_empty, Finset.union_idempotent,
            h1, h2, h3, h4, h5, ↓reduceIte]
          norm_num
        | r' + 3 =>
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            show r' + 3 ≠ 1 by omega, show r' + 3 ≠ 2 by omega]
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          have hcard : (slotToFinset u ∪ slotToFinset v).card ≤ 2 := by
            calc (slotToFinset u ∪ slotToFinset v).card
                ≤ (slotToFinset u).card + (slotToFinset v).card := Finset.card_union_le _ _
              _ ≤ 1 + 1 := add_le_add (by cases u <;> simp [slotToFinset]) (by cases v <;> simp [slotToFinset])
              _ = 2 := by norm_num
          have hne : slotToFinset u ∪ slotToFinset v ≠ Finset.univ := by
            intro heq
            have := congr_arg Finset.card heq
            simp only [Finset.card_univ, Fintype.card_fin] at this
            omega
          simp [hne]
      · intro A hA hAne
        rw [Finset.mem_filter] at hA
        exact absurd (Finset.card_eq_zero.mp hA.2) hAne
      · intro h; exact absurd h0mem h
    · intro q _ hq
      unfold unionSumBOAt
      simp only [BOKernel.restrict]
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hq0 : q.1 ≠ 0 := fun h => hq (Fin.ext h)
      split_ifs <;> simp [H_test, hq0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad : m ^ 2 ≤ m + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal := by
    have hsum : (∑ r : Fin (k + 1), ∫ x, unionSumBO k H_test.restrict r.1 x ∂(Λ r)) =
        m ^ 2 * (Λ ⟨0, by omega⟩ Set.univ).toReal +
        (1 - 2 * m) * (Λ ⟨1, by omega⟩ Set.univ).toReal +
        2 * (Λ ⟨2, by omega⟩ Set.univ).toReal := by
      have hterm : ∀ r : Fin (k + 1), ∫ x, unionSumBO k H_test.restrict r.1 x ∂(Λ r) =
          if r.1 = 0 then m ^ 2 * (Λ r Set.univ).toReal
          else if r.1 = 1 then (1 - 2 * m) * (Λ r Set.univ).toReal
          else if r.1 = 2 then 2 * (Λ r Set.univ).toReal
          else 0 := fun r => by
        have := hfin r
        simp_rw [h_eval r]
        rw [integral_const, smul_eq_mul, Measure.real]
        split_ifs <;> ring
      simp_rw [hterm]
      have h01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have h02 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩ := by intro h; simp at h
      have h12 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩ := by intro h; simp at h
      let S3 : Finset (Fin (k + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S3)]
      · rw [Finset.sum_insert (by simp [S3, h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
        simp; ring
      · intro r _ hr
        simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hne0 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
        have hne1 : r.1 ≠ 1 := fun h => hr.2.1 (Fin.ext h)
        have hne2 : r.1 ≠ 2 := fun h => hr.2.2 (Fin.ext h)
        simp [hne0, hne1, hne2]
    rw [hsum, h0, mul_one] at htest_nn
    dsimp only [m] at htest_nn ⊢
    nlinarith
  let Λ' : ∀ r : Fin (k + 1), Measure (Fin r.1 → Sphere n) := fun r =>
    if r.1 = 0 then 0 else ENNReal.ofReal (1 / m) • Λ r
  have hΛ'_feas : DLPrimalFeasible n s k hk Λ' := by
    refine ⟨?_, ?_, by simp only [Λ', ↓reduceIte], ?_, ?_⟩
    · intro r; dsimp only [Λ']
      split_ifs
      · infer_instance
      · have := hfin r
        exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    · intro r; dsimp only [Λ']
      split_ifs
      · simp
      · rw [Measure.smul_apply, smul_eq_mul, hsupp r, mul_zero]
    · simp only [Λ', Nat.one_ne_zero, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / m)]
      have hm_eq : (Λ ⟨1, by omega⟩ Set.univ).toReal = m := rfl
      rw [hm_eq]; field_simp [hm_pos.ne']
    · intro H
      let H_ext : BOKernel n s k := H.toBO
      have hbo_nn := hpsd H_ext
      have h_eq_sum : ∀ r : Fin (k + 1), ∀ x : Fin r.1 → Sphere n,
          unionSumBO k H_ext.restrict r.1 x = if 1 ≤ r.1 then unionSumDL k H.restrict r.1 x else 0 := by
        intro r x
        unfold unionSumBO unionSumBOAt unionSumDL
        simp only [BOKernel.restrict, DLKernel.restrict]
        by_cases hr1 : 1 ≤ r.1
        · rw [if_pos hr1]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun A _ => ?_
          rw [Fintype.sum_sum_type]
          have h1 : (∑ u : Unit, ∑ v : IdxSlot r.1,
              if A ∪ slotToFinset (Sum.inl u) ∪ slotToFinset v = Finset.univ then
                if hcard : A.card = q.1 then
                  H_ext.val q (fun i => x (A.orderEmbOfFin hcard i))
                    (Sum.map id x (Sum.inl u), Sum.map id x v)
                else 0
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            split_ifs <;> simp [H_ext, DLKernel.toBO]
          rw [h1, zero_add]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_sum_type]
          have h2 : (∑ v : Unit,
              if A ∪ slotToFinset (Sum.inr u) ∪ slotToFinset (Sum.inl v) = Finset.univ then
                if hcard : A.card = q.1 then
                  H_ext.val q (fun i => x (A.orderEmbOfFin hcard i))
                    (Sum.map id x (Sum.inr u), Sum.map id x (Sum.inl v))
                else 0
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [H_ext, DLKernel.toBO]
          rw [h2, zero_add]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [slotToFinset, H_ext, DLKernel.toBO]
        · rw [if_neg hr1]
          have hr0 : r.1 = 0 := by omega
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun A _ =>
            Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          cases u with
          | inl _ => split_ifs <;> simp [H_ext, DLKernel.toBO]
          | inr i => exact absurd i.2 (by omega)
      have hterm_eq : ∀ r : Fin (k + 1),
          (if 1 ≤ r.1 then ∫ x, unionSumDL k H.restrict r.1 x ∂(Λ' r) else 0) =
            (1 / m) * ∫ x, unionSumBO k H_ext.restrict r.1 x ∂(Λ r) := by
        intro r
        simp_rw [h_eq_sum r]
        by_cases hr1 : 1 ≤ r.1
        · simp only [hr1, ↓reduceIte, Λ', show r.1 ≠ 0 by omega, integral_smul_measure,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / m), smul_eq_mul]
        · simp only [hr1, ↓reduceIte, integral_zero, mul_zero]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      exact mul_nonneg (by positivity) hbo_nn
  have hobj_ge : m ≤ 1 + 2 * (Λ' ⟨2, by omega⟩ Set.univ).toReal := by
    simp only [Λ', Nat.reduceEqDiff, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / m)]
    have h1 : m * m ≤ m * (1 + 2 * ((1 / m) * (Λ ⟨2, by omega⟩ Set.univ).toReal)) := by
      have hcalc : m * (1 + 2 * ((1 / m) * (Λ ⟨2, by omega⟩ Set.univ).toReal)) =
          m + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal := by field_simp [hm_pos.ne']
      rw [hcalc, ← sq]; exact hquad
    exact le_of_mul_le_mul_left h1 hm_pos
  exact hobj_ge.trans (le_csSup h_dl_bdd ⟨Λ', hΛ'_feas, rfl⟩)

/-- Any Bekker–de Oliveira Filho feasible measure satisfies `m ≤ dlPrimalVal` (Section 4,
lines 277–280). -/
theorem bo_le_dl_primal {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h_bo_ne : { v : ℝ | ∃ Λ, BOFeasible n s k Λ ∧ v = (Λ ⟨1, by omega⟩ Set.univ).toReal }.Nonempty)
    (h_dl_bdd : BddAbove { v : ℝ | ∃ Λ, DLPrimalFeasible n s k hk Λ ∧
      v = 1 + 2 * (Λ ⟨2, by omega⟩ Set.univ).toReal })
    (h_dl_ge1 : ∃ Λ, DLPrimalFeasible n s k hk Λ) :
    boVal n s k hk ≤ dlPrimalVal n s k hk := by
  refine csSup_le h_bo_ne ?_
  rintro _ ⟨Λ, hbo, rfl⟩
  exact bo_single_le_dl_primal hk hbo h_dl_bdd h_dl_ge1

/-- Any feasible Delsarte polynomial yields a feasible dual solution in de Laat et al. (4)
with the same objective `g(1)` (Section 4, lines 274–276). -/
theorem dl_dual_feasible_of_delsartePoly {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {P : ℕ → ℝ → ℝ}
    (hP_cont : ∀ j, Continuous (P j))
    (hP0 : ∀ t, P 0 t = 1)
    (hP_one : ∀ j, P j 1 = 1)
    (hP_psd : ∀ j, IsPSDKernel (fun p : Sphere n × Sphere n => P j (sphereDot p.1 p.2)))
    {d : ℕ} {a : ℕ → ℝ} (ha : IsDelsartePoly s P d a) :
    ∃ c H, DLDualFeasible n s k c H ∧ 1 + c = ∑ j ∈ Finset.range (d + 1), a j := by
  obtain ⟨ha0, ha_nn, _, ha_le⟩ := ha
  let g : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (d + 1), a j * P j t
  let c : ℝ := ∑ j ∈ Finset.Icc 1 d, a j
  have hg1 : g 1 = 1 + c := by
    simp only [g, c]
    rw [Finset.sum_range_succ']
    simp only [ha0, hP_one, mul_one, one_mul]
    have hIcc : ∑ j ∈ Finset.range d, a (j + 1) = ∑ j ∈ Finset.Icc 1 d, a j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
      · intro i _ j _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hIcc, add_comm]
  have hsum_eq : ∑ j ∈ Finset.range (d + 1), a j = 1 + c := by
    rw [← hg1]
    simp only [g, hP_one, mul_one]
  let H : DLKernel n s k :=
    { val := fun q _ xy => if q.1 = 0 then ∑ j ∈ Finset.Icc 1 d, a j * P j (sphereDot xy.1 xy.2) else 0
      continuousOn := fun q => by
        by_cases hq : q.1 = 0
        · simp only [hq, ↓reduceIte]
          exact (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((hP_cont j).comp (continuous_sphereDot.comp continuous_snd))).continuousOn
        · simp only [hq, ↓reduceIte]; exact continuousOn_const
      perm_inv := fun _ _ _ _ _ _ => rfl
      psd := fun q _ _ => by
        by_cases hq : q.1 = 0
        · simp only [hq, ↓reduceIte]
          refine ⟨fun u _ v _ => Finset.sum_congr rfl fun j _ => by rw [sphereDot_symm], fun r x w _ => ?_⟩
          have hswap : (∑ i : Fin r, ∑ l : Fin r, w i * w l *
              ∑ j ∈ Finset.Icc 1 d, a j * P j (sphereDot (x i) (x l))) =
              ∑ j ∈ Finset.Icc 1 d, a j *
                (∑ i : Fin r, ∑ l : Fin r, w i * w l * P j (sphereDot (x i) (x l))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun l _ => by rw [sphereDot_symm (x l) (x i)]; ring
          rw [hswap]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn j) ((hP_psd j).2 r x w)
        · simp only [hq, ↓reduceIte]
          exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩ }
  have hfeas : DLDualFeasible n s k c H := by
    intro m hm1 x hx
    unfold unionSumDL
    simp only [DLKernel.restrict]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k - 1))]
    · have h0mem : (∅ : Finset (Fin m.1)) ∈
          (Finset.univ : Finset (Finset (Fin m.1))).filter (fun A => A.card = 0) := by simp
      rw [Finset.sum_eq_single (∅ : Finset (Fin m.1))]
      · simp only [Finset.card_empty, ↓reduceDIte, H, ↓reduceIte, Finset.empty_union]
        have hgm1 : ∀ t, (∑ j ∈ Finset.Icc 1 d, a j * P j t) = g t - 1 := fun t => by
          simp only [g]
          rw [Finset.sum_range_succ']
          simp only [ha0, hP0 t, mul_one]
          have hIcc : ∑ j ∈ Finset.range d, a (j + 1) * P (j + 1) t =
              ∑ j ∈ Finset.Icc 1 d, a j * P j t := by
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
            · intro i _ j _ h; omega
            · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j _; rfl
          linarith
        rcases m with ⟨mval, hmlt⟩
        match mval with
        | 0 => dsimp at hm1; omega
        | 1 =>
          simp only [↓reduceIte, Fin.sum_univ_one]
          have hun : ({(0 : Fin 1)} ∪ {0} : Finset (Fin 1)) = Finset.univ := by decide
          simp only [hun, ↓reduceIte, sphereDot_self, hP_one, mul_one]; exact le_refl c
        | 2 =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, Fin.sum_univ_two]
          have h00 : ({(0 : Fin 2)} ∪ {0} : Finset (Fin 2)) ≠ Finset.univ := by decide
          have h11 : ({(1 : Fin 2)} ∪ {1} : Finset (Fin 2)) ≠ Finset.univ := by decide
          have h01 : ({(0 : Fin 2)} ∪ {1} : Finset (Fin 2)) = Finset.univ := by decide
          have h10 : ({(1 : Fin 2)} ∪ {0} : Finset (Fin 2)) = Finset.univ := by decide
          simp only [h00, h11, h01, h10, ↓reduceIte, zero_add, add_zero, hgm1]
          have hdot01 : sphereDot (x 0) (x 1) ∈ Set.Icc (-1 : ℝ) s :=
            ⟨(sphereDot_mem_Icc (x 0) (x 1)).1, hx 0 1 (by decide : (0 : Fin 2) ≠ 1)⟩
          have hdot10 : sphereDot (x 1) (x 0) ∈ Set.Icc (-1 : ℝ) s :=
            ⟨(sphereDot_mem_Icc (x 1) (x 0)).1, hx 1 0 (by decide : (1 : Fin 2) ≠ 0)⟩
          have hle01 := ha_le _ hdot01
          have hle10 := ha_le _ hdot10
          linarith
        | m' + 3 =>
          simp only [show m' + 3 ≠ 1 by omega, show m' + 3 ≠ 2 by omega, ↓reduceIte]
          have hzero : ∀ u v : Fin (m' + 3),
              ({u} ∪ {v} : Finset (Fin (m' + 3))) ≠ Finset.univ := fun u v heq => by
            have hcard := congr_arg Finset.card heq
            simp only [Finset.card_univ, Fintype.card_fin] at hcard
            have hle : ({u} ∪ {v} : Finset (Fin (m' + 3))).card ≤ 2 :=
              (Finset.card_union_le _ _).trans (by norm_num)
            omega
          simp only [hzero, ↓reduceIte, Finset.sum_const_zero, le_refl]
      · intro A hA hAne
        rw [Finset.mem_filter] at hA
        exact absurd (Finset.card_eq_zero.mp hA.2) hAne
      · intro h; exact absurd h0mem h
    · intro q _ hq
      have hq0 : q.1 ≠ 0 := fun h => hq (Fin.ext h)
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      split_ifs <;> simp [H, hq0]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨c, H, hfeas, hsum_eq.symm⟩

/-- Any feasible Delsarte polynomial gives a feasible dual solution in de Laat et al. (4)
with the same objective `g(1)` (Section 4, lines 274–276). -/
theorem dl_dual_le_delsartePoly {n : ℕ} {s : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {P : ℕ → ℝ → ℝ}
    (hP_cont : ∀ j, Continuous (P j))
    (hP0 : ∀ t, P 0 t = 1)
    (hP_one : ∀ j, P j 1 = 1)
    (hP_psd : ∀ j, IsPSDKernel (fun p : Sphere n × Sphere n => P j (sphereDot p.1 p.2)))
    (h_dual_bdd : BddBelow { v : ℝ | ∃ c H, DLDualFeasible n s k c H ∧ v = 1 + c })
    (h_poly_ne : { v : ℝ | ∃ d a, IsDelsartePoly s P d a ∧
      v = ∑ j ∈ Finset.range (d + 1), a j }.Nonempty) :
    dlDualVal n s k ≤ delsartePolyVal s P := by
  refine le_csInf h_poly_ne ?_
  rintro _ ⟨d, a, ha, rfl⟩
  obtain ⟨c, H, hfeas, hobj⟩ := dl_dual_feasible_of_delsartePoly hk hP_cont hP0 hP_one hP_psd ha
  rw [← hobj]
  exact csInf_le h_dual_bdd ⟨c, H, hfeas, rfl⟩

end KissingSDP
