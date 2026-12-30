import Graham
import RealPlane
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Measure conventions in Section 3.

This module formally bridges the Std-only definitions in `Graham.lean` over `ℝ`
to Mathlib's Borel measurability, 3D Lebesgue measure `MeasureTheory.volume`, and
the angular placement space `ℂ × (-π, π)`:

1. `borel_iff_measurableSet`: `Graham.Borel s ↔ MeasurableSet s` on `Plane ℝ = ℝ × ℝ`.
2. `regular_iff_measurable`: `Graham.regular c ↔ Measurable c` for `c : Colouring ℝ`.
3. `null_iff_volume_eq_zero`: `Graham.Null A ↔ MeasureTheory.volume {x : (ℝ × ℝ) × ℝ | A x.1 x.2} = 0`.
4. `mono_null_iff_angle_null`: `Graham.Null (Graham.mono h c)` is equivalent to
   `MeasureTheory.volume` zero of monochromatic plus-sign placements `(p, θ) ∈ Plane ℝ × (-π, π)`
   (and equivalently `(x, θ) ∈ ℂ × (-π, π)` or `ℂ × [0, 2π)`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Graham.MeasureBridge

/-! ### 1. Equivalence of `Graham.Borel` and Mathlib `MeasurableSet` on `Plane ℝ` -/

private lemma borel_of_isOpen (U : Set (Plane ℝ)) (hU : IsOpen U) :
    Graham.Borel (fun p => p ∈ U) := by
  let boxOf (q : ℚ × ℚ × ℚ × ℚ) : Set (Plane ℝ) :=
    {p : Plane ℝ | (q.1 : ℝ) < p.1 ∧ p.1 < (q.2.1 : ℝ) ∧
      (q.2.2.1 : ℝ) < p.2 ∧ p.2 < (q.2.2.2 : ℝ)}
  let good : Set (ℚ × ℚ × ℚ × ℚ) := {q | boxOf q ⊆ U}
  have hUnion : U = ⋃ q ∈ good, boxOf q := by
    ext p
    simp only [mem_iUnion, exists_prop, good, mem_ofPred_eq]
    constructor
    · intro hp
      rw [Metric.isOpen_iff] at hU
      obtain ⟨r, hr, hball⟩ := hU p hp
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p.1 - r < p.1 by linarith)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p.1 < p.1 + r by linarith)
      obtain ⟨q₃, hq₃a, hq₃b⟩ := exists_rat_btwn (show p.2 - r < p.2 by linarith)
      obtain ⟨q₄, hq₄a, hq₄b⟩ := exists_rat_btwn (show p.2 < p.2 + r by linarith)
      refine ⟨(q₁, q₂, q₃, q₄), fun x hx => hball ?_, hq₁b, hq₂a, hq₃b, hq₄a⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, abs_lt]
      exact ⟨⟨by linarith [hx.1, hq₁a], by linarith [hx.2.1, hq₂b]⟩,
             ⟨by linarith [hx.2.2.1, hq₃a], by linarith [hx.2.2.2, hq₄b]⟩⟩
    · rintro ⟨q, hsub, hmem⟩
      exact hsub hmem
  have hEmpty : Graham.Borel (fun p : Plane ℝ => False) := by
    have heq : (fun p : Plane ℝ => False) =
        (fun p : Plane ℝ => (0 : ℝ) < p.1 ∧ p.1 < 0 ∧ (0 : ℝ) < p.2 ∧ p.2 < 0) := by
      ext p; simp; intro h1 h2; linarith
    rw [heq]
    exact Graham.Borel.box 0 0 0 0
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ × ℚ × ℚ)
  let f : ℕ → Plane ℝ → Prop := fun n p =>
    if e n ∈ good then p ∈ boxOf (e n) else False
  have hf : ∀ n, Graham.Borel (f n) := by
    intro n
    by_cases h : e n ∈ good
    · simp only [f, h, ite_true]
      exact Graham.Borel.box ((e n).1 : ℝ) ((e n).2.1 : ℝ) ((e n).2.2.1 : ℝ) ((e n).2.2.2 : ℝ)
    · simp only [f, h, ite_false]
      exact hEmpty
  have heqU : (fun p : Plane ℝ => p ∈ U) = (fun p => ∃ n, f n p) := by
    ext p
    rw [hUnion]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, hq, hp⟩
      obtain ⟨n, rfl⟩ := he q
      refine ⟨n, ?_⟩
      simp only [f, hq, ite_true]
      exact hp
    · rintro ⟨n, hn⟩
      by_cases h : e n ∈ good
      · simp only [f, h, ite_true] at hn
        exact ⟨e n, h, hn⟩
      · simp only [f, h, ite_false] at hn
  rw [heqU]
  exact Graham.Borel.union f hf

/-- `Graham.Borel` on `Plane ℝ` agrees identically with Mathlib's `MeasurableSet`. -/
theorem borel_iff_measurableSet (s : Set (Plane ℝ)) :
    Graham.Borel (fun p => p ∈ s) ↔ MeasurableSet s := by
  constructor
  · intro h
    suffices ∀ P : Plane ℝ → Prop, Graham.Borel P → MeasurableSet {p : Plane ℝ | P p} by
      exact this (fun p => p ∈ s) h
    intro P hP
    induction hP with
    | box a b c d =>
      have hopen : IsOpen {p : Plane ℝ | a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d} := by
        have h1 : IsOpen {p : Plane ℝ | a < p.1} := isOpen_lt continuous_const continuous_fst
        have h2 : IsOpen {p : Plane ℝ | p.1 < b} := isOpen_lt continuous_fst continuous_const
        have h3 : IsOpen {p : Plane ℝ | c < p.2} := isOpen_lt continuous_const continuous_snd
        have h4 : IsOpen {p : Plane ℝ | p.2 < d} := isOpen_lt continuous_snd continuous_const
        exact h1.inter (h2.inter (h3.inter h4))
      exact hopen.measurableSet
    | compl _ ih =>
      exact ih.compl
    | union f _ ih =>
      have heq : {p : Plane ℝ | ∃ n, f n p} = ⋃ n, {p : Plane ℝ | f n p} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion ih
  · intro hs
    let mBorel : MeasurableSpace (Plane ℝ) := {
      MeasurableSet' := fun t => Graham.Borel (fun p => p ∈ t)
      measurableSet_empty := by
        have heq : (fun p : Plane ℝ => p ∈ (∅ : Set (Plane ℝ))) =
            (fun p => (0 : ℝ) < p.1 ∧ p.1 < 0 ∧ (0 : ℝ) < p.2 ∧ p.2 < 0) := by
          ext p; simp; intro h1 h2; linarith
        rw [heq]
        exact Graham.Borel.box 0 0 0 0
      measurableSet_compl := fun t ht => Graham.Borel.compl ht
      measurableSet_iUnion := fun f hf => by
        have heq : (fun p : Plane ℝ => p ∈ ⋃ n, f n) = (fun p => ∃ n, p ∈ f n) := by
          ext p; simp
        rw [heq]
        exact Graham.Borel.union (fun n p => p ∈ f n) hf
    }
    have hle : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) ≤ mBorel := by
      rw [@BorelSpace.measurable_eq (ℝ × ℝ) _ Prod.instMeasurableSpace Prod.borelSpace]
      exact MeasurableSpace.generateFrom_le (fun U hU => borel_of_isOpen U hU)
    exact hle s hs

/-- `Graham.regular` on `Colouring ℝ` is equivalent to Mathlib Borel `Measurable`. -/
theorem regular_iff_measurable (c : Colouring ℝ) :
    Graham.regular c ↔ Measurable c := by
  constructor
  · intro h
    refine fun s _ => ?_
    have hpre : c ⁻¹' s = ⋃ k ∈ s, {p : Plane ℝ | c p = k} := by
      ext p; simp
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable s) fun k _ =>
      (borel_iff_measurableSet {p : Plane ℝ | c p = k}).mp (h k)
  · intro h k
    exact (borel_iff_measurableSet {p : Plane ℝ | c p = k}).mpr (h (measurableSet_singleton k))

/-! ### 2. Equivalence of `Graham.Null` and 3D Lebesgue `volume = 0` -/

private lemma graham_volume_eq_sum (s : ℕ → ℝ) (n : ℕ) :
    Graham.volume s n = ∑ k ∈ Finset.range n, s k * s k * s k := by
  induction n with
  | zero => simp [Graham.volume]
  | succ n ih =>
    simp [Graham.volume, Finset.sum_range_succ, ih]

private lemma volume_openCube (a b d s : ℝ) (hs : 0 < s) :
    MeasureTheory.volume
      (((Ioo a (a + s)) ×ˢ (Ioo b (b + s))) ×ˢ (Ioo d (d + s))) =
      ENNReal.ofReal (s * s * s) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ioo, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (mul_nonneg hs.le hs.le)]

private lemma volume_halfOpenCube (a b d s : ℝ) (hs : 0 < s) :
    MeasureTheory.volume
      (((Ico a (a + s)) ×ˢ (Ico b (b + s))) ×ˢ (Ico d (d + s))) =
      ENNReal.ofReal (s * s * s) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (mul_nonneg hs.le hs.le)]

/-- Half-open dyadic cube of scale `2^{-k}` at integer coordinates `(i, j, m)`. -/
private def dyadicCube (k : ℕ) (i j m : ℤ) : Set ((ℝ × ℝ) × ℝ) :=
  let s : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  ((Ico ((i : ℝ) * s) (((i : ℝ) + 1) * s)) ×ˢ (Ico ((j : ℝ) * s) (((j : ℝ) + 1) * s))) ×ˢ
    (Ico ((m : ℝ) * s) (((m : ℝ) + 1) * s))

private def dyadicClosed (k : ℕ) (i j m : ℤ) : Set ((ℝ × ℝ) × ℝ) :=
  let s : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  ((Icc ((i : ℝ) * s) (((i : ℝ) + 1) * s)) ×ˢ (Icc ((j : ℝ) * s) (((j : ℝ) + 1) * s))) ×ˢ
    (Icc ((m : ℝ) * s) (((m : ℝ) + 1) * s))

private lemma dyadicCube_subset_closed (k : ℕ) (i j m : ℤ) :
    dyadicCube k i j m ⊆ dyadicClosed k i j m := by
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨hz1, hz2⟩⟩
  exact ⟨⟨⟨hx1, hx2.le⟩, ⟨hy1, hy2.le⟩⟩, ⟨hz1, hz2.le⟩⟩

private lemma dyadicCube_volume (k : ℕ) (i j m : ℤ) :
    MeasureTheory.volume (dyadicCube k i j m) =
      ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ))) ^ 3) := by
  let s : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hs : 0 < s := by positivity
  have h1 : ∀ t : ℤ, ((t : ℝ) + 1) * s = (t : ℝ) * s + s := fun t => by ring
  change MeasureTheory.volume
    (((Ico ((i : ℝ) * s) (((i : ℝ) + 1) * s)) ×ˢ (Ico ((j : ℝ) * s) (((j : ℝ) + 1) * s))) ×ˢ
      (Ico ((m : ℝ) * s) (((m : ℝ) + 1) * s))) = ENNReal.ofReal (s ^ 3)
  rw [h1 i, h1 j, h1 m, volume_halfOpenCube _ _ _ s hs, pow_three]
  congr 1; ring

private lemma dyadicCube_measurable (k : ℕ) (i j m : ℤ) :
    MeasurableSet (dyadicCube k i j m) :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ico

/-- Unique dyadic index at scale `2^{-k}` containing `x`. -/
private def dyadicIdx (k : ℕ) (x : ℝ) : ℤ := ⌊x * (2 : ℝ) ^ k⌋

private lemma mem_dyadicIco (k : ℕ) (x : ℝ) :
    x ∈ Ico ((dyadicIdx k x : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
            (((dyadicIdx k x : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hinv]
  have h1 : (dyadicIdx k x : ℝ) ≤ x * (2 : ℝ) ^ k := Int.floor_le _
  have h2 : x * (2 : ℝ) ^ k < (dyadicIdx k x : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · exact (mul_inv_le_iff₀ hpos).mpr h1
  · exact (lt_mul_inv_iff₀ hpos).mpr h2

private lemma dyadicIco_eq_of_mem {k : ℕ} {i : ℤ} {x : ℝ}
    (hx : x ∈ Ico ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)))) :
    i = dyadicIdx k x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hinv] at hx
  have h1 : (i : ℝ) ≤ x * (2 : ℝ) ^ k := (mul_inv_le_iff₀ hpos).mp hx.1
  have h2 : x * (2 : ℝ) ^ k < (i : ℝ) + 1 := (lt_mul_inv_iff₀ hpos).mp hx.2
  exact (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm

private lemma dyadicClosed_subset_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {i₁ i₂ : ℤ}
    {x : ℝ} (h1 : x ∈ Ico ((i₁ : ℝ) * (2 : ℝ) ^ (-(k₁ : ℤ))) (((i₁ : ℝ) + 1) * (2 : ℝ) ^ (-(k₁ : ℤ))))
    (h2 : x ∈ Ico ((i₂ : ℝ) * (2 : ℝ) ^ (-(k₂ : ℤ))) (((i₂ : ℝ) + 1) * (2 : ℝ) ^ (-(k₂ : ℤ)))) :
    Icc ((i₂ : ℝ) * (2 : ℝ) ^ (-(k₂ : ℤ))) (((i₂ : ℝ) + 1) * (2 : ℝ) ^ (-(k₂ : ℤ))) ⊆
      Icc ((i₁ : ℝ) * (2 : ℝ) ^ (-(k₁ : ℤ))) (((i₁ : ℝ) + 1) * (2 : ℝ) ^ (-(k₁ : ℤ))) := by
  let d : ℕ := k₂ - k₁
  have hk2 : k₂ = k₁ + d := (Nat.add_sub_of_le hk).symm
  have hpow : (2 : ℝ) ^ (-(k₁ : ℤ)) = ((2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k₂ : ℤ)) := by
    rw [hk2]
    have : (2 : ℝ) ^ (-(k₁ : ℤ)) = (2 : ℝ) ^ (d : ℤ) * (2 : ℝ) ^ (-((k₁ + d : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    simpa using this
  have hs2 : (0 : ℝ) < (2 : ℝ) ^ (-(k₂ : ℤ)) := by positivity
  have hmul_le : ((i₁ * (2 : ℤ) ^ d : ℤ) : ℝ) < (i₂ : ℝ) + 1 := by
    have : (i₁ : ℝ) * (2 : ℝ) ^ (-(k₁ : ℤ)) < ((i₂ : ℝ) + 1) * (2 : ℝ) ^ (-(k₂ : ℤ)) :=
      lt_of_le_of_lt h1.1 h2.2
    rw [hpow] at this
    have : ((i₁ : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k₂ : ℤ)) <
        ((i₂ : ℝ) + 1) * (2 : ℝ) ^ (-(k₂ : ℤ)) := by linarith
    have := lt_of_mul_lt_mul_right this hs2.le
    simpa using this
  have hmul_lt : (i₂ : ℝ) < (((i₁ + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
    have : (i₂ : ℝ) * (2 : ℝ) ^ (-(k₂ : ℤ)) < ((i₁ : ℝ) + 1) * (2 : ℝ) ^ (-(k₁ : ℤ)) :=
      lt_of_le_of_lt h2.1 h1.2
    rw [hpow] at this
    have : (i₂ : ℝ) * (2 : ℝ) ^ (-(k₂ : ℤ)) <
        (((i₁ : ℝ) + 1) * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k₂ : ℤ)) := by linarith
    have := lt_of_mul_lt_mul_right this hs2.le
    simpa using this
  have hInt1 : i₁ * (2 : ℤ) ^ d ≤ i₂ := by
    have : i₁ * (2 : ℤ) ^ d < i₂ + 1 := by exact_mod_cast hmul_le
    omega
  have hInt2 : i₂ + 1 ≤ (i₁ + 1) * (2 : ℤ) ^ d := by
    have : i₂ < (i₁ + 1) * (2 : ℤ) ^ d := by exact_mod_cast hmul_lt
    omega
  have hR1 : (i₁ : ℝ) * (2 : ℝ) ^ d ≤ (i₂ : ℝ) := by exact_mod_cast hInt1
  have hR2 : (i₂ : ℝ) + 1 ≤ ((i₁ : ℝ) + 1) * (2 : ℝ) ^ d := by exact_mod_cast hInt2
  intro y hy
  constructor
  · calc (i₁ : ℝ) * (2 : ℝ) ^ (-(k₁ : ℤ))
        = ((i₁ : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k₂ : ℤ)) := by rw [hpow]; ring
      _ ≤ (i₂ : ℝ) * (2 : ℝ) ^ (-(k₂ : ℤ)) := mul_le_mul_of_nonneg_right hR1 hs2.le
      _ ≤ y := hy.1
  · calc y ≤ ((i₂ : ℝ) + 1) * (2 : ℝ) ^ (-(k₂ : ℤ)) := hy.2
      _ ≤ (((i₁ : ℝ) + 1) * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k₂ : ℤ)) :=
          mul_le_mul_of_nonneg_right hR2 hs2.le
      _ = ((i₁ : ℝ) + 1) * (2 : ℝ) ^ (-(k₁ : ℤ)) := by rw [hpow]; ring

/-- Maximal dyadic cube predicate: closure inside `U` and no strictly larger intersecting dyadic
cube has closure inside `U`. -/
private def selectedDyadic (U : Set ((ℝ × ℝ) × ℝ)) (q : ℕ × ℤ × ℤ × ℤ) : Prop :=
  dyadicClosed q.1 q.2.1 q.2.2.1 q.2.2.2 ⊆ U ∧
  ∀ k' < q.1, ∀ i' j' m' : ℤ,
    (dyadicCube q.1 q.2.1 q.2.2.1 q.2.2.2 ∩ dyadicCube k' i' j' m').Nonempty →
    ¬ dyadicClosed k' i' j' m' ⊆ U

/-- `Graham.Null` is equivalent to 3D Lebesgue `MeasureTheory.volume = 0`. -/
theorem null_iff_volume_eq_zero (A : Plane ℝ → ℝ → Prop) :
    Graham.Null A ↔ MeasureTheory.volume {x : (ℝ × ℝ) × ℝ | A x.1 x.2} = 0 := by
  let S : Set ((ℝ × ℝ) × ℝ) := {x : (ℝ × ℝ) × ℝ | A x.1 x.2}
  constructor
  · intro hNull
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨a, b, d, s, hs, hvol, hcov⟩ := hNull (ε : ℝ) hεR
    let C : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n =>
      ((Ioo (a n) (a n + s n)) ×ˢ (Ioo (b n) (b n + s n))) ×ˢ (Ioo (d n) (d n + s n))
    have hsub : S ⊆ ⋃ n, C n := by
      rintro ⟨⟨x, y⟩, t⟩ hA
      obtain ⟨n, hx1, hx2, hy1, hy2, ht1, ht2⟩ := hcov (x, y) t hA
      exact mem_iUnion.mpr ⟨n, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨ht1, ht2⟩⟩
    calc MeasureTheory.volume S
        ≤ MeasureTheory.volume (⋃ n, C n) := measure_mono hsub
      _ ≤ ∑' n, MeasureTheory.volume (C n) := measure_iUnion_le C
      _ = ∑' n, ENNReal.ofReal (s n * s n * s n) := by
          congr 1; ext n; exact volume_openCube (a n) (b n) (d n) (s n) (hs n)
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity [hs k])]
          rw [← graham_volume_eq_sum]
          exact ENNReal.ofReal_le_ofReal (hvol n)
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  · intro hZero ε hε
    have hlt : MeasureTheory.volume S < ENNReal.ofReal (ε / 16) := by
      rw [hZero]; exact ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨U, hSU, hUopen, hUvol⟩ := S.exists_isOpen_lt_of_lt _ hlt
    let Idx := ℕ × ℤ × ℤ × ℤ
    have hdisj : ∀ q₁ q₂ : Idx, selectedDyadic U q₁ → selectedDyadic U q₂ → q₁ ≠ q₂ →
        Disjoint (dyadicCube q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2)
                 (dyadicCube q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2) := by
      rintro ⟨k₁, i₁, j₁, m₁⟩ ⟨k₂, i₂, j₂, m₂⟩ h1 h2 hne
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_inter
      have hnon : (dyadicCube k₁ i₁ j₁ m₁ ∩ dyadicCube k₂ i₂ j₂ m₂).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hne_inter
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact h2.2 k₁ hlt i₁ j₁ m₁ (by rwa [Set.inter_comm]) h1.1
      · obtain ⟨⟨⟨x, y⟩, z⟩, hx1, hx2⟩ := hnon
        have hi : i₁ = i₂ := (dyadicIco_eq_of_mem hx1.1.1).trans (dyadicIco_eq_of_mem hx2.1.1).symm
        have hj : j₁ = j₂ := (dyadicIco_eq_of_mem hx1.1.2).trans (dyadicIco_eq_of_mem hx2.1.2).symm
        have hm : m₁ = m₂ := (dyadicIco_eq_of_mem hx1.2).trans (dyadicIco_eq_of_mem hx2.2).symm
        exact hne (by simp [hi, hj, hm])
      · exact h1.2 k₂ hgt i₂ j₂ m₂ hnon h2.1
    have hcoverU : ∀ x ∈ U, ∃ q : Idx, selectedDyadic U q ∧
        x ∈ dyadicCube q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      intro x hxU
      have hex : ∃ k : ℕ, dyadicClosed k (dyadicIdx k x.1.1) (dyadicIdx k x.1.2) (dyadicIdx k x.2) ⊆ U := by
        rw [Metric.isOpen_iff] at hUopen
        obtain ⟨r, hr, hball⟩ := hUopen x hxU
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 : ℝ) / 2 < 1)
        refine ⟨k, fun y hy => hball ?_⟩
        have hs_lt : (2 : ℝ) ^ (-(k : ℤ)) < r := by
          simpa [one_div, inv_pow, zpow_neg, zpow_natCast] using hk
        have hx1 := mem_dyadicIco k x.1.1
        have hx2 := mem_dyadicIco k x.1.2
        have hx3 := mem_dyadicIco k x.2
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
        simp only [Real.dist_eq, abs_lt]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
        all_goals linarith [hy.1.1.1, hy.1.1.2, hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2,
          hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
      classical
      let k₀ := Nat.find hex
      have hk₀ : dyadicClosed k₀ (dyadicIdx k₀ x.1.1) (dyadicIdx k₀ x.1.2) (dyadicIdx k₀ x.2) ⊆ U :=
        Nat.find_spec hex
      refine ⟨(k₀, dyadicIdx k₀ x.1.1, dyadicIdx k₀ x.1.2, dyadicIdx k₀ x.2), ⟨hk₀, ?_⟩,
        ⟨⟨mem_dyadicIco k₀ x.1.1, mem_dyadicIco k₀ x.1.2⟩, mem_dyadicIco k₀ x.2⟩⟩
      intro k' hk' i' j' m' hne_int hsub'
      obtain ⟨⟨⟨u, v⟩, w⟩, h1, h2⟩ := hne_int
      have hx_cube : x ∈ dyadicCube k' i' j' m' := by
        have h1' : x.1.1 ∈ Ico ((i' : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) (((i' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ))) := by
          have := dyadicClosed_subset_of_le hk'.le h2.1.1 h1.1.1
          have hlo := (this ⟨(mem_dyadicIco k₀ x.1.1).1, (mem_dyadicIco k₀ x.1.1).2.le⟩).1
          have hhi_eq : ((dyadicIdx k₀ x.1.1 : ℝ) + 1) * (2 : ℝ) ^ (-(k₀ : ℤ)) ≤
              ((i' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ)) :=
            (this ⟨by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k₀ : ℤ)) by positivity], le_rfl⟩).2
          exact ⟨hlo, lt_of_lt_of_le (mem_dyadicIco k₀ x.1.1).2 hhi_eq⟩
        have h2' : x.1.2 ∈ Ico ((j' : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) (((j' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ))) := by
          have := dyadicClosed_subset_of_le hk'.le h2.1.2 h1.1.2
          have hlo := (this ⟨(mem_dyadicIco k₀ x.1.2).1, (mem_dyadicIco k₀ x.1.2).2.le⟩).1
          have hhi_eq : ((dyadicIdx k₀ x.1.2 : ℝ) + 1) * (2 : ℝ) ^ (-(k₀ : ℤ)) ≤
              ((j' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ)) :=
            (this ⟨by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k₀ : ℤ)) by positivity], le_rfl⟩).2
          exact ⟨hlo, lt_of_lt_of_le (mem_dyadicIco k₀ x.1.2).2 hhi_eq⟩
        have h3' : x.2 ∈ Ico ((m' : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) (((m' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ))) := by
          have := dyadicClosed_subset_of_le hk'.le h2.2 h1.2
          have hlo := (this ⟨(mem_dyadicIco k₀ x.2).1, (mem_dyadicIco k₀ x.2).2.le⟩).1
          have hhi_eq : ((dyadicIdx k₀ x.2 : ℝ) + 1) * (2 : ℝ) ^ (-(k₀ : ℤ)) ≤
              ((m' : ℝ) + 1) * (2 : ℝ) ^ (-(k' : ℤ)) :=
            (this ⟨by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k₀ : ℤ)) by positivity], le_rfl⟩).2
          exact ⟨hlo, lt_of_lt_of_le (mem_dyadicIco k₀ x.2).2 hhi_eq⟩
        exact ⟨⟨h1', h2'⟩, h3'⟩
      have hi' : i' = dyadicIdx k' x.1.1 := dyadicIco_eq_of_mem hx_cube.1.1
      have hj' : j' = dyadicIdx k' x.1.2 := dyadicIco_eq_of_mem hx_cube.1.2
      have hm' : m' = dyadicIdx k' x.2 := dyadicIco_eq_of_mem hx_cube.2
      rw [hi', hj', hm'] at hsub'
      exact Nat.find_min hex hk' hsub'
    classical
    obtain ⟨enc, henc⟩ := exists_injective_nat Idx
    -- Decode each `n : ℕ` into `Option Idx` picking the unique selected cube with `enc q = n`.
    let dec : ℕ → Option Idx := fun n =>
      if h : ∃ q : Idx, enc q = n ∧ selectedDyadic U q then some h.choose else none
    have hdec_some : ∀ {n : ℕ} {q : Idx}, dec n = some q → enc q = n ∧ selectedDyadic U q := by
      intro n q hq
      dsimp only [dec] at hq
      split_ifs at hq with hex
      injection hq with heq
      rw [← heq]
      exact hex.choose_spec
    have hdec_enc : ∀ {q : Idx}, selectedDyadic U q → dec (enc q) = some q := by
      intro q hq
      have hex : ∃ q' : Idx, enc q' = enc q ∧ selectedDyadic U q' := ⟨q, rfl, hq⟩
      dsimp only [dec]
      rw [dite_eq_left hex]
      congr 1
      exact henc hex.choose_spec.1
    let tailSide (n : ℕ) : ℝ := (ε / 4) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
    have htail_pos : ∀ n, 0 < tailSide n := fun n => by
      dsimp only [tailSide]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
    have htail_cube (n : ℕ) :
        tailSide n * tailSide n * tailSide n = (ε / 4) * ((1 : ℝ) / 8) ^ (n + 1) := by
      dsimp only [tailSide]
      have h1 : ((ε / 4) ^ ((1 : ℝ) / 3)) ^ 3 = ε / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h2 : ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ 3 = ((1 : ℝ) / 8) ^ (n + 1) := by
        rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
        rw [one_div, inv_pow]
      calc ((ε / 4) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) *
            ((ε / 4) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) *
            ((ε / 4) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
          = ((ε / 4) ^ ((1 : ℝ) / 3)) ^ 3 * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ 3 := by ring
        _ = (ε / 4) * ((1 : ℝ) / 8) ^ (n + 1) := by rw [h1, h2]
    let s : ℕ → ℝ := fun n => match dec n with
      | some q => 2 * (2 : ℝ) ^ (-(q.1 : ℤ))
      | none => tailSide n
    let a : ℕ → ℝ := fun n => match dec n with
      | some q => (q.2.1 : ℝ) * (2 : ℝ) ^ (-(q.1 : ℤ)) - (2 : ℝ) ^ (-(q.1 : ℤ)) / 2
      | none => 0
    let b : ℕ → ℝ := fun n => match dec n with
      | some q => (q.2.2.1 : ℝ) * (2 : ℝ) ^ (-(q.1 : ℤ)) - (2 : ℝ) ^ (-(q.1 : ℤ)) / 2
      | none => 0
    let d : ℕ → ℝ := fun n => match dec n with
      | some q => (q.2.2.2 : ℝ) * (2 : ℝ) ^ (-(q.1 : ℤ)) - (2 : ℝ) ^ (-(q.1 : ℤ)) / 2
      | none => 0
    refine ⟨a, b, d, s, ?_, ?_, ?_⟩
    · intro n
      dsimp only [s]
      cases dec n with
      | some q => positivity
      | none => exact htail_pos n
    · intro n
      rw [graham_volume_eq_sum]
      let Fsel := (Finset.range n).filter (fun k => (dec k).isSome)
      let Fnot := (Finset.range n).filter (fun k => ¬ (dec k).isSome)
      have hsplit : ∑ k ∈ Finset.range n, s k * s k * s k =
          (∑ k ∈ Fsel, s k * s k * s k) + (∑ k ∈ Fnot, s k * s k * s k) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k => (dec k).isSome) _).symm
      rw [hsplit]
      let cubeOf (k : ℕ) : Set ((ℝ × ℝ) × ℝ) := match dec k with
        | some q => dyadicCube q.1 q.2.1 q.2.2.1 q.2.2.2
        | none => ∅
      have hsel_le : ∑ k ∈ Fsel, s k * s k * s k ≤ ε / 2 := by
        have hterm (k : ℕ) (hk : k ∈ Fsel) :
            ENNReal.ofReal (s k * s k * s k / 8) = MeasureTheory.volume (cubeOf k) := by
          have hsome : (dec k).isSome := (Finset.mem_filter.mp hk).2
          rcases Option.isSome_iff_exists.mp hsome with ⟨q, hq⟩
          simp only [s, cubeOf, hq]
          rw [dyadicCube_volume]
          congr 1; ring
        have hvol_le : ENNReal.ofReal (∑ k ∈ Fsel, s k * s k * s k / 8) ≤
            MeasureTheory.volume U := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by
            dsimp only [s]; cases dec k with
            | some q => positivity
            | none => have := htail_pos k; positivity)]
          rw [Finset.sum_congr rfl hterm, ← measure_biUnion_finset]
          · refine measure_mono ?_
            intro x hx
            obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
            have hsome : (dec k).isSome := (Finset.mem_filter.mp hk).2
            rcases Option.isSome_iff_exists.mp hsome with ⟨q, hq⟩
            simp only [cubeOf, hq] at hxk
            exact (hdec_some hq).2.1 (dyadicCube_subset_closed _ _ _ _ hxk)
          · intro k₁ hk₁ k₂ hk₂ hne
            rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk₁).2 with ⟨q₁, hq₁⟩
            rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk₂).2 with ⟨q₂, hq₂⟩
            change Disjoint (cubeOf k₁) (cubeOf k₂)
            simp only [cubeOf, hq₁, hq₂]
            refine hdisj q₁ q₂ (hdec_some hq₁).2 (hdec_some hq₂).2 ?_
            intro heq
            exact hne (by rw [← (hdec_some hq₁).1, ← (hdec_some hq₂).1, heq])
          · intro k _
            dsimp only [cubeOf]
            cases dec k with
            | some q => exact dyadicCube_measurable _ _ _ _
            | none => exact MeasurableSet.empty
        have hle_R : ∑ k ∈ Fsel, s k * s k * s k / 8 ≤ ε / 16 :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hvol_le.trans hUvol.le)
        rw [← Finset.sum_div] at hle_R
        linarith
      have hnot_le : ∑ k ∈ Fnot, s k * s k * s k ≤ ε / 2 := by
        calc ∑ k ∈ Fnot, s k * s k * s k
            = ∑ k ∈ Fnot, (ε / 4) * ((1 : ℝ) / 8) ^ (k + 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hnone : dec k = none := Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hk).2
              simp only [s, hnone]
              exact htail_cube k
          _ ≤ ∑ k ∈ Finset.range n, (ε / 4) * ((1 : ℝ) / 8) ^ (k + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
          _ = (ε / 4) * ((1 : ℝ) / 8) * ∑ k ∈ Finset.range n, ((1 : ℝ) / 8) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ (ε / 4) * ((1 : ℝ) / 8) * (8 / 7) := by
              gcongr
              rw [geom_sum_eq (by norm_num : (1 : ℝ) / 8 ≠ 1)]
              have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ n := by positivity
              have hden : (1 : ℝ) / 8 - 1 = -(7 / 8) := by norm_num
              rw [hden]
              linarith
          _ ≤ ε / 2 := by linarith
      linarith
    · intro p t hA
      have hxU : (p, t) ∈ U := hSU hA
      obtain ⟨q, hqsel, hxq⟩ := hcoverU (p, t) hxU
      refine ⟨enc q, ?_⟩
      simp only [a, b, d, s, hdec_enc hqsel]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(q.1 : ℤ)) := by positivity
      exact ⟨by linarith [hxq.1.1.1], by linarith [hxq.1.1.2],
             by linarith [hxq.1.2.1], by linarith [hxq.1.2.2],
             by linarith [hxq.2.1], by linarith [hxq.2.2]⟩

/-! ### 3. Lipschitz preservation of 3D null sets and stereographic chart bridge -/

/-- If `f : ℝ → ℝ` is `L`-Lipschitz on `J ⊆ ℝ`, then `(p, t) ↦ (p, f t)` maps 3D
Lebesgue null subsets of `ℝ² × J` to 3D Lebesgue null sets. -/
theorem volume_image_snd_eq_zero_of_lipschitzOn {f : ℝ → ℝ} {J : Set ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ t₁ ∈ J, ∀ t₂ ∈ J, |f t₁ - f t₂| ≤ L * |t₁ - t₂|)
    {S : Set ((ℝ × ℝ) × ℝ)} (hSJ : ∀ x ∈ S, x.2 ∈ J) (hS0 : MeasureTheory.volume S = 0) :
    MeasureTheory.volume ((fun x : (ℝ × ℝ) × ℝ => (x.1, f x.2)) '' S) = 0 := by
  have hNull : Graham.Null (fun p t => (p, t) ∈ S) :=
    (null_iff_volume_eq_zero (fun p t => (p, t) ∈ S)).mpr hS0
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hM : (0 : ℝ) < 2 * (L + 1) := by linarith
  obtain ⟨a, b, d, s, hs, hvol, hcov⟩ := hNull ((ε : ℝ) / (2 * (L + 1))) (by positivity)
  let cube (n : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
    ((Ioo (a n) (a n + s n)) ×ˢ (Ioo (b n) (b n + s n))) ×ˢ (Ioo (d n) (d n + s n))
  classical
  let box (n : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
    if h : (S ∩ cube n).Nonempty then
      let t₀ := h.choose.2
      ((Ioo (a n) (a n + s n)) ×ˢ (Ioo (b n) (b n + s n))) ×ˢ
        (Ioo (f t₀ - (L + 1) * s n) (f t₀ + (L + 1) * s n))
    else ∅
  have hsub : (fun x : (ℝ × ℝ) × ℝ => (x.1, f x.2)) '' S ⊆ ⋃ n, box n := by
    rintro _ ⟨⟨⟨x, y⟩, t⟩, hmem, rfl⟩
    obtain ⟨n, hx1, hx2, hy1, hy2, ht1, ht2⟩ := hcov (x, y) t hmem
    have hcube : ((x, y), t) ∈ cube n := ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨ht1, ht2⟩⟩
    have hne : (S ∩ cube n).Nonempty := ⟨((x, y), t), hmem, hcube⟩
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [box, dite_eq_left hne]
    have hchoose := hne.choose_spec
    have htJ : t ∈ J := hSJ _ hmem
    have ht0J : hne.choose.2 ∈ J := hSJ _ hchoose.1
    have hdist : |t - hne.choose.2| < s n := by
      rw [abs_lt]
      exact ⟨by linarith [ht1, hchoose.2.2.2], by linarith [ht2, hchoose.2.2.1]⟩
    have hfdist : |f t - f hne.choose.2| < (L + 1) * s n := by
      have h1 := hf t htJ hne.choose.2 ht0J
      have h2 : L * |t - hne.choose.2| ≤ L * s n := mul_le_mul_of_nonneg_left hdist.le hL
      linarith [hs n]
    rw [abs_lt] at hfdist
    exact ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨by linarith, by linarith⟩⟩
  have hbox_vol : ∀ n, MeasureTheory.volume (box n) ≤
      ENNReal.ofReal (2 * (L + 1) * (s n * s n * s n)) := by
    intro n
    dsimp only [box]
    split_ifs with hne
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Ioo, add_sub_cancel_left]
      have hdiff : f hne.choose.2 + (L + 1) * s n - (f hne.choose.2 - (L + 1) * s n) =
          2 * (L + 1) * s n := by ring
      rw [hdiff, ← ENNReal.ofReal_mul (hs n).le,
        ← ENNReal.ofReal_mul (mul_nonneg (hs n).le (hs n).le)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · simp
  calc MeasureTheory.volume ((fun x : (ℝ × ℝ) × ℝ => (x.1, f x.2)) '' S)
      ≤ MeasureTheory.volume (⋃ n, box n) := measure_mono hsub
    _ ≤ ∑' n, MeasureTheory.volume (box n) := measure_iUnion_le box
    _ ≤ ∑' n, ENNReal.ofReal (2 * (L + 1) * (s n * s n * s n)) :=
        ENNReal.tsum_le_tsum hbox_vol
    _ ≤ ENNReal.ofReal (ε : ℝ) := by
        refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity [hs k])]
        rw [← Finset.mul_sum, ← graham_volume_eq_sum]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left (hvol n) hM.le
        rwa [mul_div_cancel₀ _ hM.ne'] at this
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Stereographic algebraic correspondence for `θ ∈ (-π, π)` and `t = tan(θ/2)`. -/
theorem stereo_trig {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 ∧
    Real.cos θ ≠ -1 ∧
    Real.sin θ = Real.tan (θ / 2) * (1 + Real.cos θ) := by
  have hhalf : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
  have hcos_eq : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have := Real.cos_sq_add_sin_sq θ; nlinarith
  · linarith [sq_pos_of_pos hcos_pos]
  · rw [hcos_eq, hsin_eq, Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']

/-- Inverse stereographic correspondence: if `u² + v² = 1`, `u ≠ -1`, `v = t (1 + u)`,
then `θ = 2 arctan t ∈ (-π, π)` satisfies `cos θ = u` and `sin θ = v`. -/
theorem stereo_inv_trig {u v t : ℝ} (hunit : u * u + v * v = 1) (hne : u ≠ -1)
    (hv : v = t * (1 + u)) :
    2 * Real.arctan t ∈ Ioo (-Real.pi) Real.pi ∧
    Real.cos (2 * Real.arctan t) = u ∧
    Real.sin (2 * Real.arctan t) = v := by
  have hmem : 2 * Real.arctan t ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩
  have h1u_ne : 1 + u ≠ 0 := by intro h; apply hne; linarith
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hu_eq : u = (1 - t ^ 2) / (1 + t ^ 2) := by
    have h1 : (1 + u) * ((1 - u) - t ^ 2 * (1 + u)) = 0 := by
      have : u * u + (t * (1 + u)) * (t * (1 + u)) = 1 := by rw [← hv]; exact hunit
      nlinarith
    have h2 : (1 - u) - t ^ 2 * (1 + u) = 0 := (mul_eq_zero.mp h1).resolve_left h1u_ne
    field_simp [hden.ne']
    linarith
  have hv_eq : v = 2 * t / (1 + t ^ 2) := by
    rw [hv, hu_eq]
    field_simp [hden.ne']
    ring
  have hcos_at : Real.cos (Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := Real.cos_arctan t
  have hsin_at : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := Real.sin_arctan t
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hden.le
  refine ⟨hmem, ?_, ?_⟩
  · rw [Real.cos_two_mul, hcos_at, hu_eq]
    rw [div_pow, one_pow, hsq]
    field_simp [hden.ne']
    ring
  · rw [Real.sin_two_mul, hsin_at, hcos_at, hv_eq]
    have hmul : (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2)) = t / (1 + t ^ 2) := by
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hden.le]
    calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
        = 2 * ((t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))) := by ring
      _ = 2 * (t / (1 + t ^ 2)) := by rw [hmul]
      _ = 2 * t / (1 + t ^ 2) := by ring

/-- Monochromatic plus-sign placements in angle coordinates `(p, θ) ∈ Plane ℝ × (-π, π)`. -/
def monoAngle (h : ℝ) (c : Colouring ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {x | x.2 ∈ Ioo (-Real.pi) Real.pi ∧
    c x.1 = c (x.1.1 + Real.cos x.2, x.1.2 + Real.sin x.2) ∧
    c x.1 = c (x.1.1 - h * Real.sin x.2, x.1.2 + h * Real.cos x.2)}

/-- Monochromatic plus-sign placements in complex coordinates `(z, θ) ∈ ℂ × (-π, π)`. -/
def monoComplex (h : ℝ) (c : Colouring ℝ) : Set (ℂ × ℝ) :=
  {x | x.2 ∈ Ioo (-Real.pi) Real.pi ∧
    let t := Complex.exp (x.2 * Complex.I)
    c (x.1.re, x.1.im) = c ((x.1 + t).re, (x.1 + t).im) ∧
    c (x.1.re, x.1.im) = c ((x.1 + Complex.I * h * t).re, (x.1 + Complex.I * h * t).im)}

private lemma two_arctan_lipschitz (t₁ t₂ : ℝ) :
    |2 * Real.arctan t₁ - 2 * Real.arctan t₂| ≤ 2 * |t₁ - t₂| := by
  have hderiv : ∀ x : ℝ, HasDerivWithinAt (fun s => 2 * Real.arctan s) (2 * (1 / (1 + x ^ 2))) Set.univ x :=
    fun x => ((Real.hasDerivAt_arctan x).const_mul 2).hasDerivWithinAt
  have hbound : ∀ x : ℝ, ‖2 * (1 / (1 + x ^ 2))‖ ≤ 2 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have h2 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => hderiv x) (fun x _ => hbound x) convex_univ (mem_univ t₂) (mem_univ t₁)
  simpa [Real.norm_eq_abs] using h

private lemma tan_half_lipschitzOn (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ₁ ∈ Icc (-Real.pi + 1 / (n + 1 : ℝ)) (Real.pi - 1 / (n + 1 : ℝ)),
      ∀ θ₂ ∈ Icc (-Real.pi + 1 / (n + 1 : ℝ)) (Real.pi - 1 / (n + 1 : ℝ)),
      |Real.tan (θ₁ / 2) - Real.tan (θ₂ / 2)| ≤ L * |θ₁ - θ₂| := by
  let a : ℝ := -Real.pi + 1 / (n + 1 : ℝ)
  let b : ℝ := Real.pi - 1 / (n + 1 : ℝ)
  by_cases hab : b < a
  · refine ⟨0, le_rfl, fun θ₁ h₁ => ?_⟩
    exfalso; linarith [h₁.1, h₁.2]
  push Not at hab
  have hsub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact ⟨by dsimp only [a] at hθ; linarith [hθ.1], by dsimp only [b] at hθ; linarith [hθ.2]⟩
  have hcos_ne : ∀ θ ∈ Icc a b, Real.cos (θ / 2) ≠ 0 := fun θ hθ =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hsub hθ).1], by linarith [(hsub hθ).2]⟩).ne'
  let g : ℝ → ℝ := fun θ => (2 * Real.cos (θ / 2) ^ 2)⁻¹
  have hg_cont : ContinuousOn g (Icc a b) := by
    refine ContinuousOn.inv₀ ?_ (fun θ hθ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hcos_ne θ hθ)))
    exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2)).continuousOn
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  have hL_nn : 0 ≤ g θ₀ := by dsimp only [g]; positivity
  refine ⟨g θ₀, hL_nn, fun θ₁ h₁ θ₂ h₂ => ?_⟩
  have hderiv : ∀ θ ∈ Icc a b, HasDerivWithinAt (fun x => Real.tan (x / 2)) (g θ) (Icc a b) θ := by
    intro θ hθ
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have h2 : HasDerivAt Real.tan (1 / Real.cos (θ / 2) ^ 2) (θ / 2) :=
      Real.hasDerivAt_tan (hcos_ne θ hθ)
    have h3 : HasDerivAt (fun x => Real.tan (x / 2)) (g θ) θ := by
      have hcomp := h2.comp θ h1
      have hge : 1 / Real.cos (θ / 2) ^ 2 * (1 / 2) = g θ := by
        dsimp only [g]; ring
      rwa [hge] at hcomp
    exact h3.hasDerivWithinAt
  have hbound : ∀ θ ∈ Icc a b, ‖g θ‖ ≤ g θ₀ := fun θ hθ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g]; positivity)]
    exact hmax hθ
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc a b) h₂ h₁
  simpa [Real.norm_eq_abs] using h

/-- Stereographic chart bridge: `Graham.Null (Graham.mono h c)` holds if and only if
the angular monochromatic placement set `monoAngle h c` has 3D Lebesgue measure zero. -/
theorem mono_null_iff_angle_null (h : ℝ) (c : Colouring ℝ) :
    Graham.Null (Graham.mono h c) ↔ MeasureTheory.volume (monoAngle h c) = 0 := by
  rw [null_iff_volume_eq_zero]
  let S_stereo : Set ((ℝ × ℝ) × ℝ) := {x | Graham.mono h c x.1 x.2}
  let S_angle : Set ((ℝ × ℝ) × ℝ) := monoAngle h c
  constructor
  · intro hZero
    have hsub : S_angle ⊆ (fun x : (ℝ × ℝ) × ℝ => (x.1, 2 * Real.arctan x.2)) '' S_stereo := by
      rintro ⟨p, θ⟩ ⟨hθ, h1, h2⟩
      obtain ⟨hunit, hne, hsin⟩ := stereo_trig hθ
      refine ⟨(p, Real.tan (θ / 2)), ⟨Real.cos θ, Real.sin θ, hunit, hne, hsin, h1, h2⟩, ?_⟩
      have hhalf : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      ext
      · rfl
      · rfl
      · simp [Real.arctan_tan hhalf.1 hhalf.2]
        ring
    refine measure_mono_null hsub ?_
    exact volume_image_snd_eq_zero_of_lipschitzOn (J := Set.univ) (L := 2) (by norm_num)
      (fun t₁ _ t₂ _ => two_arctan_lipschitz t₁ t₂) (fun _ _ => trivial) hZero
  · intro hZero
    have hcov : S_stereo ⊆ ⋃ n : ℕ, (fun x : (ℝ × ℝ) × ℝ => (x.1, Real.tan (x.2 / 2))) ''
        (S_angle ∩ (Set.univ ×ˢ Icc (-Real.pi + 1 / (n + 1 : ℝ)) (Real.pi - 1 / (n + 1 : ℝ)))) := by
      rintro ⟨p, t⟩ ⟨u, v, hunit, hne, hv, h1, h2⟩
      obtain ⟨hmem, hcos, hsin⟩ := stereo_inv_trig hunit hne hv
      set θ := 2 * Real.arctan t
      have hdist : 0 < min (θ - (-Real.pi)) (Real.pi - θ) :=
        lt_min (by linarith [hmem.1]) (by linarith [hmem.2])
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdist
      refine mem_iUnion.mpr ⟨n, (p, θ), ⟨⟨hmem, by rw [hcos, hsin]; exact h1,
        by rw [hcos, hsin]; exact h2⟩, trivial,
        by linarith [hn.trans_le (min_le_left _ _)],
        by linarith [hn.trans_le (min_le_right _ _)]⟩, ?_⟩
      ext <;> simp [θ, Real.tan_arctan]
    refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
    obtain ⟨L, hL, hlip⟩ := tan_half_lipschitzOn n
    exact volume_image_snd_eq_zero_of_lipschitzOn hL hlip (fun x hx => hx.2.2)
      (measure_mono_null Set.inter_subset_left hZero)

/-- Complex-plane version of the stereographic chart bridge: `Graham.Null (Graham.mono h c)`
is equivalent to `MeasureTheory.volume (monoComplex h c) = 0`. -/
theorem mono_null_iff_complex_null (h : ℝ) (c : Colouring ℝ) :
    Graham.Null (Graham.mono h c) ↔ MeasureTheory.volume (monoComplex h c) = 0 := by
  rw [mono_null_iff_angle_null]
  let e : ℂ × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ)
  have hpre : monoComplex h c = e ⁻¹' monoAngle h c := by
    ext ⟨z, θ⟩
    have he : e (z, θ) = ((z.re, z.im), θ) := rfl
    simp only [monoComplex, monoAngle, mem_preimage, mem_ofPred_eq, he]
    have hexp : Complex.exp (↑θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := by
      rw [Complex.exp_mul_I]
      apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre1 : (z + Complex.exp (↑θ * Complex.I)).re = z.re + Real.cos θ := by
      rw [hexp]; simp
    have him1 : (z + Complex.exp (↑θ * Complex.I)).im = z.im + Real.sin θ := by
      rw [hexp]; simp
    have hre2 : (z + Complex.I * ↑h * Complex.exp (↑θ * Complex.I)).re = z.re - h * Real.sin θ := by
      rw [hexp]; simp; ring
    have him2 : (z + Complex.I * ↑h * Complex.exp (↑θ * Complex.I)).im = z.im + h * Real.cos θ := by
      rw [hexp]; simp
    simp only [hre1, him1, hre2, him2]
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id _)
  have hvol : MeasureTheory.volume (monoAngle h c) = MeasureTheory.volume (e ⁻¹' monoAngle h c) := by
    rw [← hmp.map_eq, e.map_apply]
  rw [hpre, ← hvol]

#print axioms borel_iff_measurableSet
#print axioms regular_iff_measurable
#print axioms null_iff_volume_eq_zero
#print axioms volume_image_snd_eq_zero_of_lipschitzOn
#print axioms mono_null_iff_angle_null
#print axioms mono_null_iff_complex_null

end Graham.MeasureBridge
