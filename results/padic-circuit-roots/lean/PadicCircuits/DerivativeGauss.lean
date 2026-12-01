import PadicCircuits.GaussVal
import PadicCircuits.SegmentRoots

/-! The Gauss norm of the rational logarithmic derivative on an annulus. -/

noncomputable section
open scoped NNReal
open LocalFewnomial.Gauss

namespace LocalFewnomial

variable {p m : ℕ} [Fact p.Prime]

def rawMoment (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (j : Bool × ℕ) : ℚ_[p] :=
  ∑ i : Fin m, (e (j.1, i) : ℚ_[p]) * v (j.1, i) ^ (j.2 + 1)

theorem rawMoment_eq (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (j : Bool × ℕ) :
    rawMoment v e j = sideMoment v e j * ((j.2 + 1 : ℕ) : ℚ_[p]) := by
  exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).symm

def annularVariable (x : ℚ_[p]) (b : Bool) : RatFunc ℚ_[p] :=
  RatFunc.C x * (if b then RatFunc.X else RatFunc.X⁻¹)

def momentFraction (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) : RatFunc ℚ_[p] :=
  ∑ i, RatFunc.C (e i : ℚ_[p]) * (annularVariable (v i) i.1 / (1 - annularVariable (v i) i.1))

private theorem variable_pow (x : ℚ_[p]) (b : Bool) (k : ℕ) :
    annularVariable x b ^ (k + 1) = RatFunc.C (x ^ (k + 1)) * RatFunc.X ^ signedDegree (b, k) := by
  unfold annularVariable
  rw [mul_pow, map_pow]
  congr 1
  cases b
  · change (RatFunc.X⁻¹ : RatFunc ℚ_[p]) ^ (k + 1) = RatFunc.X ^ (-((k + 1 : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast, inv_pow]
  · exact (zpow_natCast (RatFunc.X : RatFunc ℚ_[p]) (k + 1)).symm

private theorem finite_geometric {F : Type*} [Field F] (y : F) (hy : 1 - y ≠ 0) (n : ℕ) :
    y / (1 - y) = (∑ k ∈ Finset.range n, y ^ (k + 1)) + y ^ (n + 1) / (1 - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    rw [pow_succ y (n + 1)]
    field_simp [hy]
    ring

private theorem truncated_moments (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (n : ℕ) :
    (∑ i, RatFunc.C (e i : ℚ_[p]) * ∑ k ∈ Finset.range n, annularVariable (v i) i.1 ^ (k + 1)) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range n,
        RatFunc.C (rawMoment v e j) * RatFunc.X ^ signedDegree j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [rawMoment, map_sum, Finset.sum_mul, variable_pow, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- At any positive Gauss radius where all normalized nodes have size at most q < 1,
truncating the rational fractions after n terms leaves norm at most q^(n+1). -/
theorem momentFraction_truncation (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (r : ℝ≥0) (hr : 0 < r) (q : ℝ≥0) (hq : q < 1) (n : ℕ)
    (hx : ∀ i, ratVal (r : ℝ) (NNReal.coe_pos.mpr hr) (annularVariable (v i) i.1) ≤ q) :
    ratVal (r : ℝ) (NNReal.coe_pos.mpr hr) (momentFraction v e -
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range n,
        RatFunc.C (rawMoment v e j) * RatFunc.X ^ signedDegree j) ≤ q ^ (n + 1) := by
  let V := ratVal (K := ℚ_[p]) (r : ℝ) (NNReal.coe_pos.mpr hr)
  let y (i : Bool × Fin m) := annularVariable (v i) i.1
  have hden (i) : V (1 - y i) = 1 := by
    have hlt : V (y i) < V 1 := (hx i).trans_lt (by simpa only [map_one] using hq)
    rw [V.map_sub_eq_of_lt_left hlt, map_one]
  have hne (i) : 1 - y i ≠ 0 := by
    intro he
    have hh := hden i
    rw [he, map_zero] at hh
    exact zero_ne_one hh
  rw [← truncated_moments]
  change V (∑ i, RatFunc.C (e i : ℚ_[p]) * (y i / (1 - y i)) -
    ∑ i, RatFunc.C (e i : ℚ_[p]) * ∑ k ∈ Finset.range n, y i ^ (k + 1)) ≤ q ^ (n + 1)
  rw [← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro i _
  rw [finite_geometric (y i) (hne i) n, mul_add, add_sub_cancel_left, map_mul, map_div₀,
    map_pow, hden, div_one]
  have he : V (RatFunc.C (e i : ℚ_[p])) ≤ 1 := by
    rw [show V (RatFunc.C (e i : ℚ_[p])) = ‖(e i : ℚ_[p])‖₊ from ratVal_C _ _ _]
    exact_mod_cast Padic.norm_int_le_one (p := p) (e i)
  exact (mul_le_of_le_one_left (by positivity) he).trans (pow_le_pow_left' (hx i) _)


private theorem variable_norm (v : Bool × Fin m → ℚ_[p]) (w : ℚ_[p]) (hw : w ≠ 0)
    (i : Bool × Fin m) :
    ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularVariable (v i) i.1) = ‖annularIncrements v w i‖₊ := by
  have hX : ratVal (K := ℚ_[p]) ‖w‖ (norm_pos_iff.mpr hw) RatFunc.X = ‖w‖₊ := ratVal_X _ _
  rcases i with ⟨b, i⟩
  cases b <;> simp only [annularVariable, annularIncrements, Bool.false_eq_true, ite_false, ite_true,
    map_mul, ratVal_C, map_inv₀, hX, nnnorm_mul, nnnorm_inv]

private theorem raw_weight (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (w : ℚ_[p]) (j : Bool × ℕ) :
    ‖rawMoment v e j‖₊ * ‖w‖₊ ^ signedDegree j = ‖rawMoment (annularIncrements v w) e j‖₊ := by
  have he : rawMoment (annularIncrements v w) e j = rawMoment v e j * w ^ signedDegree j := by
    simp only [rawMoment_eq, sideMoment_annular]
    ring
  rw [he, nnnorm_mul, nnnorm_zpow]

/-- All undivided moments have size at most that of the largest of the first m on either side. -/
theorem rawMoment_le_initial (x : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hsmall : ∀ i, ‖x i‖ ≤ ‖(p : ℚ_[p])‖) (A : ℝ) (hA : 0 ≤ A)
    (hfirst : ∀ j : Bool × ℕ, j.2 < m → ‖rawMoment x e j‖ ≤ A) (j : Bool × ℕ) :
    ‖rawMoment x e j‖ ≤ A := by
  by_cases h : j.2 < m
  · exact hfirst j h
  let node (i : Bool × Fin m) : ℤ_[p] := ⟨x i / (p : ℚ_[p]), by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).mpr
      (hsmall i)⟩
  have hx (i) : (p : ℚ_[p]) * PadicInt.Coe.ringHom (node i) = x i :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hbound := padic_scaled_moment_bound (fun i ↦ node (j.1, i))
    (fun i ↦ (e (j.1, i) : ℚ_[p])) j.2 (by omega) A hA (by
      intro i
      simp only [hx]
      exact hfirst (j.1, i.val) i.isLt)
  simp only [hx] at hbound
  exact hbound.trans (mul_le_of_le_one_left hA (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le))

/-- The rational sum has Gauss norm between the size of any selected nonzero weighted
coefficient and any common upper bound on all its weighted coefficients. -/
private theorem fraction_bounds (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (w : ℚ_[p]) (hw : w ≠ 0) (q : ℝ≥0) (hq : q < 1)
    (hsmall : ∀ i, ‖annularIncrements v w i‖₊ ≤ q)
    (A : ℝ≥0) (hAll : ∀ j, ‖rawMoment (annularIncrements v w) e j‖₊ ≤ A)
    (j : Bool × ℕ) (hj : 0 < ‖rawMoment (annularIncrements v w) e j‖₊) :
    ‖rawMoment (annularIncrements v w) e j‖₊ ≤
        ratVal ‖w‖ (norm_pos_iff.mpr hw) (momentFraction v e) ∧
      ratVal ‖w‖ (norm_pos_iff.mpr hw) (momentFraction v e) ≤ A := by
  let B := ‖rawMoment (annularIncrements v w) e j‖₊
  have hr : 0 < ‖w‖₊ := nnnorm_pos.mpr hw
  let V := ratVal (K := ℚ_[p]) ‖w‖ (norm_pos_iff.mpr hw)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hj hq
  let n := n₀ + j.2 + 1
  let s := (Finset.univ : Finset Bool) ×ˢ Finset.range n
  let T := ∑ k ∈ s, RatFunc.C (rawMoment v e k) * RatFunc.X ^ signedDegree k
  have hjmem : j ∈ s := Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp [n]; omega)⟩
  have hlow : B ≤ V T := by
    change ‖rawMoment (annularIncrements v w) e j‖₊ ≤ _
    rw [← raw_weight]
    exact laurent_coeff_le s signedDegree (rawMoment v e) signedDegree_injective.injOn ‖w‖₊ hr j hjmem
  have hhigh : V T ≤ A := laurent_le s signedDegree (rawMoment v e) ‖w‖₊ hr
    (fun k _ ↦ (raw_weight v e w k).trans_le (hAll k))
  have herr : V (momentFraction v e - T) ≤ q ^ (n + 1) := momentFraction_truncation
    v e ‖w‖₊ hr q hq n (fun i ↦ (variable_norm v w hw i).trans_le (hsmall i))
  have hstrict : V (momentFraction v e - T) < V T := calc
    _ ≤ q ^ (n + 1) := herr
    _ ≤ q ^ n₀ := pow_le_pow_of_le_one (by positivity) hq.le (by dsimp [n]; omega)
    _ < B := hn₀
    _ ≤ _ := hlow
  have he : V (momentFraction v e) = V T := by
    have h := V.map_add_eq_of_lt_left hstrict
    rwa [add_sub_cancel] at h
  exact ⟨he ▸ hlow, he ▸ hhigh⟩


private theorem prime_log_norm_le {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M) :
    ‖(p : ℚ_[p])‖₊ ^ Nat.log p M ≤ ‖(k : ℚ_[p])‖₊ := by
  change ‖(p : ℚ_[p])‖ ^ Nat.log p M ≤ ‖(k : ℚ_[p])‖
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  calc
    _ = (p : ℝ) ^ (-(Nat.log p M : ℤ)) := by
      rw [Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
    _ ≤ _ := by
      rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hk.ne'), Padic.valuation_natCast,
        zpow_le_zpow_iff_right₀ hp, neg_le_neg_iff]
      exact_mod_cast (padicValNat_le_nat_log (p := p) k).trans (Nat.log_mono_right (b := p) hkM)

/-- The Gauss norm of the actual rational sum differs from the largest initial divided
moment by at most floor(log_p(2m)) in additive valuation. The estimate is uniform in e. -/
theorem momentFraction_norm_band (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (w : ℚ_[p]) (hw : w ≠ 0)
    (hsmall : ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖)
    (j : Bool × ℕ) (hj : j.2 < 2 * m) (hpos : 0 < ‖sideMoment (annularIncrements v w) e j‖)
    (hmax : ∀ k : Bool × ℕ, k.2 < 2 * m →
      ‖sideMoment (annularIncrements v w) e k‖ ≤ ‖sideMoment (annularIncrements v w) e j‖) :
    ‖sideMoment (annularIncrements v w) e j‖₊ * ‖(p : ℚ_[p])‖₊ ^ Nat.log p (2 * m) ≤
        ratVal ‖w‖ (norm_pos_iff.mpr hw) (momentFraction v e) ∧
      ratVal ‖w‖ (norm_pos_iff.mpr hw) (momentFraction v e) ≤ ‖sideMoment (annularIncrements v w) e j‖₊ := by
  let x := annularIncrements v w
  let A := ‖sideMoment x e j‖₊
  have hfirst (k : Bool × ℕ) (hk : k.2 < m) : ‖rawMoment x e k‖ ≤ A := by
    have hd : ‖((k.2 + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
      exact_mod_cast Padic.norm_int_le_one (p := p) ((k.2 + 1 : ℕ) : ℤ)
    rw [rawMoment_eq, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (hmax k (by omega))
  have hAll (k : Bool × ℕ) : ‖rawMoment x e k‖₊ ≤ A :=
    rawMoment_le_initial x e hsmall (A : ℝ) A.coe_nonneg hfirst k
  have hmult : ‖rawMoment x e j‖₊ = A * ‖((j.2 + 1 : ℕ) : ℚ_[p])‖₊ := by
    rw [rawMoment_eq, nnnorm_mul]
  have hraw : 0 < ‖rawMoment x e j‖₊ := by
    rw [hmult]
    exact mul_pos (NNReal.coe_pos.mp hpos) (nnnorm_pos.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have hbounds := fraction_bounds v e w hw ‖(p : ℚ_[p])‖₊ Padic.norm_p_lt_one hsmall A hAll j hraw
  refine ⟨?_, hbounds.2⟩
  calc
    A * ‖(p : ℚ_[p])‖₊ ^ Nat.log p (2 * m) ≤ A * ‖((j.2 + 1 : ℕ) : ℚ_[p])‖₊ :=
      mul_le_mul_of_nonneg_left (prime_log_norm_le (by omega) (by omega)) (by positivity)
    _ = _ := hmult.symm
    _ ≤ _ := hbounds.1


/-- The rational logarithmic derivative multiplied by the variable on a flat annulus.
Inside nodes have degree -1 and outside nodes have degree +1. -/
def annularLogDerivative (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) : RatFunc ℚ_[p] :=
  ∑ i, RatFunc.C ((if i.1 then e i else -e i : ℤ) : ℚ_[p]) *
    (annularVariable (v i) i.1 / (1 + annularVariable (v i) i.1))

private def oppositeWeight (e : Bool × Fin m → ℤ) (i : Bool × Fin m) : ℤ :=
  if i.1 then -e i else e i

private theorem derivative_eq_fraction (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) :
    annularLogDerivative v e = momentFraction (fun i ↦ -v i) (oppositeWeight e) := by
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ _
  cases b <;> simp [annularVariable, oppositeWeight, neg_div]

private theorem opposite_moment_norm (x : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (j : Bool × ℕ) :
    ‖sideMoment (fun i ↦ -x i) (oppositeWeight e) j‖ = ‖sideMoment x e j‖ := by
  let a : ℚ_[p] := if j.1 then -1 else 1
  have ha : ‖a‖ = 1 := by cases he : j.1 <;> simp [a, he]
  have hweight (i : Fin m) : (oppositeWeight e (j.1,i) : ℚ_[p]) = a * (e (j.1,i) : ℚ_[p]) := by
    cases he : j.1 <;> simp [oppositeWeight, a, he]
  have he : sideMoment (fun i ↦ -x i) (oppositeWeight e) j =
      (a * (-1 : ℚ_[p]) ^ (j.2 + 1)) * sideMoment x e j := by
    unfold sideMoment
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hweight, neg_pow]
    ring
  rw [he, norm_mul, norm_mul, ha, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul]

/-- The actual rational derivative has Gauss valuation between the finite moment
height h(t) and h(t)+floor(log_p(2m)) at every eligible integral depth. The assertion
is expressed in multiplicative norms and requires no genericity or root assumption. -/
theorem annularLogDerivative_height_band (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hne : (activeMoments v e).Nonempty) (w : ℚ_[p]) (hw : w ≠ 0)
    (hsmall : ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) :
    (p : ℝ) ^ (-(segmentHeight v e hne w.valuation + (Nat.log p (2 * m) : ℤ))) ≤
        (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) ∧
      (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) ≤
        (p : ℝ) ^ (-segmentHeight v e hne w.valuation) := by
  let x := annularIncrements v w
  let x' := annularIncrements (fun i ↦ -v i) w
  have hneg : x' = fun i ↦ -x i := by funext i; exact neg_mul _ _
  have hs (i) : ‖sideMoment x' (oppositeWeight e) i‖ = ‖sideMoment x e i‖ := by
    rw [hneg]
    exact opposite_moment_norm x e i
  have hsmall' (i) : ‖x' i‖ ≤ ‖(p : ℚ_[p])‖ := by simpa only [hneg, norm_neg] using hsmall i
  obtain ⟨j, hj, hmin⟩ := height_attained v e hne w.valuation
  obtain ⟨hcut, hjne⟩ := (mem_active v e j).mp hj
  have hnz (k : Bool × ℕ) (hk : sideMoment v e k ≠ 0) : sideMoment x e k ≠ 0 := by
    dsimp [x]
    rw [sideMoment_annular]
    exact mul_ne_zero hk (zpow_ne_zero _ hw)
  have hvj : (sideMoment x e j).valuation = segmentHeight v e hne w.valuation :=
    (annular_valuation v e hw hjne).trans hmin
  have hmax (k : Bool × ℕ) (hk : k.2 < 2 * m) :
      ‖sideMoment x' (oppositeWeight e) k‖ ≤ ‖sideMoment x' (oppositeWeight e) j‖ := by
    rw [hs, hs]
    by_cases hk0 : sideMoment v e k = 0
    · have hz : sideMoment x e k = 0 := by simp only [x, sideMoment_annular, hk0, zero_mul]
      rw [hz, norm_zero]
      exact norm_nonneg _
    · apply (norm_le_iff_val (hnz k hk0) (hnz j hjne)).mpr
      rw [hvj, show (sideMoment x e k).valuation = _ from annular_valuation v e hw hk0]
      exact height_le_line v e hne ((mem_active v e k).mpr ⟨hk, hk0⟩) w.valuation
  have hpos : 0 < ‖sideMoment x' (oppositeWeight e) j‖ := (hs j).symm ▸ norm_pos_iff.mpr (hnz j hjne)
  obtain ⟨hl, hu⟩ := momentFraction_norm_band (fun i ↦ -v i) (oppositeWeight e)
    w hw hsmall' j hcut hpos hmax
  have hl' : ‖sideMoment x' (oppositeWeight e) j‖ * ‖(p : ℚ_[p])‖ ^ Nat.log p (2*m) ≤
      (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) := by
    rw [derivative_eq_fraction]
    exact NNReal.coe_le_coe.mpr hl
  have hu' : (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) ≤
      ‖sideMoment x' (oppositeWeight e) j‖ := by
    rw [derivative_eq_fraction]
    exact NNReal.coe_le_coe.mpr hu
  rw [hs, Padic.norm_eq_zpow_neg_valuation (hnz j hjne), hvj] at hu' hl'
  refine ⟨?_, hu'⟩
  rw [neg_add, zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℝ) ≠ 0),
    zpow_neg (p : ℝ) (Nat.log p (2*m) : ℤ), zpow_natCast]
  simpa only [Padic.norm_p, inv_pow] using hl'


/-- On an affine piece of the actual rational derivative, the roots occupy at most
2(floor(log_p(2m))+1)+2 distinct integral depths. -/
theorem derivative_segment_depth_card (hp : 2 < p) (v : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty) (C : ℚ_[p])
    (s : Finset ℤ) (q c : ℤ)
    (haffine : ∀ (w : ℚ_[p]) (hw : w ≠ 0), w.valuation ∈ s →
      (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) =
        (p : ℝ) ^ (-(q * w.valuation + c)))
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      (∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) ∧
      C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * (Nat.log p (2 * m) + 1) + 2 := by
  apply actual_segment_depth_card hp v e hne C s q c _ _ hroots
  intro t ht
  obtain ⟨w, hw, hwt, hsmall, _⟩ := hroots t ht
  obtain ⟨hl, hu⟩ := annularLogDerivative_height_band v e hne w hw hsmall
  have he := haffine w hw (hwt ▸ ht)
  rw [he, hwt] at hl hu
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [zpow_le_zpow_iff_right₀ hpR] at hl hu
  constructor <;> omega

end LocalFewnomial
