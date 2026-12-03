module

public import AllRanks
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered-composition recurrences for the genus-two mass estimate

The first-part recurrences use Mathlib compositions for the rank numerator.
A formal power series identity
counts the marked cuts. The rational bounds on the signed sums assume
`q ≥ 2` and positive values of the Weyl factors at positive ranks.
-/

@[expose] public section

namespace WengGenusTwo.CompositionBounds

open scoped BigOperators

noncomputable section

/-- Positive split points strictly below the rank. -/
abbrev Split (m : ℕ) := ↥(Finset.Ico 1 m)

/-- Adjoining a first part to a nonempty tail of the complementary size. -/
def prepend {m : ℕ} (i : Split m) (tail : Composition (m - i.val)) : Composition m where
  blocks := i.val :: tail.blocks
  blocks_pos := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (Finset.mem_Ico.mp i.property).1
    · exact tail.blocks_pos hk
  blocks_sum := by
    rw [List.sum_cons, tail.blocks_sum]
    exact Nat.add_sub_of_le (Finset.mem_Ico.mp i.property).2.le

private theorem prepend_blocks_ne_single {m : ℕ} (i : Split m)
    (tail : Composition (m - i.val)) :
    (prepend i tail).blocks ≠ [m] := by
  intro h
  have hi := (Finset.mem_Ico.mp i.property).2
  exact hi.ne (List.cons.inj h).1

def fromFirstPart (m : ℕ) (hm : 0 < m) :
    Option (Σ i : Split m, Composition (m - i.val)) → Composition m
  | none => Composition.single m hm
  | some tail => prepend tail.1 tail.2

/-- The singleton composition and all first-part / nonempty-tail pairs
form an exact disjoint enumeration of the compositions of a positive rank. -/
def firstPartEquiv (m : ℕ) (hm : 0 < m) :
    Option (Σ i : Split m, Composition (m - i.val)) ≃ Composition m :=
  Equiv.ofBijective (fromFirstPart m hm) (by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b =>
          exfalso
          exact prepend_blocks_ne_single b.1 b.2 (congrArg Composition.blocks hab).symm
      | some a =>
        cases b with
        | none =>
          exfalso
          exact prepend_blocks_ne_single a.1 a.2 (congrArg Composition.blocks hab)
        | some b =>
          rcases a with ⟨i, a⟩
          rcases b with ⟨j, b⟩
          have h := List.cons.inj (congrArg Composition.blocks hab :
            i.val :: a.blocks = j.val :: b.blocks)
          have hij : i = j := Subtype.ext h.1
          subst j
          have hab' : a = b := Composition.ext h.2
          subst b
          rfl
    · intro K
      cases hK : K.blocks with
      | nil => exact (hm.ne' ((Composition.blocks_eq_nil K).mp hK)).elim
      | cons i tail =>
        by_cases htail : tail = []
        · have hi : i = m := by
            simpa [hK, htail] using K.blocks_sum
          exact ⟨none, Composition.ext (by simp [fromFirstPart, hK, htail, hi])⟩
        · have hi : 0 < i := K.blocks_pos (by rw [hK]; exact List.mem_cons_self)
          have hsum : i + tail.sum = m := by simpa [hK] using K.blocks_sum
          have htailPos : 0 < tail.sum := by
            cases tail with
            | nil => exact (htail rfl).elim
            | cons k rest =>
              have hk : 0 < k := K.blocks_pos (by rw [hK]; simp)
              rw [List.sum_cons]
              omega
          let first : Split m := ⟨i, Finset.mem_Ico.mpr ⟨hi, by omega⟩⟩
          let rest : Composition (m - first.val) :=
            ⟨tail, fun hk => K.blocks_pos (by rw [hK]; exact List.mem_cons_of_mem i hk),
              by change tail.sum = m - i; omega⟩
          exact ⟨some ⟨first, rest⟩, Composition.ext hK.symm⟩)

/-- Split any sum over compositions into its singleton and its first-part fibers. -/
theorem sum_firstPart {R : Type*} [AddCommMonoid R] {m : ℕ} (hm : 0 < m)
    (f : Composition m → R) :
    (∑ K, f K) =
      f (Composition.single m hm) +
        ∑ i : Split m, ∑ tail : Composition (m - i.val), f (prepend i tail) := by
  classical
  calc
    (∑ K, f K) = ∑ e, f (firstPartEquiv m hm e) :=
      (Equiv.sum_comp (firstPartEquiv m hm) f).symm
    _ = _ := by rw [Fintype.sum_option, Fintype.sum_sigma]; rfl

/-- Number of internal positions at which a list of parts can be cut. -/
def cuts (parts : List ℕ) : ℕ := parts.length - 1

/-- Unsigned normalized majorant for the weight of an ordered list of parts. -/
def majorantWeight {R : Type*} [Field R] (κ : R) (v : ℕ → R) (m : ℕ)
    (parts : List ℕ) : R :=
  κ ^ cuts parts * (parts.map v).prod / v m

/-- The sum of the unmarked majorant weights at a given rank. -/
def C {R : Type*} [Field R] (κ : R) (v : ℕ → R) (m : ℕ) : R :=
  ∑ K : Composition m, majorantWeight κ v m K.blocks

/-- The sum of the majorant weights with one chosen internal cut. -/
def H {R : Type*} [Field R] (κ : R) (v : ℕ → R) (m : ℕ) : R :=
  ∑ K : Composition m, (cuts K.blocks : R) * majorantWeight κ v m K.blocks

def kernel {R : Type*} [Field R] (κ : R) (v : ℕ → R) (i j : ℕ) : R :=
  κ * v i * v j / v (i + j)

private theorem cuts_cons_nonempty (i : ℕ) {parts : List ℕ} (h : parts ≠ []) :
    cuts (i :: parts) = cuts parts + 1 := by
  cases parts with
  | nil => exact (h rfl).elim
  | cons j tail => simp [cuts]

private theorem majorantWeight_prepend {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    {m : ℕ} (i : Split m) (tail : Composition (m - i.val))
    (hn : v (m - i.val) ≠ 0) :
    majorantWeight κ v m (prepend i tail).blocks =
      kernel κ v i.val (m - i.val) * majorantWeight κ v (m - i.val) tail.blocks := by
  have hi := (Finset.mem_Ico.mp i.property).2
  have htail : tail.blocks ≠ [] := by
    rw [ne_eq, Composition.blocks_eq_nil]
    omega
  simp only [majorantWeight, kernel, prepend, cuts_cons_nonempty _ htail,
    List.map_cons, List.prod_cons, pow_succ, Nat.add_sub_of_le hi.le]
  field_simp

private theorem C_recurrence_fibers {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    (hv : ∀ j > 0, v j ≠ 0) {m : ℕ} (hm : 0 < m) :
    C κ v m = 1 +
      ∑ i : Split m, kernel κ v i.val (m - i.val) * C κ v (m - i.val) := by
  rw [C, sum_firstPart hm]
  have hsingle : majorantWeight κ v m (Composition.single m hm).blocks = 1 := by
    simp [Composition.single, majorantWeight, cuts, hv m hm]
  rw [hsingle]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := (Finset.mem_Ico.mp i.property).2
  rw [C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tail _
  exact majorantWeight_prepend κ v i tail (hv _ (by omega))

private theorem H_recurrence_fibers {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    (hv : ∀ j > 0, v j ≠ 0) {m : ℕ} (hm : 0 < m) :
    H κ v m =
      ∑ i : Split m, kernel κ v i.val (m - i.val) *
        (C κ v (m - i.val) + H κ v (m - i.val)) := by
  rw [H, sum_firstPart hm]
  simp only [Composition.single, cuts, List.length_cons, List.length_nil, Nat.sub_self,
    Nat.cast_zero, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (Finset.mem_Ico.mp i.property).2
  rw [C, H, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tail _
  have htail : tail.blocks ≠ [] := by
    rw [ne_eq, Composition.blocks_eq_nil]
    omega
  rw [majorantWeight_prepend κ v i tail (hv _ (by omega))]
  change ((cuts (i.val :: tail.blocks) : ℕ) : R) * _ = _
  rw [cuts_cons_nonempty _ htail, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact first-part recurrence for the unmarked composition sum. -/
theorem C_recurrence {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    (hv : ∀ j > 0, v j ≠ 0) {m : ℕ} (hm : 0 < m) :
    C κ v m = 1 + ∑ i ∈ Finset.Ico 1 m, kernel κ v i (m - i) * C κ v (m - i) := by
  rw [C_recurrence_fibers κ v hv hm]
  congr 1
  exact Finset.sum_attach (s := Finset.Ico 1 m) (fun i =>
    kernel κ v i (m - i) * C κ v (m - i))

/-- Exact first-part recurrence for the marked composition sum. -/
theorem H_recurrence {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    (hv : ∀ j > 0, v j ≠ 0) {m : ℕ} (hm : 0 < m) :
    H κ v m = ∑ i ∈ Finset.Ico 1 m,
      kernel κ v i (m - i) * (C κ v (m - i) + H κ v (m - i)) := by
  rw [H_recurrence_fibers κ v hv hm]
  exact Finset.sum_attach (s := Finset.Ico 1 m) (fun i =>
    kernel κ v i (m - i) * (C κ v (m - i) + H κ v (m - i)))

private def positiveSeries {R : Type*} [Field R] (f : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m => if m = 0 then 0 else f m

private theorem constantCoeff_positiveSeries {R : Type*} [Field R] (f : ℕ → R) :
    PowerSeries.constantCoeff (positiveSeries f) = 0 := by
  simp [positiveSeries]

private theorem coeff_positiveSeries {R : Type*} [Field R] (f : ℕ → R) {m : ℕ}
    (hm : 0 < m) : PowerSeries.coeff m (positiveSeries f) = f m := by
  simp [positiveSeries, hm.ne']

private theorem coeff_mul_eq_sum_Ico {R : Type*} [Field R] (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) (m : ℕ) :
    PowerSeries.coeff m (f * g) =
      ∑ i ∈ Finset.Ico 1 m, PowerSeries.coeff i f * PowerSeries.coeff (m - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2)
  · intro i hi hnot
    have h : i = 0 ∨ i = m := by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hnot
      omega
    rcases h with rfl | rfl
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]

/-- The weighted marked sum equals the convolution of two unmarked sums.
The first-part recurrences give the identity by multiplication of formal power series. -/
theorem marked_convolution {R : Type*} [Field R] (κ : R) (v : ℕ → R)
    (hv : ∀ j > 0, v j ≠ 0) {m : ℕ} (hm : 0 < m) :
    v m * H κ v m = κ * ∑ i ∈ Finset.Ico 1 m,
      (v i * C κ v i) * (v (m - i) * C κ v (m - i)) := by
  let x := positiveSeries v
  let c := positiveSeries fun j => v j * C κ v j
  let h := positiveSeries fun j => v j * H κ v j
  let k : PowerSeries R := PowerSeries.C κ
  let z := k * (c * c)
  have hx₀ : PowerSeries.constantCoeff x = 0 := constantCoeff_positiveSeries _
  have hc₀ : PowerSeries.constantCoeff c = 0 := constantCoeff_positiveSeries _
  have hh₀ : PowerSeries.constantCoeff h = 0 := constantCoeff_positiveSeries _
  have hc : c = x + k * (x * c) := by
    apply PowerSeries.ext
    intro j
    change PowerSeries.coeff j c = PowerSeries.coeff j (x + PowerSeries.C κ * (x * c))
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc₀, hx₀]
    rw [map_add, PowerSeries.coeff_C_mul, coeff_mul_eq_sum_Ico x c hx₀ hc₀,
      coeff_positiveSeries _ hj, coeff_positiveSeries _ hj, C_recurrence κ v hv hj,
      mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    rw [coeff_positiveSeries _ (by omega : 0 < i),
      coeff_positiveSeries _ (by omega : 0 < j - i), kernel, Nat.add_sub_of_le hi₂.le]
    field_simp [hv j hj]
  have hh : h = k * (x * (c + h)) := by
    apply PowerSeries.ext
    intro j
    have hch₀ : PowerSeries.constantCoeff (c + h) = 0 := by simp [hc₀, hh₀]
    change PowerSeries.coeff j h = PowerSeries.coeff j (PowerSeries.C κ * (x * (c + h)))
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hx₀, hh₀]
    rw [PowerSeries.coeff_C_mul, coeff_mul_eq_sum_Ico x (c + h) hx₀ hch₀,
      coeff_positiveSeries _ hj, H_recurrence κ v hv hj, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    rw [map_add, coeff_positiveSeries _ (by omega : 0 < i),
      coeff_positiveSeries _ (by omega : 0 < j - i),
      coeff_positiveSeries _ (by omega : 0 < j - i), kernel, Nat.add_sub_of_le hi₂.le]
    field_simp [hv j hj]
  have hz : z = k * (x * (c + z)) := calc
    z = k * (c * c) := rfl
    _ = k * ((x + k * (x * c)) * c) := congrArg (fun t => k * (t * c)) hc
    _ = _ := by dsimp only [z]; ring
  have hdiff : (1 - k * x) * (h - z) = 0 := calc
    _ = (h - z) - (k * (x * (c + h)) - k * (x * (c + z))) := by ring
    _ = 0 := by rw [← hh, ← hz, sub_self]
  have hu : IsUnit (1 - k * x) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hx₀])
  have heq : h = z := sub_eq_zero.mp (hu.mul_left_cancel (by simpa using hdiff))
  have hcoeff := congrArg (PowerSeries.coeff m) heq
  change PowerSeries.coeff m h = PowerSeries.coeff m (PowerSeries.C κ * (c * c)) at hcoeff
  rw [coeff_positiveSeries _ hm, PowerSeries.coeff_C_mul,
    coeff_mul_eq_sum_Ico c c hc₀ hc₀] at hcoeff
  rw [hcoeff]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  rw [coeff_positiveSeries _ (by omega : 0 < i), coeff_positiveSeries _ (by omega : 0 < m - i)]

/-- The constants in the degree-zero mass estimate, specialized to rational weights. -/
def edgeFactor : ℚ := 4 / 3

private theorem inverse_edge_le {q : ℚ} (hq : 2 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    |(1 - q ^ s)⁻¹| ≤ edgeFactor * (q ^ s)⁻¹ := by
  have hpow : (4 : ℚ) ≤ q ^ s := calc
    4 = (2 : ℚ) ^ 2 := by norm_num
    _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq _
    _ ≤ q ^ s := pow_le_pow_right₀ (by linarith) hs
  rw [abs_inv, abs_of_nonpos (by linarith : 1 - q ^ s ≤ 0),
    inv_eq_one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  unfold edgeFactor
  linarith

private theorem inverse_pow_le {q : ℚ} (hq : 2 ≤ q) {i j : ℕ} (hij : i ≤ j) :
    (q ^ j)⁻¹ ≤ (q ^ i)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hij)

/-- In a nonsingleton, the exponent paid by the reciprocal denominators
is at least the sum of all parts. -/
theorem inverse_adjacentDenominator_le {q : ℚ} (hq : 2 ≤ q) :
    ∀ parts : List ℕ, (∀ k ∈ parts, 0 < k) → 2 ≤ parts.length →
      |(adjacentDenominator q parts)⁻¹| ≤ edgeFactor ^ cuts parts * (q ^ parts.sum)⁻¹
  | [], _, hlen => by simp at hlen
  | [x], _, hlen => by simp at hlen
  | [x, y], hpos, _ => by
    have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    simpa [adjacentDenominator, cuts] using inverse_edge_le hq (show 2 ≤ x + y by omega)
  | x :: y :: z :: tail, hpos, _ => by
    have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hrest := inverse_adjacentDenominator_le hq (y :: z :: tail)
      (fun k hk => hpos k (List.mem_cons_of_mem x hk)) (by simp)
    have hedge : |(1 - q ^ (x + y))⁻¹| ≤ edgeFactor * (q ^ x)⁻¹ :=
      (inverse_edge_le hq (show 2 ≤ x + y by omega)).trans
        (mul_le_mul_of_nonneg_left (inverse_pow_le hq (by omega)) (by norm_num [edgeFactor]))
    calc
      |(adjacentDenominator q (x :: y :: z :: tail))⁻¹| =
          |(1 - q ^ (x + y))⁻¹| * |(adjacentDenominator q (y :: z :: tail))⁻¹| := by
        rw [adjacentDenominator, mul_inv_rev, abs_mul, mul_comm]
      _ ≤ (edgeFactor * (q ^ x)⁻¹) *
          (edgeFactor ^ cuts (y :: z :: tail) * (q ^ (y :: z :: tail).sum)⁻¹) :=
        mul_le_mul hedge hrest (abs_nonneg _) (by
          have hq₀ : 0 ≤ q := by linarith
          have he : 0 ≤ edgeFactor := by norm_num [edgeFactor]
          positivity)
      _ = _ := by
        rw [cuts_cons_nonempty x (by simp), pow_succ]
        simp only [List.sum_cons, pow_add, mul_inv_rev]
        ring

/-- Absolute signed weight, with the full power of the rank saved on every
nonsingleton. -/
theorem abs_weight_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (K : Composition m) (hlen : 2 ≤ K.length) :
    |weight q a b K.blocks| ≤
      (v q a b m * (q ^ m)⁻¹) * majorantWeight edgeFactor (v q a b) m K.blocks := by
  have hm : 0 < m := by have := K.length_le; omega
  have hprod : 0 ≤ (K.blocks.map (v q a b)).prod := by
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact (hv j (K.blocks_pos hj)).le
  rw [weight, div_eq_mul_inv, abs_mul, abs_of_nonneg hprod]
  calc
    _ ≤ (K.blocks.map (v q a b)).prod * (edgeFactor ^ cuts K.blocks * (q ^ m)⁻¹) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [K.blocks_sum] using
          inverse_adjacentDenominator_le hq K.blocks (fun _ => K.blocks_pos) hlen) hprod
    _ = _ := by
      unfold majorantWeight
      field_simp [(hv m hm).ne']

private theorem length_ge_two_of_ne_single {m : ℕ} (hm : 0 < m) (K : Composition m)
    (hne : K ≠ Composition.single m hm) : 2 ≤ K.length := by
  cases hK : K.blocks with
  | nil => exact (hm.ne' ((Composition.blocks_eq_nil K).mp hK)).elim
  | cons x tail =>
    cases tail with
    | nil =>
      have hx : x = m := by simpa [hK] using K.blocks_sum
      exact (hne (Composition.ext (by simpa [Composition.single, hx] using hK))).elim
    | cons y tail =>
      change 2 ≤ K.blocks.length
      rw [hK]
      simp

private theorem majorantWeight_nonneg {q a b : ℚ} (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) (K : Composition m) :
    0 ≤ majorantWeight edgeFactor (v q a b) m K.blocks := by
  have hprod : 0 ≤ (K.blocks.map (v q a b)).prod := by
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact (hv j (K.blocks_pos hj)).le
  have he : 0 ≤ edgeFactor := by norm_num [edgeFactor]
  exact div_nonneg (mul_nonneg (pow_nonneg he _) hprod) (hv m hm).le

/-- Equation (4) for the actual rational Weng weights. -/
theorem sum_abs_weight_non_single_le {q a b : ℚ} (hq : 2 ≤ q)
    (hv : ∀ j > 0, 0 < v q a b j) {m : ℕ} (hm : 0 < m) :
    (∑ K : Composition m with K ≠ Composition.single m hm, |weight q a b K.blocks|) ≤
      (v q a b m * (q ^ m)⁻¹) * H edgeFactor (v q a b) m := by
  classical
  have hq₀ : 0 ≤ q := by linarith
  have hv₀ := hv m hm
  rw [H, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro K _
  by_cases hK : K = Composition.single m hm
  · simp [hK, Composition.single, cuts]
  · rw [ite_eq_left hK]
    have hlen := length_ge_two_of_ne_single hm K hK
    have hcuts : 1 ≤ (cuts K.blocks : ℚ) := by
      change 2 ≤ K.blocks.length at hlen
      exact_mod_cast (show 1 ≤ cuts K.blocks by unfold cuts; omega)
    exact (abs_weight_le hq hv K hlen).trans <|
      mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (majorantWeight_nonneg hv hm K) hcuts) (by positivity)


private theorem getLastD_mem_blocks {m : ℕ} (hm : 0 < m) (K : Composition m) :
    K.blocks.getLastD 0 ∈ K.blocks := by
  cases hK : K.blocks with
  | nil => exact (hm.ne' ((Composition.blocks_eq_nil K).mp hK)).elim
  | cons x tail =>
    cases tail with
    | nil => simp
    | cons y tail =>
      change (y :: tail).getLastD x ∈ x :: y :: tail
      exact List.getLastD_mem_cons

private theorem abs_weight_le_unmarked {q a b : ℚ} (hq : 2 ≤ q)
    (hv : ∀ j > 0, 0 < v q a b j) {m : ℕ} (hm : 0 < m) (K : Composition m) :
    |weight q a b K.blocks| ≤ v q a b m * majorantWeight edgeFactor (v q a b) m K.blocks := by
  by_cases hK : K = Composition.single m hm
  · subst K
    simp [Composition.single, weight, adjacentDenominator, majorantWeight, cuts,
      (hv m hm).ne', abs_of_pos (hv m hm)]
  · have hp : (q ^ m)⁻¹ ≤ 1 := by simpa using inverse_pow_le hq (Nat.zero_le m)
    exact (abs_weight_le hq hv K (length_ge_two_of_ne_single hm K hK)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hv m hm).le hp)
        (majorantWeight_nonneg hv hm K))

/-- Absolute mass obtained by dropping the reciprocal powers in nonsingletons. -/
theorem abs_mass_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) :
    |mass q a b m| ≤ v q a b m * C edgeFactor (v q a b) m := by
  rw [mass, C, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun K _ => abs_weight_le_unmarked hq hv hm K

/-- Absolute mass with the last-part factor, saving one power of the base. -/
theorem abs_lastWeighted_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) :
    |lastWeighted q a b m| ≤ (q⁻¹ * v q a b m) * C edgeFactor (v q a b) m := by
  have hq₀ : 0 ≤ q := by linarith
  rw [lastWeighted, C, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro K _
  have hlast := K.blocks_pos (getLastD_mem_blocks hm K)
  have hsave : (q ^ K.blocks.getLastD 0)⁻¹ ≤ q⁻¹ := by
    simpa using inverse_pow_le hq hlast
  have hnonneg : 0 ≤ (q ^ K.blocks.getLastD 0)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hnonneg, mul_assoc]
  exact mul_le_mul hsave (abs_weight_le_unmarked hq hv hm K) (abs_nonneg _) (by positivity)

theorem C_nonneg {q a b : ℚ} (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) : 0 ≤ C edgeFactor (v q a b) m :=
  Finset.sum_nonneg fun K _ => majorantWeight_nonneg hv hm K

theorem H_nonneg {q a b : ℚ} (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) : 0 ≤ H edgeFactor (v q a b) m :=
  Finset.sum_nonneg fun K _ => mul_nonneg (Nat.cast_nonneg _) (majorantWeight_nonneg hv hm K)

/-- Equation (5) for the product of the last-weighted mass and the signed mass. -/
theorem sum_abs_mixed_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.Ico 1 m, |lastWeighted q a b i * mass q a b (m - i)|) ≤
      v q a b m * H edgeFactor (v q a b) m / q := by
  have hq₀ : 0 ≤ q := by linarith
  let c := fun j => v q a b j * C edgeFactor (v q a b) j
  have hc (j : ℕ) (hj : 0 < j) : 0 ≤ c j := mul_nonneg (hv j hj).le (C_nonneg hv hj)
  have hs : 0 ≤ ∑ i ∈ Finset.Ico 1 m, c i * c (m - i) := by
    apply Finset.sum_nonneg
    intro i hi
    have ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    exact mul_nonneg (hc i (by omega)) (hc (m - i) (by omega))
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 m, q⁻¹ * (c i * c (m - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hi₀ : 0 < i := by omega
      have hj₀ : 0 < m - i := by omega
      rw [abs_mul, ← mul_assoc]
      apply mul_le_mul
      · simpa only [c, ← mul_assoc] using abs_lastWeighted_le hq hv hi₀
      · exact abs_mass_le hq hv hj₀
      · exact abs_nonneg _
      · exact mul_nonneg (by positivity) (hc i hi₀)
    _ = q⁻¹ * ∑ i ∈ Finset.Ico 1 m, c i * c (m - i) := (Finset.mul_sum ..).symm
    _ ≤ q⁻¹ * (edgeFactor * ∑ i ∈ Finset.Ico 1 m, c i * c (m - i)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs (by norm_num [edgeFactor]))
        (by positivity)
    _ = _ := by
      rw [← marked_convolution edgeFactor (v q a b) (fun j hj => (hv j hj).ne') hm]
      ring


private theorem sum_single_add {R : Type*} [AddCommMonoid R] {m : ℕ} (hm : 0 < m)
    (f : Composition m → R) :
    (∑ K, f K) =
      f (Composition.single m hm) +
        ∑ K : Composition m with K ≠ Composition.single m hm, f K := by
  classical
  have hs : (Finset.univ.filter fun K : Composition m => K = Composition.single m hm) =
      {Composition.single m hm} := by
    ext K
    simp
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun K => K = Composition.single m hm),
    hs, Finset.sum_singleton]

private theorem weight_single (q a b : ℚ) {m : ℕ} (hm : 0 < m) :
    weight q a b (Composition.single m hm).blocks = v q a b m := by
  simp [Composition.single, weight, adjacentDenominator]

/-- The relative error in the signed mass after removing the singleton. -/
def massError (q a b : ℚ) (m : ℕ) : ℚ := mass q a b m / v q a b m - 1

theorem mass_eq_of_error {q a b : ℚ} {m : ℕ} (hv : v q a b m ≠ 0) :
    mass q a b m = v q a b m * (1 + massError q a b m) := by
  unfold massError
  field_simp
  ring

theorem abs_massError_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) :
    |massError q a b m| ≤ (q ^ m)⁻¹ * H edgeFactor (v q a b) m := by
  classical
  have hv₀ := hv m hm
  have hmass : |mass q a b m - v q a b m| ≤
      (v q a b m * (q ^ m)⁻¹) * H edgeFactor (v q a b) m := by
    rw [mass, sum_single_add hm, weight_single, add_sub_cancel_left]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_weight_non_single_le hq hv hm)
  have he : massError q a b m = (mass q a b m - v q a b m) / v q a b m := by
    unfold massError
    field_simp [hv₀.ne']
  rw [he, abs_div, abs_of_pos hv₀]
  apply (div_le_iff₀ hv₀).mpr
  convert hmass using 1
  ring

private theorem headD_le_rank {m : ℕ} (K : Composition m) : K.blocks.headD 0 ≤ m := by
  cases hK : K.blocks with
  | nil => simp
  | cons x tail =>
    have hsum : x + tail.sum = m := by simpa [hK] using K.blocks_sum
    simpa using (show x ≤ m by omega)

/-- Error in the first-weighted mass after subtracting the common singleton contribution. -/
theorem abs_firstWeighted_sub_le {q a b : ℚ} (hq : 2 ≤ q)
    (hv : ∀ j > 0, 0 < v q a b j) {m : ℕ} (hm : 0 < m) :
    |firstWeighted q a b m - q ^ (m + 1) * mass q a b m| ≤
      q ^ (m + 1) * v q a b m * ((q ^ m)⁻¹ * H edgeFactor (v q a b) m) := by
  classical
  have hq₀ : 0 ≤ q := by linarith
  have he :
      firstWeighted q a b m - q ^ (m + 1) * mass q a b m =
        ∑ K : Composition m, (q ^ (1 + K.blocks.headD 0) - q ^ (m + 1)) *
          weight q a b K.blocks := by
    rw [firstWeighted, mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro K _
    ring
  rw [he, sum_single_add hm]
  have hsingle : (q ^ (1 + (Composition.single m hm).blocks.headD 0) - q ^ (m + 1)) *
      weight q a b (Composition.single m hm).blocks = 0 := by
    simp [Composition.single, Nat.add_comm]
  rw [hsingle, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ q ^ (m + 1) *
        ∑ K : Composition m with K ≠ Composition.single m hm, |weight q a b K.blocks| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro K _
      have hexp : 1 + K.blocks.headD 0 ≤ m + 1 := by
        have := headD_le_rank K
        omega
      have hpow : q ^ (1 + K.blocks.headD 0) ≤ q ^ (m + 1) :=
        pow_le_pow_right₀ (by linarith) hexp
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hpow)]
      exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq₀ (1 + K.blocks.headD 0)])
        (abs_nonneg _)
    _ ≤ q ^ (m + 1) * ((v q a b m * (q ^ m)⁻¹) * H edgeFactor (v q a b) m) :=
      mul_le_mul_of_nonneg_left (sum_abs_weight_non_single_le hq hv hm) (by positivity)
    _ = _ := by ring

/-- The last-weighted mass with the singleton term kept at its own scale. -/
theorem abs_lastWeighted_le_sharp {q a b : ℚ} (hq : 2 ≤ q)
    (hv : ∀ j > 0, 0 < v q a b j) {m : ℕ} (hm : 0 < m) :
    |lastWeighted q a b m| ≤
      v q a b m * ((q ^ m)⁻¹ + ((q ^ m)⁻¹ * H edgeFactor (v q a b) m) / q) := by
  classical
  have hq₀ : 0 ≤ q := by linarith
  have hv₀ := hv m hm
  let rest := (Finset.univ : Finset (Composition m)).filter
    (fun K => K ≠ Composition.single m hm)
  let term (K : Composition m) := (q ^ K.blocks.getLastD 0)⁻¹ * weight q a b K.blocks
  have hsplit : lastWeighted q a b m = (q ^ m)⁻¹ * v q a b m + ∑ K ∈ rest, term K := by
    change (∑ K, term K) = _
    rw [sum_single_add hm term]
    change term (Composition.single m hm) + (∑ K ∈ rest, term K) = _
    have hterm : term (Composition.single m hm) = (q ^ m)⁻¹ * v q a b m := by
      change (q ^ m)⁻¹ * weight q a b (Composition.single m hm).blocks = _
      rw [weight_single]
    rw [hterm]
  have hr : |∑ K ∈ rest, term K| ≤
      q⁻¹ * ((v q a b m * (q ^ m)⁻¹) * H edgeFactor (v q a b) m) := calc
    _ ≤ ∑ K ∈ rest, |term K| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ rest, q⁻¹ * |weight q a b K.blocks| := by
      apply Finset.sum_le_sum
      intro K _
      have hlast := K.blocks_pos (getLastD_mem_blocks hm K)
      have hsave : (q ^ K.blocks.getLastD 0)⁻¹ ≤ q⁻¹ := by
        simpa using inverse_pow_le hq hlast
      change |(q ^ K.blocks.getLastD 0)⁻¹ * weight q a b K.blocks| ≤ _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hq₀ _))]
      exact mul_le_mul_of_nonneg_right hsave (abs_nonneg _)
    _ = q⁻¹ * ∑ K ∈ rest, |weight q a b K.blocks| := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_weight_non_single_le hq hv hm) (by positivity)
  have hsingle₀ : 0 ≤ (q ^ m)⁻¹ * v q a b m :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hq₀ _)) hv₀.le
  have htriangle {x z B : ℚ} (hx : 0 ≤ x) (hz : |z| ≤ B) : |x + z| ≤ x + B :=
    (abs_add_le x z).trans (add_le_add (abs_of_nonneg hx).le hz)
  rw [hsplit]
  calc
    _ ≤ (q ^ m)⁻¹ * v q a b m +
        q⁻¹ * ((v q a b m * (q ^ m)⁻¹) * H edgeFactor (v q a b) m) :=
      htriangle hsingle₀ hr
    _ = _ := by ring

/-- The absolute value of the signed convolution entering the first ratio. -/
theorem abs_mixed_sum_le {q a b : ℚ} (hq : 2 ≤ q) (hv : ∀ j > 0, 0 < v q a b j)
    {m : ℕ} (hm : 0 < m) :
    |∑ i ∈ Finset.Ico 1 m, lastWeighted q a b i * mass q a b (m - i)| ≤
      v q a b m * (H edgeFactor (v q a b) m / q) := by
  rw [← mul_div_assoc]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_mixed_le hq hv hm)

end

end WengGenusTwo.CompositionBounds
