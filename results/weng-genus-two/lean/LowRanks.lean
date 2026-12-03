module

public import AllRanks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank two and rank three for the explicit genus-two masses

The geometric inputs are Weil's genus-two trace factorization and the
specializations of Weng–Zagier, equations (2), (4) and (26), at ranks two
and three. The definitions below give the literal composition sums and the
normalized quartic coefficients they determine. Identifying these with a
geometric zeta function still uses those source identities.
-/

@[expose] public section

namespace WengGenusTwo

noncomputable section

/-- The ordinary Artin zeta function written in terms of the two Weil traces. -/
def traceZ (q u v t : ℝ) : ℝ :=
  ((1 - u * t + q * t ^ 2) * (1 - v * t + q * t ^ 2)) /
    ((1 - t) * (1 - q * t))

def traceN (q u v : ℝ) : ℝ := q + 1 - u - v

def traceJ (q u v : ℝ) : ℝ := (q + 1 - u) * (q + 1 - v)

def massOne (q u v : ℝ) : ℝ := traceJ q u v / (q - 1)

def weylTwo (q u v : ℝ) : ℝ := massOne q u v * (q ^ 2 * traceZ q u v (q ^ 2)⁻¹)

def massTwo (q u v : ℝ) : ℝ := weylTwo q u v - massOne q u v ^ 2 / (q ^ 2 - 1)

def lowRankA (Q A : ℝ) : ℝ := A - Q - 1

def lowRankB (Q A B : ℝ) : ℝ := (Q - 1) * B + 2 * Q - (Q + 1) * A

/-- At rank two, `A = alpha(2) / alpha(0)` and `B = beta(0) / alpha(0)`. -/
def rankTwoA (q u v : ℝ) : ℝ :=
  traceN q u v + (q ^ 2 * massOne q u v - massOne q u v / q) / massOne q u v

def rankTwoB (q u v : ℝ) : ℝ := massTwo q u v / massOne q u v

private lemma weyl_trace_data {q u v : ℝ} (hq : 2 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    0 < traceJ q u v ∧ 0 < massOne q u v := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ q)
  have hsq : 1 < Real.sqrt q := by
    nlinarith [Real.sqrt_nonneg q]
  have hbound : 0 < q + 1 - 2 * Real.sqrt q := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hsq.ne')]
  have hj : 0 < traceJ q u v := by
    unfold traceJ
    exact mul_pos (by linarith [(abs_le.mp hu).2]) (by linarith [(abs_le.mp hv).2])
  exact ⟨hj, div_pos hj (by linarith)⟩

private lemma traceZ_at_two {q u v : ℝ} (hq : 2 ≤ q) :
    q ^ 2 * traceZ q u v (q ^ 2)⁻¹ =
      q ^ 2 + traceN q u v + q⁻¹ + (traceJ q u v + massOne q u v) / (q ^ 2 - 1) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (q - 2)]
  have hden1 : 1 - (q ^ 2)⁻¹ ≠ 0 := by
    intro h
    field_simp [hq0] at h
    exact hq2 (by linarith)
  have hden2 : 1 - q * (q ^ 2)⁻¹ ≠ 0 := by
    intro h
    field_simp [hq0] at h
    nlinarith [mul_pos (show 0 < q by linarith) (show 0 < q - 1 by linarith)]
  unfold traceZ traceN massOne traceJ
  field_simp [hq0, hq1, hq2, hden1, hden2]
  ring

/-- Cancellation in the two normalized Weng–Zagier coefficients at rank two. -/
theorem rankTwo_coefficients {q u v : ℝ} (hq : 2 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    lowRankA (q ^ 2) (rankTwoA q u v) = q - u - v - q⁻¹ ∧
    lowRankB (q ^ 2) (rankTwoA q u v) (rankTwoB q u v) =
      q ^ 2 + 2 * q - 1 - (q - 1) * (u + v) + u * v := by
  have hp := (weyl_trace_data hq hu hv).2.ne'
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (q - 2)]
  have hA : rankTwoA q u v = q ^ 2 + traceN q u v - q⁻¹ := by
    unfold rankTwoA
    field_simp [hp, hq0]
    ring
  have hB : rankTwoB q u v = q ^ 2 * traceZ q u v (q ^ 2)⁻¹ -
      massOne q u v / (q ^ 2 - 1) := by
    unfold rankTwoB massTwo weylTwo
    field_simp [hp, hq2]
  rw [hA, hB, traceZ_at_two hq]
  unfold lowRankA lowRankB traceN traceJ
  constructor
  · ring
  · field_simp [hq0, hq2]
    ring

private lemma rankTwo_closed_margins {q u v : ℝ} (hq : 2 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    CircleMargins (q ^ 2) (q - u - v - q⁻¹)
      (q ^ 2 + 2 * q - 1 - (q - 1) * (u + v) + u * v) := by
  let s := Real.sqrt q
  have hs0 : 0 ≤ s := Real.sqrt_nonneg q
  have hs2 : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hs : 1 < s := by nlinarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  obtain ⟨hul, hur⟩ := abs_le.mp hu
  obtain ⟨hvl, hvr⟩ := abs_le.mp hv
  change -(2 * s) ≤ u at hul
  change u ≤ 2 * s at hur
  change -(2 * s) ≤ v at hvl
  change v ≤ 2 * s at hvr
  let a := q - u - v - q⁻¹
  let b := q ^ 2 + 2 * q - 1 - (q - 1) * (u + v) + u * v
  have disc_identity : q ^ 2 * (a ^ 2 - 4 * (b - 2 * q ^ 2)) =
      q ^ 2 * (u - v) ^ 2 +
        (q - 1) ^ 2 * ((s - 1) ^ 2 * (5 * s ^ 2 + 2 * s + 1) +
          2 * q * (u + v + 4 * s)) := by
    dsimp [a, b]
    rw [← hs2]
    field_simp (disch := positivity)
    ring
  have disc_pos : 0 ≤ a ^ 2 - 4 * (b - 2 * q ^ 2) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < q ^ 2)
    rw [disc_identity]
    have hsum : 0 ≤ u + v + 4 * s := by linarith
    positivity
  have hsq : 4 * s < 3 * q := by
    have hm : (4 * s) ^ 2 < (3 * q) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ q - 2 by linarith) hq0.le]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hm
  have hinv : q⁻¹ ≤ q := by
    apply (inv_le_iff_one_le_mul₀ hq0).mpr
    nlinarith [sq_nonneg (q - 2)]
  have habs : |a| ≤ 4 * q := by
    apply abs_le.mpr
    dsimp [a]
    constructor <;> linarith [inv_pos.mpr hq0]
  have hvertex : 0 ≤ 16 * q ^ 2 - a ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg a) (by positivity : 0 ≤ 4 * q)).mpr habs
    rw [sq_abs] at hh
    nlinarith
  have left_identity : b + 2 * q ^ 2 - 2 * q * a =
      (q + 1 + u) * (q + 1 + v) := by
    dsimp [a, b]
    field_simp [hq0.ne']
    ring
  have hlow : 0 < q + 1 - 2 * s := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne')]
  have hleft : 0 ≤ b + 2 * q ^ 2 - 2 * q * a := by
    rw [left_identity]
    exact mul_nonneg (by linarith) (by linarith)
  have right_identity : b + 2 * q ^ 2 + 2 * q * a =
      (s - 1) ^ 3 * (5 * s + 3) +
        (2 * s - u) * (3 * q - 1 - v) +
        (2 * s - v) * (3 * q - 1 - 2 * s) := by
    dsimp [a, b]
    rw [← hs2]
    field_simp (disch := positivity)
    ring
  have hright : 0 ≤ b + 2 * q ^ 2 + 2 * q * a := by
    rw [right_identity]
    have h₁ : 0 ≤ 3 * q - 1 - 2 * s := by linarith
    have h₂ : 0 ≤ 3 * q - 1 - v := by linarith
    have h₃ : 0 ≤ 2 * s - u := by linarith
    have h₄ : 0 ≤ 2 * s - v := by linarith
    have h₅ : 0 ≤ s - 1 := by linarith
    positivity
  have hprod := mul_nonneg hleft hright
  exact ⟨disc_pos, hvertex, by linarith, by nlinarith only [hprod]⟩

/-- The rank-two masses satisfy the quartic circle criterion for every real
`q ≥ 2` and every pair of Weil traces. -/
theorem rankTwo_circleMargins {q u v : ℝ} (hq : 2 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    CircleMargins (q ^ 2) (lowRankA (q ^ 2) (rankTwoA q u v))
      (lowRankB (q ^ 2) (rankTwoA q u v) (rankTwoB q u v)) := by
  obtain ⟨ha, hb⟩ := rankTwo_coefficients hq hu hv
  rw [ha, hb]
  exact rankTwo_closed_margins hq hu hv

theorem rankTwo_allRootsOnCircle {q u v : ℝ} (hq : 2 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    AllRootsOnCircle (q ^ 2) (lowRankA (q ^ 2) (rankTwoA q u v))
      (lowRankB (q ^ 2) (rankTwoA q u v) (rankTwoB q u v)) :=
  (circleMargins_iff_allRootsOnCircle (pow_pos (by linarith) 2)).mp
    (rankTwo_circleMargins hq hu hv)

private lemma traceZ_sub_linear {q u v t : ℝ} (ht : 1 - t ≠ 0)
    (hqt : 1 - q * t ≠ 0) :
    traceZ q u v t - 1 - traceN q u v * t =
      t ^ 2 * (traceJ q u v + q - q * (q + 1) * t + q ^ 2 * t ^ 2) /
        ((1 - t) * (1 - q * t)) := by
  unfold traceZ traceN traceJ
  have htq : 1 - t * q ≠ 0 := by rwa [mul_comm t q]
  field_simp [ht, hqt, htq]
  ring

private lemma large_trace_bounds {q u v : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    0 ≤ traceN q u v ∧ traceN q u v ≤ 2 * (q + 1) ∧
      0 < massOne q u v ∧ massOne q u v ≤ 2 * q := by
  have hq0 : 0 < q := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hs2 := Real.sq_sqrt hq0.le
  have htrace : 2 * Real.sqrt q ≤ q / 4 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [mul_nonneg (show 0 ≤ q - 64 by linarith) hq0.le]
  obtain ⟨hul, hur⟩ := abs_le.mp hu
  obtain ⟨hvl, hvr⟩ := abs_le.mp hv
  have hm : traceJ q u v ≤ 2 * q * (q - 1) := by
    have h₁ : q + 1 - u ≤ (4 / 3 : ℝ) * q := by linarith
    have h₂ : q + 1 - v ≤ (4 / 3 : ℝ) * q := by linarith
    have h₃ : 0 ≤ q + 1 - v := by linarith
    unfold traceJ
    calc
      (q + 1 - u) * (q + 1 - v) ≤ ((4 / 3) * q) * ((4 / 3) * q) :=
        mul_le_mul h₁ h₂ h₃ (by positivity)
      _ ≤ 2 * q * (q - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ q - 64 by linarith) hq0.le]
  refine ⟨?_, ?_, (weyl_trace_data (by linarith) hu hv).2, ?_⟩
  · unfold traceN
    linarith
  · unfold traceN
    linarith
  · unfold massOne
    exact (div_le_iff₀ (by linarith)).mpr hm

/-- Positive and upper bounds for the Artin zeta tail on the interval
needed for the rank-three Weyl factors. -/
private lemma traceZ_tail_bounds {q u v t : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q)
    (ht : 0 ≤ t) (htq : q * t ≤ q⁻¹) :
    0 ≤ traceZ q u v t - 1 - traceN q u v * t ∧
      traceZ q u v t - 1 - traceN q u v * t ≤ 6 * q ^ 2 * t ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hqm : 0 ≤ q * t := mul_nonneg hq0.le ht
  have ht_le : t ≤ q * t := by nlinarith [mul_nonneg ht (show 0 ≤ q - 1 by linarith)]
  have hfrac : q⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hq0]
    linarith
  have ht4 : t ≤ 1 / 4 := ht_le.trans (htq.trans hfrac)
  have hqt4 : q * t ≤ 1 / 4 := htq.trans hfrac
  have hden : (1 / 2 : ℝ) ≤ (1 - t) * (1 - q * t) := by
    have hm := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - t by linarith)
      (show (3 / 4 : ℝ) ≤ 1 - q * t by linarith) (by norm_num) (by linarith)
    linarith
  have hp := (large_trace_bounds hq hu hv).2.2.2
  have hj : traceJ q u v ≤ 2 * q * (q - 1) :=
    (div_le_iff₀ (by linarith)).mp hp
  have hj0 := (weyl_trace_data (by linarith) hu hv).1
  have hsub : q * (q + 1) * t ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left htq (show 0 ≤ q + 1 by linarith)
    have hi : (q + 1) * q⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hq0]
      linarith
    calc
      q * (q + 1) * t = (q + 1) * (q * t) := by ring
      _ ≤ (q + 1) * q⁻¹ := hm
      _ ≤ 2 := hi
  have hsq : q ^ 2 * t ^ 2 ≤ 1 := by
    rw [← mul_pow]
    simpa only [one_pow] using (sq_le_sq₀ hqm (zero_le_one (α := ℝ))).mpr
      (show q * t ≤ 1 by linarith only [hqt4])
  have hc : 0 ≤ traceJ q u v + q - q * (q + 1) * t + q ^ 2 * t ^ 2 := by
    linarith [mul_nonneg (sq_nonneg q) (sq_nonneg t)]
  have hC : traceJ q u v + q - q * (q + 1) * t + q ^ 2 * t ^ 2 ≤ 3 * q ^ 2 := by
    nlinarith only [hj, hsq, show 0 ≤ q * (q + 1) * t by positivity,
      hq, sq_nonneg (q - 64)]
  rw [traceZ_sub_linear (by linarith : 1 - t ≠ 0) (by linarith : 1 - q * t ≠ 0)]
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg t) hc) (by linarith)
  · apply (div_le_iff₀ (by linarith : 0 < (1 - t) * (1 - q * t))).mpr
    calc
      t ^ 2 * (traceJ q u v + q - q * (q + 1) * t + q ^ 2 * t ^ 2)
          ≤ t ^ 2 * (3 * q ^ 2) := mul_le_mul_of_nonneg_left hC (sq_nonneg t)
      _ = (6 * q ^ 2 * t ^ 2) * (1 / 2) := by ring
      _ ≤ (6 * q ^ 2 * t ^ 2) * ((1 - t) * (1 - q * t)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private lemma large_trace_evaluations {q u v : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    1 ≤ traceZ q u v (q ^ 2)⁻¹ ∧
      0 ≤ q ^ 3 * traceZ q u v (q ^ 3)⁻¹ - q ^ 3 - traceN q u v ∧
      q ^ 3 * traceZ q u v (q ^ 3)⁻¹ - q ^ 3 - traceN q u v ≤ 11 / q := by
  have hq0 : 0 < q := by linarith
  have hN := (large_trace_bounds hq hu hv).1
  have hm₂ : q * (q ^ 2)⁻¹ = q⁻¹ := by field_simp
  have hm₃ : q * (q ^ 3)⁻¹ = (q ^ 2)⁻¹ := by field_simp
  have hi : (q ^ 2)⁻¹ ≤ q⁻¹ := by
    apply inv_anti₀ hq0
    nlinarith [mul_nonneg hq0.le (show 0 ≤ q - 1 by linarith)]
  have h₂ := (traceZ_tail_bounds hq hu hv (by positivity) hm₂.le).1
  have ⟨h₃l, h₃r⟩ := traceZ_tail_bounds hq hu hv (by positivity) (hm₃.trans_le hi)
  have h₃i : q ^ 3 * (q ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h₃eq : q ^ 3 * traceZ q u v (q ^ 3)⁻¹ - q ^ 3 - traceN q u v =
      q ^ 3 * (traceZ q u v (q ^ 3)⁻¹ - 1 - traceN q u v * (q ^ 3)⁻¹) := by
    linear_combination traceN q u v * h₃i
  refine ⟨by linarith [mul_nonneg hN (show 0 ≤ (q ^ 2)⁻¹ by positivity)], ?_, ?_⟩
  · rw [h₃eq]
    positivity
  · rw [h₃eq]
    calc
      _ ≤ q ^ 3 * (6 * q ^ 2 * ((q ^ 3)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left h₃r (by positivity)
      _ = 6 / q := by field_simp
      _ ≤ 11 / q := by gcongr; norm_num


/-- Contributions of the two compositions of two to the first and last
weighted masses, and of the lone composition of one to the mixed term. -/
def rankThreeAFrom (q N p w : ℝ) : ℝ :=
  N + (q ^ 3 * w - q ^ 2 * p ^ 2 / (q ^ 2 - 1) -
    (w / q ^ 2 - p ^ 2 / (q * (q ^ 2 - 1))) - p ^ 2 / q) /
      (w - p ^ 2 / (q ^ 2 - 1))

/-- The four compositions of three give the terms `(3), (1,2), (2,1), (1,1,1)`. -/
def rankThreeBFrom (q p w z : ℝ) : ℝ :=
  (w * z - 2 * p * w / (q ^ 3 - 1) + p ^ 3 / (q ^ 2 - 1) ^ 2) /
    (w - p ^ 2 / (q ^ 2 - 1))

/-- At rank three, `A = alpha(3) / alpha(0)` and `B = beta(0) / alpha(0)`. -/
def rankThreeA (q u v : ℝ) : ℝ :=
  rankThreeAFrom q (traceN q u v) (massOne q u v) (weylTwo q u v)

def rankThreeB (q u v : ℝ) : ℝ :=
  rankThreeBFrom q (massOne q u v) (weylTwo q u v)
    (q ^ 3 * traceZ q u v (q ^ 3)⁻¹)

set_option maxHeartbeats 700000 in
private lemma rankThree_scalar_estimates {q N p w z : ℝ} (hq : 64 ≤ q)
    (hN₀ : 0 ≤ N) (hN : N ≤ 2 * (q + 1)) (hp₀ : 0 < p) (hp : p ≤ 2 * q)
    (hw : p * q ^ 2 ≤ w) (hz₀ : 0 ≤ z - q ^ 3 - N) (hz : z - q ^ 3 - N ≤ 11 / q) :
    |rankThreeAFrom q N p w - q ^ 3 - N| ≤ 3 ∧
      |rankThreeBFrom q p w z - rankThreeAFrom q N p w| ≤ 17 / q := by
  let A := rankThreeAFrom q N p w
  let B := rankThreeBFrom q p w z
  let d := q ^ 2 - 1
  let M := w - p ^ 2 / d
  let r := p ^ 2 / w
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q + 1 := by linarith
  have hq₂ : 0 < q ^ 2 := by positivity
  have hQ : 0 < q ^ 3 - 1 := by
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 64 by linarith),
      sq_nonneg (q - 64)]
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hd₂ : 2 * q ≤ d := by
    dsimp [d]
    nlinarith [sq_nonneg (q - 64)]
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hd₂
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr : r ≤ 2 / q := by
    calc
      r ≤ p ^ 2 / (p * q ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) hw
      _ = p / q ^ 2 := by field_simp
      _ ≤ (2 * q) / q ^ 2 := div_le_div_of_nonneg_right hp hq₂.le
      _ = 2 / q := by field_simp
  have hrd : r / d ≤ 1 / q ^ 2 := by
    calc
      r / d ≤ (2 / q) / d := div_le_div_of_nonneg_right hr hd.le
      _ ≤ (2 / q) / (2 * q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd₂
      _ = 1 / q ^ 2 := by field_simp
  have hi₂ : 1 / q ^ 2 ≤ 1 / 64 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (q - 64)]
  have hden : 0 < 1 - r / d := by linarith
  have hwr : w * r = p ^ 2 := by dsimp [r]; field_simp
  have hM : M = w * (1 - r / d) := by
    dsimp [M]
    rw [mul_sub, mul_one, ← mul_div_assoc, hwr]
  have hM₀ : 0 < M := hM ▸ mul_pos hw₀ hden
  have hA : (A - N) * M = q ^ 3 * w - q ^ 2 * p ^ 2 / d -
      (w / q ^ 2 - p ^ 2 / (q * d)) - p ^ 2 / q := by
    apply (eq_div_iff hM₀.ne').mp
    change N + _ - N = _
    ring
  have hB : B * M = w * z - 2 * p * w / (q ^ 3 - 1) + p ^ 3 / d ^ 2 :=
    (eq_div_iff hM₀.ne').mp rfl
  have hAnorm : (A - q ^ 3 - N) * (1 - r / d) =
      q ^ 2 * r / (q + 1) - 1 / q ^ 2 + r / (q * d) - r / q := by
    apply mul_left_cancel₀ hw₀.ne'
    calc
      w * ((A - q ^ 3 - N) * (1 - r / d)) = (A - N) * M - q ^ 3 * M := by
        rw [hM]
        ring
      _ = _ := by
        rw [hA]
        dsimp only [M]
        rw [← hwr]
        dsimp only [d]
        field_simp [hq₀.ne', hq₁.ne', show q ^ 2 - 1 ≠ 0 from hd.ne']
        ring
  have hBnorm : (B - A) * (1 - r / d) =
      (z - q ^ 3 - N) + 1 / q ^ 2 - 2 * p / (q ^ 3 - 1) + p * r / d ^ 2 +
        r * ((q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d)) := by
    apply mul_left_cancel₀ hw₀.ne'
    calc
      w * ((B - A) * (1 - r / d)) = B * M - (A - N) * M - N * M := by
        rw [hM]
        ring
      _ = _ := by
        rw [hB, hA]
        have hp₃ : p ^ 3 = p * (w * r) := by rw [hwr]; ring
        rw [hp₃]
        dsimp only [M]
        rw [← hwr]
        dsimp only [d]
        field_simp [hq₀.ne', hQ.ne', show q ^ 2 - 1 ≠ 0 from hd.ne']
        ring
  have hAterm : q ^ 2 * r / (q + 1) ≤ 2 := by
    apply (div_le_iff₀ hq₁).mpr
    have hm := mul_le_mul_of_nonneg_left hr hq₂.le
    have he : q ^ 2 * (2 / q) = 2 * q := by field_simp
    rw [he] at hm
    linarith
  have hAtail : r / (q * d) ≤ 1 / q ^ 2 := by
    calc
      r / (q * d) = (r / d) / q := by rw [mul_comm q d, ← div_div]
      _ ≤ r / d := div_le_self (by positivity) (by linarith)
      _ ≤ 1 / q ^ 2 := hrd
  have hAr : r / q ≤ 2 / q ^ 2 := by
    calc
      r / q ≤ (2 / q) / q := div_le_div_of_nonneg_right hr hq₀.le
      _ = 2 / q ^ 2 := by rw [div_div, pow_two]
  have hAabs : |q ^ 2 * r / (q + 1) - 1 / q ^ 2 + r / (q * d) - r / q|
      ≤ 2 + 4 / q ^ 2 := by
    apply abs_le.mpr
    have h₁ : 0 ≤ q ^ 2 * r / (q + 1) := by positivity
    have h₂ : 0 ≤ r / (q * d) := by positivity
    have h₃ : 0 ≤ r / q := by positivity
    have h₄ : 0 ≤ 1 / q ^ 2 := by positivity
    simp only [div_eq_mul_inv, one_mul] at hAterm hAtail hAr h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [hAterm, hAtail, hAr, h₁, h₂, h₃, h₄]
  have hBterm : 2 * p / (q ^ 3 - 1) ≤ 5 / q ^ 2 := by
    calc
      2 * p / (q ^ 3 - 1) ≤ (4 * q) / (q ^ 3 - 1) :=
        div_le_div_of_nonneg_right (by linarith) hQ.le
      _ ≤ 5 / q ^ 2 := by
        apply (div_le_div_iff₀ hQ hq₂).mpr
        nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 64 by linarith),
          sq_nonneg (q - 64)]
  have hBpr : p * r / d ^ 2 ≤ 1 / q ^ 2 := by
    have he : (2 * q) * (2 / q) = 4 := by field_simp; ring
    have hmul := (mul_le_mul hp hr hr₀.le (by positivity : 0 ≤ 2 * q)).trans_eq he
    have hdsq := (sq_le_sq₀ (by positivity : 0 ≤ 2 * q) hd.le).mpr hd₂
    calc
      p * r / d ^ 2 ≤ 4 / d ^ 2 := div_le_div_of_nonneg_right hmul (by positivity)
      _ ≤ 4 / (2 * q) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hdsq
      _ = 1 / q ^ 2 := by field_simp; ring
  have hbracket₀ : 0 ≤ (q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d) := by
    have h : 0 ≤ q ^ 2 - 2 := by nlinarith only [hq, sq_nonneg (q - 64)]
    exact add_nonneg (div_nonneg (add_nonneg (sq_nonneg q) hN₀) hd.le)
      (div_nonneg h (mul_nonneg hq₀.le hd.le))
  have hbracket : (q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d) ≤ 2 := by
    have h₁ : (q ^ 2 + N) / d ≤ 3 / 2 := by
      apply (div_le_iff₀ hd).mpr
      dsimp [d]
      nlinarith only [hN, hq, sq_nonneg (q - 64)]
    have h₂ : (q ^ 2 - 2) / (q * d) ≤ 1 / 2 := by
      calc
        (q ^ 2 - 2) / (q * d) = ((q ^ 2 - 2) / d) / q := by rw [mul_comm q d, ← div_div]
        _ ≤ 1 / q := div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr (by dsimp [d]; linarith only))
          hq₀.le
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hq])
    linarith only [h₁, h₂]
  have hBrt : r * ((q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d)) ≤ 4 / q := by
    calc
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left hbracket hr₀.le
      _ ≤ (2 / q) * 2 := mul_le_mul_of_nonneg_right hr (by norm_num)
      _ = 4 / q := by ring
  have hBabs : |(z - q ^ 3 - N) + 1 / q ^ 2 - 2 * p / (q ^ 3 - 1) + p * r / d ^ 2 +
      r * ((q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d))| ≤
      15 / q + 7 / q ^ 2 := by
    apply abs_le.mpr
    have h₁ : 0 ≤ 1 / q ^ 2 := by positivity
    have h₂ : 0 ≤ 2 * p / (q ^ 3 - 1) := by positivity
    have h₃ : 0 ≤ p * r / d ^ 2 := by positivity
    have h₄ : 0 ≤ r * ((q ^ 2 + N) / d + (q ^ 2 - 2) / (q * d)) := by positivity
    have h₅ : 0 ≤ 1 / q := by positivity
    simp only [div_eq_mul_inv, one_mul] at hz₀ hz hBterm hBpr hBrt h₁ h₂ h₃ h₄ h₅ ⊢
    constructor <;> linarith only [hz₀, hz, hBterm, hBpr, hBrt, h₁, h₂, h₃, h₄, h₅]
  rw [← hAnorm, abs_mul, abs_of_pos hden] at hAabs
  rw [← hBnorm, abs_mul, abs_of_pos hden] at hBabs
  refine ⟨?_, ?_⟩
  · change |A - q ^ 3 - N| ≤ 3
    apply le_of_mul_le_mul_right _ hden
    calc
      _ ≤ 2 + 4 / q ^ 2 := hAabs
      _ ≤ 3 * (1 - r / d) := by
        simp only [div_eq_mul_inv, one_mul] at hrd hi₂ ⊢
        linarith only [hrd, hi₂]
  · change |B - A| ≤ 17 / q
    apply le_of_mul_le_mul_right _ hden
    have h₁ : 7 / q ^ 2 ≤ 1 / q := by
      apply (div_le_div_iff₀ hq₂ hq₀).mpr
      nlinarith only [hN, hq, sq_nonneg (q - 64)]
    have h₂ : (17 / q) * (r / d) ≤ 1 / q := by
      calc
        _ ≤ (17 / q) * (1 / 64) :=
          mul_le_mul_of_nonneg_left (hrd.trans hi₂) (by positivity)
        _ ≤ 1 / q := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by norm_num) hq₀.le
    calc
      _ ≤ 15 / q + 7 / q ^ 2 := hBabs
      _ ≤ (17 / q) * (1 - r / d) := by
        rw [mul_sub, mul_one]
        simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
        linarith only [h₁, h₂]

private lemma rankThree_normalized_estimates {q N A B : ℝ} (hq : 64 ≤ q)
    (hN₀ : 0 ≤ N) (hN : N ≤ 2 * (q + 1))
    (hA : |A - q ^ 3 - N| ≤ 3) (hB : |B - A| ≤ 17 / q) :
    |lowRankA (q ^ 3) A| < Real.sqrt (q ^ 3) / 2 ∧
      |lowRankB (q ^ 3) A B| < q ^ 3 / 2 := by
  have hq₀ : 0 < q := by linarith
  have hq₃ : 0 < q ^ 3 := by positivity
  have hQ : 0 ≤ q ^ 3 - 1 := by
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 64 by linarith),
      sq_nonneg (q - 64)]
  have heq : Real.sqrt (q ^ 3) = q * Real.sqrt q := by
    rw [show q ^ 3 = q ^ 2 * q by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hq₀.le]
  have hroot : 8 ≤ Real.sqrt q := by
    have h := Real.sqrt_le_sqrt hq
    rw [show Real.sqrt (64 : ℝ) = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)] at h
    exact h
  obtain ⟨hAl, hAr⟩ := abs_le.mp hA
  have hal : |lowRankA (q ^ 3) A| ≤ 2 * q + 4 := by
    unfold lowRankA
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hAQ : |A - q ^ 3| ≤ 2 * q + 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · rw [heq]
    refine hal.trans_lt ?_
    have hm := mul_le_mul_of_nonneg_left hroot hq₀.le
    linarith
  · have hid : lowRankB (q ^ 3) A B = (q ^ 3 - 1) * (B - A) - 2 * (A - q ^ 3) := by
      unfold lowRankB
      ring
    have hsub : 17 / q ≤ 1 / 3 := by
      apply (div_le_iff₀ hq₀).mpr
      linarith
    have hcube : (64 : ℝ) ^ 2 * q ≤ q ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (by norm_num) hq₀.le).mpr hq) hq₀.le
      nlinarith only [hm]
    rw [hid]
    calc
      _ ≤ |(q ^ 3 - 1) * (B - A)| + |2 * (A - q ^ 3)| := abs_sub _ _
      _ = (q ^ 3 - 1) * |B - A| + 2 * |A - q ^ 3| := by
        rw [abs_mul, abs_of_nonneg hQ, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ ≤ (q ^ 3 - 1) * (1 / 3) + 2 * (2 * q + 5) :=
        add_le_add (mul_le_mul_of_nonneg_left (hB.trans hsub) hQ)
          (mul_le_mul_of_nonneg_left hAQ (by norm_num))
      _ < q ^ 3 / 2 := by linarith only [hq, hcube]

/-- At rank three and `q ≥ 64`, the explicit source masses give both ratio
estimates and the strict coefficient bounds. Only the ordinary genus-two
Weil trace bounds enter the arithmetic proof. -/
theorem rankThree_estimates {q u v : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    |rankThreeA q u v - q ^ 3 - traceN q u v| ≤ 3 ∧
    |rankThreeB q u v - rankThreeA q u v| ≤ 17 / q ∧
    |lowRankA (q ^ 3) (rankThreeA q u v)| < Real.sqrt (q ^ 3) / 2 ∧
    |lowRankB (q ^ 3) (rankThreeA q u v) (rankThreeB q u v)| < q ^ 3 / 2 := by
  obtain ⟨hNl, hNr, hpl, hpr⟩ := large_trace_bounds hq hu hv
  obtain ⟨h₂, h₃l, h₃r⟩ := large_trace_evaluations hq hu hv
  have hw : massOne q u v * q ^ 2 ≤ weylTwo q u v := by
    unfold weylTwo
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ q ^ 2 by positivity)
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_left hmul hpl.le
  have ⟨hA, hB⟩ := rankThree_scalar_estimates hq hNl hNr hpl hpr hw h₃l h₃r
  exact ⟨hA, hB, rankThree_normalized_estimates hq hNl hNr hA hB⟩

theorem rankThree_circleMargins {q u v : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    CircleMargins (q ^ 3) (lowRankA (q ^ 3) (rankThreeA q u v))
      (lowRankB (q ^ 3) (rankThreeA q u v) (rankThreeB q u v)) := by
  obtain ⟨_, _, ha, hb⟩ := rankThree_estimates hq hu hv
  exact circleMargins_of_small_coefficients (pow_pos (by linarith) 3) ha hb

theorem rankThree_allRootsOnCircle {q u v : ℝ} (hq : 64 ≤ q)
    (hu : |u| ≤ 2 * Real.sqrt q) (hv : |v| ≤ 2 * Real.sqrt q) :
    AllRootsOnCircle (q ^ 3) (lowRankA (q ^ 3) (rankThreeA q u v))
      (lowRankB (q ^ 3) (rankThreeA q u v) (rankThreeB q u v)) :=
  (circleMargins_iff_allRootsOnCircle (pow_pos (by linarith) 3)).mp
    (rankThree_circleMargins hq hu hv)



open scoped BigOperators

private def singleOne : Composition 1 := Composition.single 1 (by decide)

private def singleTwo : Composition 2 := Composition.single 2 (by decide)

private def singleThree : Composition 3 := Composition.single 3 (by decide)

private def oneTwo : Composition 3 := singleOne.append singleTwo

private def twoOne : Composition 3 := singleTwo.append singleOne

private lemma composition_one :
    (Finset.univ : Finset (Composition 1)) = {singleOne} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [composition_card]

private lemma composition_two :
    (Finset.univ : Finset (Composition 2)) = {singleTwo, Composition.ones 2} := by
  have h : singleTwo ≠ Composition.ones 2 := by
    intro h
    have he := congrArg Composition.blocks h
    change [2] = [1, 1] at he
    contradiction
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [composition_card, h]

private lemma composition_three :
    (Finset.univ : Finset (Composition 3)) =
      {singleThree, oneTwo, twoOne, Composition.ones 3} := by
  have h₁ : singleThree ≠ oneTwo := by
    intro h
    have he := congrArg Composition.blocks h
    change [3] = [1, 2] at he
    contradiction
  have h₂ : singleThree ≠ twoOne := by
    intro h
    have he := congrArg Composition.blocks h
    change [3] = [2, 1] at he
    contradiction
  have h₃ : singleThree ≠ Composition.ones 3 := by
    intro h
    have he := congrArg Composition.blocks h
    change [3] = [1, 1, 1] at he
    contradiction
  have h₄ : oneTwo ≠ twoOne := by
    intro h
    have he := congrArg Composition.blocks h
    change [1, 2] = [2, 1] at he
    contradiction
  have h₅ : oneTwo ≠ Composition.ones 3 := by
    intro h
    have he := congrArg Composition.blocks h
    change [1, 2] = [1, 1, 1] at he
    contradiction
  have h₆ : twoOne ≠ Composition.ones 3 := by
    intro h
    have he := congrArg Composition.blocks h
    change [2, 1] = [1, 1, 1] at he
    contradiction
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [composition_card, h₁, h₂, h₃, h₄, h₅, h₆]

private lemma mass_one_expansion (q a b : ℚ) :
    mass q a b 1 = WengGenusTwo.v q a b 1 := by
  simp only [mass, composition_one, Finset.sum_singleton]
  simp [singleOne, weight, adjacentDenominator, Composition.single_blocks]

private lemma first_one_expansion (q a b : ℚ) :
    firstWeighted q a b 1 = q ^ 2 * WengGenusTwo.v q a b 1 := by
  simp [firstWeighted, composition_one, singleOne, weight, adjacentDenominator,
    Composition.single_blocks]

private lemma last_one_expansion (q a b : ℚ) :
    lastWeighted q a b 1 = WengGenusTwo.v q a b 1 / q := by
  simp [lastWeighted, composition_one, singleOne, weight, adjacentDenominator,
    Composition.single_blocks, div_eq_mul_inv, mul_comm]

private lemma singleTwo_not_mem : singleTwo ∉ ({Composition.ones 2} : Finset _) := by decide

private lemma mass_two_expansion (q a b : ℚ) :
    mass q a b 2 = WengGenusTwo.v q a b 2 - (WengGenusTwo.v q a b 1) ^ 2 / (q ^ 2 - 1) := by
  simp only [mass, composition_two,
    Finset.sum_insert singleTwo_not_mem,
    Finset.sum_singleton]
  change weight q a b [2] + weight q a b [1, 1] = _
  norm_num [weight, adjacentDenominator]
  rw [show 1 - q ^ 2 = -(q ^ 2 - 1) by ring, div_neg]
  ring

private lemma first_two_expansion (q a b : ℚ) :
    firstWeighted q a b 2 = q ^ 3 * WengGenusTwo.v q a b 2 -
      q ^ 2 * (WengGenusTwo.v q a b 1) ^ 2 / (q ^ 2 - 1) := by
  simp only [firstWeighted, composition_two,
    Finset.sum_insert singleTwo_not_mem,
    Finset.sum_singleton]
  change q ^ 3 * weight q a b [2] + q ^ 2 * weight q a b [1, 1] = _
  norm_num [weight, adjacentDenominator]
  rw [show 1 - q ^ 2 = -(q ^ 2 - 1) by ring, div_neg]
  ring

private lemma last_two_expansion (q a b : ℚ) :
    lastWeighted q a b 2 = WengGenusTwo.v q a b 2 / q ^ 2 -
      (WengGenusTwo.v q a b 1) ^ 2 / (q * (q ^ 2 - 1)) := by
  simp only [lastWeighted, composition_two,
    Finset.sum_insert singleTwo_not_mem,
    Finset.sum_singleton]
  change (q ^ 2)⁻¹ * weight q a b [2] + (q ^ 1)⁻¹ * weight q a b [1, 1] = _
  norm_num [weight, adjacentDenominator]
  rw [show 1 - q ^ 2 = -(q ^ 2 - 1) by ring, div_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma mass_three_expansion (q a b : ℚ) :
    mass q a b 3 = WengGenusTwo.v q a b 3 -
      2 * WengGenusTwo.v q a b 1 * WengGenusTwo.v q a b 2 / (q ^ 3 - 1) +
      (WengGenusTwo.v q a b 1) ^ 3 / (q ^ 2 - 1) ^ 2 := by
  simp only [mass, composition_three,
    Finset.sum_insert (by decide : singleThree ∉ {oneTwo, twoOne, Composition.ones 3}),
    Finset.sum_insert (by decide : oneTwo ∉ {twoOne, Composition.ones 3}),
    Finset.sum_insert (by decide : twoOne ∉ {Composition.ones 3}),
    Finset.sum_singleton]
  change weight q a b [3] + (weight q a b [1, 2] + (weight q a b [2, 1] +
    weight q a b [1, 1, 1])) = _
  norm_num [weight, adjacentDenominator]
  simp only [show 1 - q ^ 2 = -(q ^ 2 - 1) by ring,
    show 1 - q ^ 3 = -(q ^ 3 - 1) by ring, div_neg, ← pow_two]
  ring

private lemma trace_numerator {q a b : ℚ} {u v : ℝ}
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ)) (t : ℚ) :
    ((numerator q a b t : ℚ) : ℝ) =
      (1 - u * (t : ℝ) + (q : ℝ) * (t : ℝ) ^ 2) *
      (1 - v * (t : ℝ) + (q : ℝ) * (t : ℝ) ^ 2) := by
  unfold numerator
  push_cast
  rw [ha, hb]
  ring

private lemma trace_completed_artin {q a b : ℚ} {u v : ℝ}
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ)) (t : ℚ) :
    (completedArtin q a b t : ℝ) = traceZ (q : ℝ) u v (t : ℝ) / (t : ℝ) := by
  unfold completedArtin traceZ
  push_cast
  rw [trace_numerator ha hb, div_div]
  ring

private lemma trace_weyl_factors {q a b : ℚ} {u v : ℝ}
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ)) :
    (WengGenusTwo.v q a b 1 : ℝ) = massOne (q : ℝ) u v ∧
    (WengGenusTwo.v q a b 2 : ℝ) = weylTwo (q : ℝ) u v ∧
    (WengGenusTwo.v q a b 3 : ℝ) = weylTwo (q : ℝ) u v *
      ((q : ℝ) ^ 3 * traceZ (q : ℝ) u v ((q : ℝ) ^ 3)⁻¹) := by
  have h₁ : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  have h₂ : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  have h₃ : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have hm : ((numerator q a b 1 : ℚ) : ℝ) / ((q : ℝ) - 1) = massOne (q : ℝ) u v := by
    rw [trace_numerator ha hb]
    norm_num [massOne, traceJ]
    congr 1; ring
  simp only [WengGenusTwo.v, Nat.reduceEqDiff, ite_false, h₁, h₂, h₃, Finset.prod_empty,
    Finset.prod_singleton, Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)), mul_one]
  push_cast
  rw [trace_completed_artin ha hb, trace_completed_artin ha hb, hm]
  simp only [Rat.cast_inv, Rat.cast_pow, div_inv_eq_mul, weylTwo]
  exact ⟨trivial, by ring, by ring⟩

/-- The rank-two composition coefficients are the specialization of the normalized
Weng–Zagier formulas in the Artin trace variables. -/
theorem rankCoefficients_two_eq {q a b : ℚ} {u v : ℝ}
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ)) :
    ((rankCoefficients q a b 2).1 : ℝ) =
      lowRankA ((q : ℝ) ^ 2) (rankTwoA (q : ℝ) u v) ∧
    ((rankCoefficients q a b 2).2 : ℝ) =
      lowRankB ((q : ℝ) ^ 2) (rankTwoA (q : ℝ) u v) (rankTwoB (q : ℝ) u v) := by
  have hI : Finset.Ico 1 1 = (∅ : Finset ℕ) := by decide
  obtain ⟨h₁, h₂, _⟩ := trace_weyl_factors ha hb
  norm_num [rankCoefficients, hI, mass_one_expansion, first_one_expansion, last_one_expansion,
    mass_two_expansion]
  rw [h₁, h₂, ha]
  unfold lowRankA lowRankB rankTwoA rankTwoB traceN massTwo
  constructor <;> ring

/-- The rank-three composition coefficients are the specialization of the normalized
Weng–Zagier formulas in the Artin trace variables. -/
theorem rankCoefficients_three_eq {q a b : ℚ} {u v : ℝ}
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ)) :
    ((rankCoefficients q a b 3).1 : ℝ) =
      lowRankA ((q : ℝ) ^ 3) (rankThreeA (q : ℝ) u v) ∧
    ((rankCoefficients q a b 3).2 : ℝ) =
      lowRankB ((q : ℝ) ^ 3) (rankThreeA (q : ℝ) u v) (rankThreeB (q : ℝ) u v) := by
  have hI : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  obtain ⟨h₁, h₂, h₃⟩ := trace_weyl_factors ha hb
  norm_num [rankCoefficients, hI, mass_one_expansion, last_one_expansion,
    mass_two_expansion, first_two_expansion, last_two_expansion, mass_three_expansion]
  rw [h₁, h₂, h₃, ha]
  unfold lowRankA lowRankB rankThreeA rankThreeB rankThreeAFrom rankThreeBFrom traceN
  constructor <;> ring

/-- The general composition formula has circle margins at rank two, given
the trace factorization of its Artin input. -/
theorem rankCoefficients_two_circleMargins {q a b : ℚ} {u v : ℝ} (hq : (2 : ℝ) ≤ q)
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ))
    (hu : |u| ≤ 2 * Real.sqrt (q : ℝ)) (hv : |v| ≤ 2 * Real.sqrt (q : ℝ)) :
    CircleMargins (q ^ 2) (rankCoefficients q a b 2).1 (rankCoefficients q a b 2).2 := by
  obtain ⟨ha₂, hb₂⟩ := rankCoefficients_two_eq ha hb
  have hm := rankTwo_circleMargins hq hu hv
  rw [← ha₂, ← hb₂] at hm
  unfold CircleMargins at *
  exact_mod_cast hm

/-- The general composition formula has circle margins at rank three and
`q ≥ 64`, given the trace factorization of its Artin input. -/
theorem rankCoefficients_three_circleMargins {q a b : ℚ} {u v : ℝ} (hq : (64 : ℝ) ≤ q)
    (ha : (a : ℝ) = -u - v) (hb : (b : ℝ) = u * v + 2 * (q : ℝ))
    (hu : |u| ≤ 2 * Real.sqrt (q : ℝ)) (hv : |v| ≤ 2 * Real.sqrt (q : ℝ)) :
    CircleMargins (q ^ 3) (rankCoefficients q a b 3).1 (rankCoefficients q a b 3).2 := by
  obtain ⟨ha₃, hb₃⟩ := rankCoefficients_three_eq ha hb
  have hm := rankThree_circleMargins hq hu hv
  rw [← ha₃, ← hb₃] at hm
  unfold CircleMargins at *
  exact_mod_cast hm


private lemma artin_traces_of_circleMargins {q a b : ℚ} (hq : (0 : ℝ) < q)
    (hm : CircleMargins q a b) :
    ∃ u v : ℝ, (a : ℝ) = -u - v ∧ (b : ℝ) = u * v + 2 * (q : ℝ) ∧
      |u| ≤ 2 * Real.sqrt (q : ℝ) ∧ |v| ≤ 2 * Real.sqrt (q : ℝ) := by
  have hreal : CircleMargins (q : ℝ) (a : ℝ) (b : ℝ) := by
    unfold CircleMargins at *
    exact_mod_cast hm
  obtain ⟨u, v, hsum, hprod, hlu, huv, hvr⟩ := (real_pair_iff_margins hq).mp hreal
  exact ⟨u, v, by linarith, by linarith, abs_le.mpr ⟨hlu, huv.trans hvr⟩,
    abs_le.mpr ⟨hlu.trans huv, hvr⟩⟩

/-- Rank two follows from the Artin circle criterion over every field size. -/
theorem rankCoefficients_two_circleMargins_of_artinMargins {q a b : ℚ} (hq : (2 : ℝ) ≤ q)
    (hm : CircleMargins q a b) :
    CircleMargins (q ^ 2) (rankCoefficients q a b 2).1 (rankCoefficients q a b 2).2 := by
  obtain ⟨u, v, ha, hb, hu, hv⟩ := artin_traces_of_circleMargins (by linarith) hm
  exact rankCoefficients_two_circleMargins hq ha hb hu hv

/-- Rank three follows from the Artin circle criterion when `q ≥ 64`. -/
theorem rankCoefficients_three_circleMargins_of_artinMargins {q a b : ℚ}
    (hq : (64 : ℝ) ≤ q) (hm : CircleMargins q a b) :
    CircleMargins (q ^ 3) (rankCoefficients q a b 3).1 (rankCoefficients q a b 3).2 := by
  obtain ⟨u, v, ha, hb, hu, hv⟩ := artin_traces_of_circleMargins (by linarith) hm
  exact rankCoefficients_three_circleMargins hq ha hb hu hv

end

end WengGenusTwo

#print axioms WengGenusTwo.rankTwo_coefficients
#print axioms WengGenusTwo.rankTwo_circleMargins
#print axioms WengGenusTwo.rankTwo_allRootsOnCircle

#print axioms WengGenusTwo.rankThree_estimates
#print axioms WengGenusTwo.rankThree_circleMargins
#print axioms WengGenusTwo.rankThree_allRootsOnCircle

#print axioms WengGenusTwo.rankCoefficients_two_eq
#print axioms WengGenusTwo.rankCoefficients_two_circleMargins
#print axioms WengGenusTwo.rankCoefficients_two_circleMargins_of_artinMargins
#print axioms WengGenusTwo.rankCoefficients_three_eq
#print axioms WengGenusTwo.rankCoefficients_three_circleMargins
#print axioms WengGenusTwo.rankCoefficients_three_circleMargins_of_artinMargins
