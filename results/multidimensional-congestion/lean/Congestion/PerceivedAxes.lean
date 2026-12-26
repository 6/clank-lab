import Congestion.Game

open scoped BigOperators

namespace Congestion

noncomputable def perceivedU (d : ℕ) : ℝ := 1 + (4 * d / 3 : ℝ) / (2 * scale d)

noncomputable def perceivedV (d : ℕ) : ℝ := 4 * d / 3

/-- Weighted equilibrium latency minus squared full load on a unit-slope resource. -/
def perceivedH {d : ℕ} (u v a : ℝ) (b : Fin d → ℝ) : ℝ :=
  (u - 1) * a ^ 2 + (u + v - 2) * a * (∑ i, b i) +
    v * (∑ i, b i ^ 2) - (∑ i, b i) ^ 2

private theorem perceivedU_formula {d : ℕ} (hd : 2 ≤ d) :
    perceivedU d = 1 + 4 * scale d ^ 2 / 3 := by
  obtain ⟨ht, hd'⟩ := scale_spec hd
  have ht₀ : scale d ≠ 0 := by linarith
  unfold perceivedU
  rw [← hd']
  field_simp

private theorem perceivedV_formula {d : ℕ} (hd : 2 ≤ d) :
    perceivedV d = 8 * scale d ^ 3 / 3 := by
  unfold perceivedV
  rw [← (scale_spec hd).2]
  ring

theorem perceived_multipliers {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ perceivedU d ∧ perceivedU d ≤ perceivedV d ∧ perceivedV d ≤ percUpper d := by
  have ht := (scale_spec hd).1
  have ht₂ : 1 ≤ scale d ^ 2 := by nlinarith [sq_nonneg (scale d - 1)]
  have h23 : scale d ^ 2 ≤ scale d ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg (scale d)) (show 0 ≤ scale d - 1 by linarith)]
  have hvB : perceivedV d ≤ percUpper d := by
    unfold perceivedV percUpper percLower
    have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith only [hd₀, pow_nonneg (show 0 ≤ scale d by linarith) 4]
  refine ⟨?_, ?_, hvB⟩
  · rw [perceivedU_formula hd]
    linarith
  · rw [perceivedU_formula hd, perceivedV_formula hd]
    linarith

private theorem leaf_cauchy {d : ℕ} (b : Fin d → ℝ) :
    (∑ i, b i) ^ 2 ≤ (d : ℝ) * ∑ i, b i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) b

/-- Interpolate along the segment that conserves the total equilibrium load.
For positive leaf load its endpoints are the all-center allocation and the
all-leaf allocation in the same proportions as the original leaves. -/
private theorem perceived_interpolate {d : ℕ} {u v a α k B : ℝ}
    {b : Fin d → ℝ} (β : Fin d → ℝ)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ x : ℝ, 0 ≤ x → α * x + k ≤ B + perceivedH u v x (fun _ : Fin d => 0))
    (hl : ∀ z : Fin d → ℝ, (∀ i, 0 ≤ z i) →
      (∑ i, β i * z i) + k ≤ B + perceivedH u v 0 z) :
    α * a + (∑ i, β i * b i) + k ≤ B + perceivedH u v a b := by
  let L : ℝ := ∑ i, b i
  let Q : ℝ := ∑ i, b i ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hb i)
  rcases hL.eq_or_lt with hzero | hpos
  · have hb₀ : b = fun _ => 0 := by
      funext i
      have hi : b i ≤ L :=
        Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)
      exact le_antisymm (by linarith) (hb i)
    simpa [hb₀] using hc a ha
  · let s : ℝ := (a + L) / L
    let z : Fin d → ℝ := fun i => s * b i
    have hs : s * L = a + L := div_mul_cancel₀ _ hpos.ne'
    have hs₁ : 1 ≤ s := (le_div_iff₀ hpos).2 (by linarith)
    have hs₀ : 0 < s := by linarith
    have hz : ∀ i, 0 ≤ z i := fun i => mul_nonneg hs₀.le (hb i)
    have hsum : ∑ i, z i = s * L := by
      simp only [z, L, Finset.mul_sum]
    have hsq : ∑ i, z i ^ 2 = s ^ 2 * Q := by
      simp only [z, Q, mul_pow, Finset.mul_sum]
    have hlin : ∑ i, β i * z i = s * ∑ i, β i * b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [z]
      ring
    have hQ : Q ≤ L ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hb i)
    have hnonneg : 0 ≤ v * s * (s - 1) * (L ^ 2 - Q) :=
      mul_nonneg (mul_nonneg (mul_nonneg hv hs₀.le) (sub_nonneg.mpr hs₁)) (sub_nonneg.mpr hQ)
    have ha' : a = (s - 1) * L := by linarith only [hs]
    have hform :
        (s - 1) * perceivedH u v (a + L) (fun _ : Fin d => 0) + perceivedH u v 0 z +
          v * s * (s - 1) * (L ^ 2 - Q) = s * perceivedH u v a b := by
      simp only [perceivedH, Finset.sum_const_zero, hsum, hsq, zero_mul, mul_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero, sub_zero]
      change (s - 1) * ((u - 1) * (a + L) ^ 2) + (v * (s ^ 2 * Q) - (s * L) ^ 2) +
        v * s * (s - 1) * (L ^ 2 - Q) =
        s * ((u - 1) * a ^ 2 + (u + v - 2) * a * L + v * Q - L ^ 2)
      rw [ha']
      ring
    have hc' := mul_le_mul_of_nonneg_left (hc (a + L) (add_nonneg ha hL))
      (sub_nonneg.mpr hs₁)
    have hl' := hl z hz
    rw [hlin] at hl'
    apply le_of_mul_le_mul_left _ hs₀
    calc
      s * (α * a + (∑ i, β i * b i) + k) =
          (s - 1) * (α * (a + L) + k) + (s * (∑ i, β i * b i) + k) := by
        rw [ha']
        ring
      _ ≤ (s - 1) * (B + perceivedH u v (a + L) (fun _ : Fin d => 0)) +
          (B + perceivedH u v 0 z) := add_le_add hc' hl'
      _ ≤ s * (B + perceivedH u v a b) := by
        linarith only [hform, hnonneg]

private theorem perceived_center_axis {d : ℕ} (hd : 2 ≤ d) (x C : ℝ) :
    perceivedV d * (x + C) * C ≤
      percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) x
        (fun _ : Fin d => 0) := by
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hv : perceivedV d ≤ 3 * (d : ℝ) := by unfold perceivedV; linarith
  calc
    _ ≤ (percLower d + perceivedV d) * C ^ 2 +
        perceivedH (perceivedU d) (perceivedV d) x (fun _ : Fin d => 0) := by
      simp only [perceivedH, Finset.sum_const_zero, mul_zero, add_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), perceivedU_formula hd, perceivedV_formula hd, percLower]
      nlinarith only [sq_nonneg (scale d * x - scale d ^ 2 * C)]
    _ ≤ _ := by
      unfold percUpper
      gcongr

private theorem perceived_leaf_axis_center {d : ℕ} (hd : 2 ≤ d) (C : ℝ)
    (b : Fin d → ℝ) :
    perceivedU d * ((∑ i, b i) + C) * C ≤
      percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) 0 b := by
  let L : ℝ := ∑ i, b i
  let u := perceivedU d
  have hH : L ^ 2 / 3 ≤ perceivedH u (perceivedV d) 0 b := by
    simp only [perceivedH, perceivedV, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, zero_add]
    dsimp only [L]
    nlinarith only [leaf_cauchy b]
  have hB : u + 3 * u ^ 2 / 4 ≤ percUpper d := by
    obtain ⟨ht, hd'⟩ := scale_spec hd
    have h23 : scale d ^ 2 ≤ scale d ^ 3 := by
      nlinarith only [mul_nonneg (sq_nonneg (scale d)) (sub_nonneg.mpr ht)]
    have h13 : 1 ≤ scale d ^ 3 := one_le_pow₀ ht
    dsimp only [u, percUpper, percLower]
    rw [perceivedU_formula hd, ← hd']
    nlinarith only [h23, h13]
  have h := mul_le_mul_of_nonneg_right hB (sq_nonneg C)
  change u * (L + C) * C ≤ _
  nlinarith only [hH, h, sq_nonneg (L - 3 * u * C / 2)]

private theorem perceived_leaf_axis_leaf {d : ℕ} (hd : 2 ≤ d) (C : ℝ)
    (b : Fin d → ℝ) (j : Fin d) :
    perceivedV d * (b j + C) * C ≤
      percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) 0 b := by
  let L : ℝ := ∑ i, b i
  let Q : ℝ := ∑ i, b i ^ 2
  let v := perceivedV d
  let p : Fin d → ℝ := fun i => b i - L / v
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (d : ℝ) ≠ 0 := by linarith
  have hv : 0 < v := by dsimp only [v, perceivedV]; linarith
  have hsum : ∑ i, p i ^ 2 = Q - 2 * (L / v) * L + (d : ℝ) * (L / v) ^ 2 := by
    calc
      _ = ∑ i, (b i ^ 2 - (2 * (L / v)) * b i + (L / v) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [p]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L, Q]
  have hH : perceivedH (perceivedU d) v 0 b = v * (∑ i, p i ^ 2) + L ^ 2 / 4 := by
    rw [hsum]
    simp only [perceivedH, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add]
    change v * Q - L ^ 2 = _
    dsimp only [v, perceivedV]
    field_simp
    ring
  have hsingle : p j ^ 2 ≤ ∑ i, p i ^ 2 :=
    Finset.single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg (p i))
      (Finset.mem_univ j)
  have h₁ : v * (p j * C) ≤ v * (C ^ 2 / 4) + v * (∑ i, p i ^ 2) := by
    nlinarith only [mul_nonneg hv.le (sq_nonneg (p j - C / 2)),
      mul_le_mul_of_nonneg_left hsingle hv.le]
  have h₂ : L * C ≤ C ^ 2 + L ^ 2 / 4 := by
    nlinarith only [sq_nonneg (L / 2 - C)]
  have hB : 5 * v / 4 + 1 ≤ percUpper d := by
    have ht₀ : 0 ≤ scale d := by linarith [(scale_spec hd).1]
    dsimp only [v, perceivedV, percUpper, percLower]
    nlinarith only [hd₂, pow_nonneg ht₀ 4]
  have h := mul_le_mul_of_nonneg_right hB (sq_nonneg C)
  calc
    v * (b j + C) * C = v * (p j * C) + L * C + v * C ^ 2 := by
      dsimp only [p]
      field_simp
      ring
    _ ≤ _ := by nlinarith only [hH, h, h₁, h₂]

/-- The center and every leaf entry bound from the resource-wise maximum.
Taking `C = 1` gives the normalized bound in the derivation. -/
theorem perceived_numeric_max {d : ℕ} (hd : 2 ≤ d) {a C : ℝ} {b : Fin d → ℝ}
    (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) (hC : 0 ≤ C) :
    perceivedU d * (a + (∑ i, b i) + C) * C ≤
        percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) a b ∧
      ∀ j : Fin d, perceivedV d * (a + b j + C) * C ≤
        percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) a b := by
  let u := perceivedU d
  let v := perceivedV d
  obtain ⟨hu, huv, _⟩ := perceived_multipliers hd
  have hv : 0 ≤ v := by change u ≤ v at huv; change 1 ≤ u at hu; linarith
  constructor
  · have h := perceived_interpolate (u := u) (v := v) (α := u * C)
      (k := u * C ^ 2) (B := percUpper d * C ^ 2) (fun _ => u * C) hv ha hb
      (fun x hx => by
        calc
          u * C * x + u * C ^ 2 = u * (x + C) * C := by ring
          _ ≤ v * (x + C) * C := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right huv (add_nonneg hx hC)) hC
          _ ≤ _ := perceived_center_axis hd x C)
      (fun z _ => by
        rw [← Finset.mul_sum]
        calc
          u * C * (∑ i, z i) + u * C ^ 2 = u * ((∑ i, z i) + C) * C := by ring
          _ ≤ _ := perceived_leaf_axis_center hd C z)
    rw [← Finset.mul_sum] at h
    convert h using 1
    ring
  · intro j
    have hsum (z : Fin d → ℝ) :
        (∑ i, (if i = j then v * C else 0) * z i) = v * C * z j := by
      simp [ite_mul]
    have h := perceived_interpolate (u := u) (v := v) (α := v * C)
      (k := v * C ^ 2) (B := percUpper d * C ^ 2)
      (fun i => if i = j then v * C else 0) hv ha hb
      (fun x _ => by
        calc
          v * C * x + v * C ^ 2 = v * (x + C) * C := by ring
          _ ≤ _ := perceived_center_axis hd x C)
      (fun z _ => by
        rw [hsum]
        calc
          v * C * z j + v * C ^ 2 = v * (z j + C) * C := by ring
          _ ≤ _ := perceived_leaf_axis_leaf hd C z j)
    rw [hsum] at h
    convert h using 1
    ring

theorem perceivedH_nonneg {d : ℕ} (hd : 2 ≤ d) {a : ℝ} {b : Fin d → ℝ}
    (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ perceivedH (perceivedU d) (perceivedV d) a b := by
  simpa using (perceived_numeric_max hd ha hb (C := 0) le_rfl).1

/-- The combined entry term, using the total comparator load as an upper
bound on every entrant's own weight. -/
theorem perceived_numeric_entry {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} {b e : Fin d → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) :
    let C := c + ∑ i, e i
    perceivedU d * (a + (∑ i, b i) + C) * c +
        (∑ i, perceivedV d * (a + b i + C) * e i) ≤
      percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) a b := by
  let C : ℝ := c + ∑ i, e i
  let D₀ : ℝ := perceivedU d * (a + (∑ i, b i) + C)
  let D : Fin d → ℝ := fun i => perceivedV d * (a + b i + C)
  let K : ℝ := percUpper d * C ^ 2 + perceivedH (perceivedU d) (perceivedV d) a b
  change D₀ * c + (∑ i, D i * e i) ≤ K
  have hE : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => he i)
  have hC : 0 ≤ C := add_nonneg hc hE
  rcases hC.eq_or_lt with hzero | hpos
  · have hc₀ : c = 0 := by dsimp only [C] at hzero; linarith
    have he₀ (i : Fin d) : e i = 0 := by
      have hi : e i ≤ ∑ j, e j :=
        Finset.single_le_sum (f := e) (fun j _ => he j) (Finset.mem_univ i)
      dsimp only [C] at hzero
      linarith [he i]
    simpa [hc₀, he₀, K, ← hzero] using perceivedH_nonneg hd ha hb
  · obtain ⟨h₀, hD⟩ := perceived_numeric_max hd ha hb hC
    apply le_of_mul_le_mul_right _ hpos
    calc
      (D₀ * c + (∑ i, D i * e i)) * C =
          (D₀ * C) * c + ∑ i, (D i * C) * e i := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ K * c + ∑ i, K * e i :=
        add_le_add (mul_le_mul_of_nonneg_right h₀ hc)
          (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hD i) (he i)))
      _ = K * C := by rw [← Finset.mul_sum]; exact (mul_add _ _ _).symm

/-- Unit-slope perceived resource inequality with weighted Nash slack.
The entrant's extra load is bounded by the total comparator load `C`. -/
theorem perceived_numeric_upper {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} {b e : Fin d → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) :
    let L := ∑ i, b i
    let C := c + ∑ i, e i
    (a + L) ^ 2 ≤ percUpper d * C ^ 2 +
      (perceivedU d * a * (a + L) + perceivedV d * (∑ i, b i * (a + b i)) -
        (perceivedU d * (a + L + C) * c + ∑ i, perceivedV d * (a + b i + C) * e i)) := by
  have h := perceived_numeric_entry hd ha hc hb he
  dsimp only at h ⊢
  have hsum :
      (∑ i, b i * (a + b i)) = a * (∑ i, b i) + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  unfold perceivedH at h
  linarith only [h]

/-- Constant-latency resource inequality with the same multipliers. -/
theorem perceived_numeric_intercept {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} {b e : Fin d → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) :
    let L := ∑ i, b i
    let E := ∑ i, e i
    a + L ≤ percUpper d * (c + E) +
      (perceivedU d * a + perceivedV d * L - (perceivedU d * c + perceivedV d * E)) := by
  obtain ⟨hu, huv, hvB⟩ := perceived_multipliers hd
  have hL := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb i)
  have hE := Finset.sum_nonneg (s := Finset.univ) (fun i _ => he i)
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right hu ha,
    mul_le_mul_of_nonneg_right (hu.trans huv) hL,
    mul_le_mul_of_nonneg_right (huv.trans hvB) hc,
    mul_le_mul_of_nonneg_right hvB hE]

/-- Per-resource inequality for a nonnegative affine latency. The game bridge
can bound each entrant's weight by `C` and sum within each cluster. -/
theorem perceived_numeric_affine_upper {d : ℕ} (hd : 2 ≤ d)
    {a c slope intercept : ℝ} {b e : Fin d → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i)
    (hslope : 0 ≤ slope) (hintercept : 0 ≤ intercept) :
    let L := ∑ i, b i
    let E := ∑ i, e i
    let C := c + E
    let eqSlope := perceivedU d * a * (a + L) + perceivedV d * (∑ i, b i * (a + b i))
    let devSlope := perceivedU d * (a + L + C) * c +
      ∑ i, perceivedV d * (a + b i + C) * e i
    slope * (a + L) ^ 2 + intercept * (a + L) ≤
      percUpper d * (slope * C ^ 2 + intercept * C) +
        slope * (eqSlope - devSlope) +
        intercept * (perceivedU d * a + perceivedV d * L - (perceivedU d * c + perceivedV d * E)) := by
  have hs := mul_le_mul_of_nonneg_left (perceived_numeric_upper hd ha hc hb he) hslope
  have hi := mul_le_mul_of_nonneg_left (perceived_numeric_intercept hd ha hc hb he) hintercept
  dsimp only at hs hi ⊢
  linarith only [hs, hi]

end Congestion
