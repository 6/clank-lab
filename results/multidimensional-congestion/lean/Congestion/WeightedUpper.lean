import Congestion.Loads

open scoped BigOperators

namespace Congestion

private def sqPair (d a b : ℝ) : ℝ := a ^ 2 + 2 * d * a * b + d * b ^ 2

private def crossPair (d a b c e : ℝ) : ℝ := a * c + d * (b * c + a * e + b * e)

private theorem weighted_pair {d : ℕ} (hd : 2 ≤ d) {a b c e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    2 * weightedPres d * crossPair d a b c e ≤
      (weightedPres d - 1) * (sqPair d a b + weightedPres d * sqPair d c e) := by
  let s := Real.sqrt (d : ℝ)
  let r := radius d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity : (0 : ℝ) ≤ d)).2
    (by linarith)
  have hs' : s ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hr : 0 < r := radius_pos d
  have hroot : r ^ 2 - 1 = s * r := by
    change radius d ^ 2 - 1 = _
    rw [radius_sq]
    ring
  have hds : s ≤ (d : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s by linarith)]
  have hSq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (x + s * y) ^ 2 ≤ sqPair d x y := by
    calc
      (x + s * y) ^ 2 = x ^ 2 + 2 * s * x * y + d * y ^ 2 := by
        rw [← hs']
        ring
      _ ≤ sqPair d x y := by
        unfold sqPair
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hds) hx) hy]
  have hcros : crossPair d a b c e ≤ s * ((a + s * b) * (c + s * e)) := by
    calc
      crossPair d a b c e = a * c + d * (b * c + a * e + b * e) := rfl
      _ ≤ s * (a * c) + d * (b * c + a * e) + s * (d * (b * e)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg ha hc),
          mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hb he))]
      _ = s * ((a + s * b) * (c + s * e)) := by rw [← hs']; ring
  have hYoung : 2 * r * ((a + s * b) * (c + s * e)) ≤
      (a + s * b) ^ 2 + r ^ 2 * (c + s * e) ^ 2 := by
    nlinarith only [sq_nonneg (a + s * b - r * (c + s * e))]
  have hm : 0 ≤ s * r := mul_nonneg (by linarith) hr.le
  change 2 * r ^ 2 * crossPair d a b c e ≤ (r ^ 2 - 1) * _
  rw [hroot]
  calc
    _ ≤ 2 * r ^ 2 * (s * ((a + s * b) * (c + s * e))) :=
      mul_le_mul_of_nonneg_left hcros (by positivity)
    _ = (s * r) * (2 * r * ((a + s * b) * (c + s * e))) := by ring
    _ ≤ (s * r) * ((a + s * b) ^ 2 + r ^ 2 * (c + s * e) ^ 2) :=
      mul_le_mul_of_nonneg_left hYoung hm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hSq a b ha hb) (mul_le_mul_of_nonneg_left (hSq c e hc he) (sq_nonneg r))) hm

private def total {d : ℕ} (a : ℝ) (b : Fin d → ℝ) : ℝ := a + ∑ k, b k

private def quad {d : ℕ} (a : ℝ) (b : Fin d → ℝ) : ℝ :=
  a * total a b + ∑ k, b k * (a + b k)

private def cross {d : ℕ} (a : ℝ) (b : Fin d → ℝ) (c : ℝ) (e : Fin d → ℝ) : ℝ :=
  c * total a b + ∑ k, e k * (a + b k)

private theorem sum_sqPair {d : ℕ} (a : ℝ) (b : Fin d → ℝ) :
    (∑ k, sqPair d a (b k)) = (d : ℝ) * quad a b := by
  simp only [sqPair, quad, total, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h : (∑ k, b k * b k) = ∑ k, b k ^ 2 := by simp [pow_two]
  rw [h]
  ring

private theorem sum_crossPair {d : ℕ} (a : ℝ) (b : Fin d → ℝ) (c : ℝ) (e : Fin d → ℝ) :
    (∑ k, crossPair d a (b k) c (e k)) = (d : ℝ) * cross a b c e := by
  simp only [crossPair, cross, total, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h : (∑ k, b k * e k) = ∑ k, e k * b k :=
    Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [h]
  ring

private theorem weighted_aggregate {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} {b e : Fin d → ℝ}
    (ha : 0 ≤ a) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c) (he : ∀ k, 0 ≤ e k) :
    2 * weightedPres d * cross a b c e ≤
      (weightedPres d - 1) * (quad a b + weightedPres d * quad c e) := by
  have h := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    weighted_pair hd ha (hb k) hc (he k))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_sqPair, sum_crossPair] at h
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1 <;> ring

theorem weighted_pres_resource {d : ℕ} (hd : 2 ≤ d) :
    ResourceBound d .weighted .presumed (weightedPres d) := by
  let R := weightedPres d
  let u := 2 * R / (R + 1)
  have hR : 1 < R := (weightedPres_spec hd).1
  have hRp : 0 < R := by linarith
  have hden : 0 < R + 1 := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu_mul : (R + 1) * u = 2 * R := by
    dsimp [u]
    field_simp
  refine ⟨u, u, hu, hu, ?_⟩
  intro G s q r _
  let a := G.clusterLoad s r 0
  let b (k : Fin d) := G.clusterLoad s r k.succ
  let c := G.clusterLoad q r 0
  let e (k : Fin d) := G.clusterLoad q r k.succ
  let E := G.clusterSquares q r 0 + ∑ k : Fin d, G.clusterSquares q r k.succ
  have ha : 0 ≤ a := G.clusterLoad_nonneg _ _ _
  have hb (k : Fin d) : 0 ≤ b k := G.clusterLoad_nonneg _ _ _
  have hc : 0 ≤ c := G.clusterLoad_nonneg _ _ _
  have he (k : Fin d) : 0 ≤ e k := G.clusterLoad_nonneg _ _ _
  have hcross : 2 * R * cross a b c e ≤ (R - 1) * (quad a b + R * quad c e) :=
    weighted_aggregate hd ha hb hc he
  have hE : E ≤ quad c e := by
    unfold quad total
    apply add_le_add
    · have h : 0 ≤ ∑ k, e k := Finset.sum_nonneg (fun k _ => he k)
      calc
        _ ≤ c ^ 2 := G.clusterSquares_le_sq _ _ _
        _ ≤ _ := by nlinarith [mul_nonneg hc h]
    · apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ e k ^ 2 := G.clusterSquares_le_sq _ _ _
        _ ≤ _ := by nlinarith [mul_nonneg hc (he k)]
  have hSlope : quad a b ≤ R * quad c e + u * (quad a b - cross a b c e - E) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    rw [mul_add, ← mul_assoc (R + 1) u, hu_mul]
    nlinarith only [hcross, mul_nonneg (show 0 ≤ 2 * R by positivity) (sub_nonneg.mpr hE)]
  have hLine : total a b ≤ R * total c e + u * (total a b - total c e) := by
    have hs : 0 ≤ total a b := add_nonneg ha (Finset.sum_nonneg (fun k _ => hb k))
    have hq : 0 ≤ total c e := add_nonneg hc (Finset.sum_nonneg (fun k _ => he k))
    apply (mul_le_mul_iff_right₀ hden).mp
    rw [mul_add, ← mul_assoc (R + 1) u, hu_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR.le) hs,
      mul_nonneg (mul_nonneg hRp.le (sub_nonneg.mpr hR.le)) hq]
  have hsCost : G.resourceCost .presumed s r =
      G.slope r * quad a b + G.intercept r * total a b := by
    rw [G.resourceCost_presumed, G.fullLoad_clusters]
    rfl
  have hqCost : G.resourceCost .presumed q r =
      G.slope r * quad c e + G.intercept r * total c e := by
    rw [G.resourceCost_presumed, G.fullLoad_clusters]
    rfl
  have hn : G.resourceNash s q u u r =
      G.slope r * (u * (quad a b - cross a b c e - E)) +
      G.intercept r * (u * (total a b - total c e)) := by
    rw [G.resourceNash_parts, G.fullLoad_clusters]
    simp only [quad, cross, total, E, a, b, c, e, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsCost, hqCost, hn]
  change _ ≤ R * _ + _
  nlinarith only [mul_le_mul_of_nonneg_left hSlope (G.slope_nonneg r),
    mul_le_mul_of_nonneg_left hLine (G.intercept_nonneg r)]

end Congestion
