import Congestion.Loads
import Congestion.PerceivedAxes

open scoped BigOperators

namespace Congestion

theorem perc_resource {d : ℕ} (hd : 2 ≤ d) : ResourceBound d .weighted .perceived (percUpper d) := by
  let u := perceivedU d
  let v := perceivedV d
  obtain ⟨hu, huv, _⟩ := perceived_multipliers hd
  have hu0 : 0 ≤ u := by change 1 ≤ u at hu; linarith
  have hv0 : 0 ≤ v := hu0.trans huv
  refine ⟨u, v, hu0, hv0, ?_⟩
  intro G s q r _
  let a := G.clusterLoad s r 0
  let b (k : Fin d) := G.clusterLoad s r k.succ
  let c := G.clusterLoad q r 0
  let e (k : Fin d) := G.clusterLoad q r k.succ
  let x := G.clusterSquares q r 0
  let y (k : Fin d) := G.clusterSquares q r k.succ
  let P := a + ∑ k, b k
  let Q := c + ∑ k, e k
  have ha : 0 ≤ a := G.clusterLoad_nonneg _ _ _
  have hb (k : Fin d) : 0 ≤ b k := G.clusterLoad_nonneg _ _ _
  have hc : 0 ≤ c := G.clusterLoad_nonneg _ _ _
  have he (k : Fin d) : 0 ≤ e k := G.clusterLoad_nonneg _ _ _
  have hC : c ≤ Q := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => he k))
  have hE (k : Fin d) : e k ≤ Q :=
    (Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ k)).trans (le_add_of_nonneg_left hc)
  have hx : x ≤ c * Q := (G.clusterSquares_le_sq _ _ _).trans
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hC hc)
  have hy (k : Fin d) : y k ≤ e k * Q := (G.clusterSquares_le_sq _ _ _).trans
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left (hE k) (he k))
  have hcent : u * (c * P + x) ≤ u * (P + Q) * c := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hu0]
  have hleaves : v * (∑ k, (e k * (a + b k) + y k)) ≤
      ∑ k, v * (a + b k + Q) * e k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [mul_le_mul_of_nonneg_left (hy k) hv0]
  have hNumeric := perceived_numeric_affine_upper hd ha hc hb he
    (G.slope_nonneg r) (G.intercept_nonneg r)
  change G.slope r * P ^ 2 + G.intercept r * P ≤
    percUpper d * (G.slope r * Q ^ 2 + G.intercept r * Q) +
      G.slope r * (u * a * P + v * (∑ k, b k * (a + b k)) -
        (u * (P + Q) * c + ∑ k, v * (a + b k + Q) * e k)) +
      G.intercept r * (u * a + v * (∑ k, b k) - (u * c + v * (∑ k, e k))) at hNumeric
  rw [G.resourceCost_perceived, G.resourceCost_perceived, G.resourceNash_parts]
  simp only [G.fullLoad_clusters]
  change G.slope r * P ^ 2 + G.intercept r * P ≤
    percUpper d * (G.slope r * Q ^ 2 + G.intercept r * Q) +
      (G.slope r * (u * ((a - c) * P - x) + v * ∑ k, ((b k - e k) * (a + b k) - y k)) +
        G.intercept r * (u * (a - c) + v * ∑ k, (b k - e k)))
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hleaves ⊢
  nlinarith only [hNumeric, mul_le_mul_of_nonneg_left hcent (G.slope_nonneg r),
    mul_le_mul_of_nonneg_left hleaves (G.slope_nonneg r)]

end Congestion
