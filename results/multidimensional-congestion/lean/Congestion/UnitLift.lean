import Congestion.Loads
import Congestion.UnitAxes

open scoped BigOperators

namespace Congestion

/-- The center's contribution is shared equally over the d center-leaf pairs. -/
def UnitPairBound (d : ℕ) (u v g : ℝ) : Prop :=
  ∀ a b c e : ℕ,
    (a : ℝ) * (a / (d : ℝ) + b) + b * ((a : ℝ) + b) ≤
      g * (c * (c / (d : ℝ) + e) + e * ((c : ℝ) + e)) +
      u * (a * (a / (d : ℝ) + b) - c * (a / (d : ℝ) + b + 1 / (d : ℝ))) +
      v * (b * ((a : ℝ) + b) - e * ((a : ℝ) + b + 1))

theorem unit_resource_of_pairs {d : ℕ} (hd : 2 ≤ d) {u v g : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hgu : u ≤ g) (hgv : v ≤ g)
    (hp : UnitPairBound d u v g) :
    ResourceBound d .unit .presumed g := by
  refine ⟨u, v, by linarith, by linarith, ?_⟩
  intro G s q r hG
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let a := G.clusterLoad s r 0
  let b (k : Fin d) := G.clusterLoad s r k.succ
  let c := G.clusterLoad q r 0
  let e (k : Fin d) := G.clusterLoad q r k.succ
  have ha : 0 ≤ a := G.clusterLoad_nonneg _ _ _
  have hb (k : Fin d) : 0 ≤ b k := G.clusterLoad_nonneg _ _ _
  have hc : 0 ≤ c := G.clusterLoad_nonneg _ _ _
  have he (k : Fin d) : 0 ≤ e k := G.clusterLoad_nonneg _ _ _
  have hPair (k : Fin d) :
      a * (a / (d : ℝ) + b k) + b k * (a + b k) ≤
        g * (c * (c / (d : ℝ) + e k) + e k * (c + e k)) +
        u * (a * (a / (d : ℝ) + b k) - c * (a / (d : ℝ) + b k + 1 / (d : ℝ))) +
        v * (b k * (a + b k) - e k * (a + b k + 1)) := by
    obtain ⟨na, ha'⟩ := G.clusterLoad_unit s r 0 hG
    obtain ⟨nb, hb'⟩ := G.clusterLoad_unit s r k.succ hG
    obtain ⟨nc, hc'⟩ := G.clusterLoad_unit q r 0 hG
    obtain ⟨ne, he'⟩ := G.clusterLoad_unit q r k.succ hG
    simpa only [a, b, c, e, ha', hb', hc', he'] using hp na nb nc ne
  have hSum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPair k)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hSum
  have hConst (x : ℝ) : (∑ _k : Fin d, x / (d : ℝ)) = x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hConst a, hConst c, hConst 1] at hSum
  simp only [mul_add, Finset.sum_add_distrib, mul_one] at hSum
  have hSlope :
      a * (a + ∑ k, b k) + ∑ k, b k * (a + b k) ≤
        g * (c * (c + ∑ k, e k) + ∑ k, e k * (c + e k)) +
        (u * ((a - c) * (a + ∑ k, b k) - c) +
          v * ∑ k, ((b k - e k) * (a + b k) - e k)) := by
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    nlinarith only [hSum]
  have hLine : a + ∑ k, b k ≤ g * (c + ∑ k, e k) +
      (u * (a - c) + v * ∑ k, (b k - e k)) := by
    simp only [Finset.sum_sub_distrib]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) ha,
      mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ ∑ k, b k from Finset.sum_nonneg (fun k _ => hb k)),
      mul_nonneg (sub_nonneg.mpr hgu) hc,
      mul_nonneg (sub_nonneg.mpr hgv) (show 0 ≤ ∑ k, e k from Finset.sum_nonneg (fun k _ => he k))]
  rw [G.resourceCost_presumed, G.resourceCost_presumed, G.resourceNash_parts]
  simp only [G.fullLoad_clusters, G.clusterSquares_unit q r _ hG]
  exact show G.slope r * (a * (a + ∑ k, b k) + ∑ k, b k * (a + b k)) +
      G.intercept r * (a + ∑ k, b k) ≤ _ from by
    have hs := mul_le_mul_of_nonneg_left hSlope (G.slope_nonneg r)
    have hl := mul_le_mul_of_nonneg_left hLine (G.intercept_nonneg r)
    change _ ≤
      g * (G.slope r * (c * (c + ∑ k, e k) + ∑ k, e k * (c + e k)) +
        G.intercept r * (c + ∑ k, e k)) +
      (G.slope r * (u * ((a - c) * (a + ∑ k, b k) - c) +
          v * ∑ k, ((b k - e k) * (a + b k) - e k)) +
        G.intercept r * (u * (a - c) + v * ∑ k, (b k - e k)))
    nlinarith only [hs, hl]

theorem unit_pres_resource {d : ℕ} (hd : 2 ≤ d) :
    ResourceBound d .unit .presumed (unitPres d) := by
  apply unit_resource_of_pairs hd (one_le_u d hd) (one_le_v d hd)
    (u_le_unitPres d hd) (v_le_unitPres d hd)
  intro a b c e
  have h := unit_axis_inequality d hd a b c e
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

end Congestion
