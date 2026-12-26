import Congestion.Game

open scoped BigOperators

namespace Congestion
namespace Game

variable {d : ℕ} (G : Game d)

noncomputable def clusterLoad (s : G.Profile) (r : Fin G.resources)
    (k : Fin (d + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => G.cluster i = k), G.usage s r i

noncomputable def clusterSquares (s : G.Profile) (r : Fin G.resources)
    (k : Fin (d + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => G.cluster i = k), G.usage s r i ^ 2

noncomputable def groupVisible (s : G.Profile) (r : Fin G.resources)
    (k : Fin (d + 1)) : ℝ :=
  if k = 0 then G.fullLoad s r else G.clusterLoad s r 0 + G.clusterLoad s r k

noncomputable def groupMultiplier (u v : ℝ) (k : Fin (d + 1)) : ℝ :=
  if k = 0 then u else v

private theorem sum_by_cluster (f : Fin G.players → ℝ) :
    ∑ i, f i = ∑ k : Fin (d + 1), ∑ i ∈ Finset.univ.filter (fun i => G.cluster i = k), f i :=
  (Finset.sum_fiberwise Finset.univ G.cluster f).symm

private theorem sum_cluster_scaled (f : Fin G.players → ℝ) (a : Fin (d + 1) → ℝ) :
    ∑ i, f i * a (G.cluster i) =
      ∑ k : Fin (d + 1), (∑ i ∈ Finset.univ.filter (fun i => G.cluster i = k), f i) * a k := by
  rw [G.sum_by_cluster (fun i => f i * a (G.cluster i))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem clusterLoad_nonneg (s : G.Profile) (r : Fin G.resources) (k : Fin (d + 1)) :
    0 ≤ G.clusterLoad s r k := by
  apply Finset.sum_nonneg
  intro i _
  exact ite_nonneg (G.weight_pos i).le le_rfl

theorem clusterSquares_le_sq (s : G.Profile) (r : Fin G.resources) (k : Fin (d + 1)) :
    G.clusterSquares s r k ≤ G.clusterLoad s r k ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => ite_nonneg (G.weight_pos i).le le_rfl)

theorem clusterLoad_unit (s : G.Profile) (r : Fin G.resources) (k : Fin (d + 1))
    (h : G.UnitWeights) : ∃ n : ℕ, G.clusterLoad s r k = n := by
  refine ⟨(Finset.univ.filter (fun i => G.cluster i = k ∧ r ∈ s i)).card, ?_⟩
  unfold UnitWeights at h
  simp only [clusterLoad, usage, h]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp

theorem clusterSquares_unit (s : G.Profile) (r : Fin G.resources) (k : Fin (d + 1))
    (h : G.UnitWeights) : G.clusterSquares s r k = G.clusterLoad s r k := by
  apply Finset.sum_congr rfl
  intro i _
  unfold UnitWeights at h
  simp only [usage, h]
  split <;> norm_num

theorem fullLoad_clusters (s : G.Profile) (r : Fin G.resources) :
    G.fullLoad s r = G.clusterLoad s r 0 + ∑ k : Fin d, G.clusterLoad s r k.succ := by
  unfold fullLoad
  rw [G.sum_by_cluster]
  exact Fin.sum_univ_succ _

theorem visibleLoad_clusters (s : G.Profile) (i : Fin G.players) (r : Fin G.resources) :
    G.visibleLoad s i r = G.groupVisible s r (G.cluster i) := by
  classical
  by_cases h : G.cluster i = 0
  · simp [visibleLoad, Sees, groupVisible, fullLoad, h]
  · simp only [visibleLoad, Sees, groupVisible, h, ↓reduceIte, false_or, clusterLoad]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : G.cluster j = 0
    · have hji : G.cluster j ≠ G.cluster i := by simpa [hj, eq_comm] using h
      simp [hj, show (0 : Fin (d + 1)) ≠ G.cluster i from Ne.symm h]
    · simp [hj, eq_comm]

theorem resourceCost_perceived (s : G.Profile) (r : Fin G.resources) :
    G.resourceCost .perceived s r =
      G.slope r * G.fullLoad s r ^ 2 + G.intercept r * G.fullLoad s r := by
  simp only [resourceCost, resourceLatency, ← Finset.sum_mul, latency]
  change G.fullLoad s r * _ = _
  ring

theorem resourceCost_presumed (s : G.Profile) (r : Fin G.resources) :
    G.resourceCost .presumed s r =
      G.slope r * (G.clusterLoad s r 0 * G.fullLoad s r +
        ∑ k : Fin d, G.clusterLoad s r k.succ *
            (G.clusterLoad s r 0 + G.clusterLoad s r k.succ)) +
      G.intercept r * G.fullLoad s r := by
  simp only [resourceCost, resourceLatency, visibleLoad_clusters]
  rw [G.sum_cluster_scaled (G.usage s r) (fun k => G.latency r (G.groupVisible s r k))]
  change (∑ k, G.clusterLoad s r k * G.latency r (G.groupVisible s r k)) = _
  have hterm (k : Fin (d + 1)) :
      G.clusterLoad s r k * G.latency r (G.groupVisible s r k) =
        G.slope r * (G.clusterLoad s r k * G.groupVisible s r k) +
        G.intercept r * G.clusterLoad s r k := by
    unfold latency
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ (fun k => G.clusterLoad s r k * G.groupVisible s r k)]
  simp only [groupVisible, ↓reduceIte, Fin.succ_ne_zero]
  congr 1
  exact (G.sum_by_cluster (G.usage s r)).symm ▸ rfl

theorem resourceNash_clusters (s q : G.Profile) (u v : ℝ) (r : Fin G.resources) :
    G.resourceNash s q u v r =
      G.slope r * (∑ k : Fin (d + 1), groupMultiplier u v k *
        ((G.clusterLoad s r k - G.clusterLoad q r k) * G.groupVisible s r k -
          G.clusterSquares q r k)) +
      G.intercept r * (∑ k : Fin (d + 1), groupMultiplier u v k *
        (G.clusterLoad s r k - G.clusterLoad q r k)) := by
  unfold resourceNash
  rw [G.sum_by_cluster]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hsum (i : Fin G.players)
      (hi : i ∈ Finset.univ.filter (fun i => G.cluster i = k)) :
      G.multiplier u v i *
          (G.usage s r i * G.resourceLatency .presumed s i r -
            G.usage q r i * G.latency r (G.visibleLoad s i r + G.weight i)) =
        G.slope r * (groupMultiplier u v k *
          ((G.usage s r i - G.usage q r i) * G.groupVisible s r k - G.usage q r i ^ 2)) +
        G.intercept r * (groupMultiplier u v k * (G.usage s r i - G.usage q r i)) := by
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [resourceLatency, multiplier, groupMultiplier, visibleLoad_clusters, hi', latency]
    by_cases hr : r ∈ q i <;> simp only [usage, hr, ↓reduceIte] <;> ring
  rw [Finset.sum_congr rfl hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, clusterLoad, clusterSquares]

theorem resourceNash_parts (s q : G.Profile) (u v : ℝ) (r : Fin G.resources) :
    G.resourceNash s q u v r =
      G.slope r * (u * ((G.clusterLoad s r 0 - G.clusterLoad q r 0) * G.fullLoad s r -
          G.clusterSquares q r 0) +
        v * ∑ k : Fin d, ((G.clusterLoad s r k.succ - G.clusterLoad q r k.succ) *
          (G.clusterLoad s r 0 + G.clusterLoad s r k.succ) - G.clusterSquares q r k.succ)) +
      G.intercept r * (u * (G.clusterLoad s r 0 - G.clusterLoad q r 0) +
        v * ∑ k : Fin d, (G.clusterLoad s r k.succ - G.clusterLoad q r k.succ)) := by
  rw [resourceNash_clusters, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [groupMultiplier, groupVisible, ↓reduceIte, Fin.succ_ne_zero, ← Finset.mul_sum]

end Game
end Congestion
