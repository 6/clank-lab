import BKP.Basic

/-! Algebraic lemmas for `BKP/Density.lean`. -/

open Matrix Filter Topology Set

namespace BKP

/-- Explicit expansion of `det4` (columns `a, b, c, d`). -/
theorem dens_det4_eq (a b c d : V4) : det4 a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - c 1 * (b 2 * d 3 - b 3 * d 2) + d 1 * (b 2 * c 3 - b 3 * c 2))
    - b 0 * (a 1 * (c 2 * d 3 - c 3 * d 2) - c 1 * (a 2 * d 3 - a 3 * d 2) + d 1 * (a 2 * c 3 - a 3 * c 2))
    + c 0 * (a 1 * (b 2 * d 3 - b 3 * d 2) - b 1 * (a 2 * d 3 - a 3 * d 2) + d 1 * (a 2 * b 3 - a 3 * b 2))
    - d 0 * (a 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (a 2 * c 3 - a 3 * c 2) + c 1 * (a 2 * b 3 - a 3 * b 2)) := by
  simp [det4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Generalized cross product: `det4 y a b c = y ⬝ᵥ cross a b c`. -/
noncomputable def cross (a b c : V4) : V4 := fun k => det4 (Pi.single k 1) a b c

theorem det4_eq_dot_cross (y a b c : V4) : det4 y a b c = y ⬝ᵥ cross a b c := by
  simp [cross, dens_det4_eq, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- Gram identity. -/
theorem cross_dot_self (a b c : V4) : cross a b c ⬝ᵥ cross a b c =
    (a ⬝ᵥ a) * ((b ⬝ᵥ b) * (c ⬝ᵥ c) - (b ⬝ᵥ c) ^ 2)
    - (a ⬝ᵥ b) * ((a ⬝ᵥ b) * (c ⬝ᵥ c) - (b ⬝ᵥ c) * (a ⬝ᵥ c))
    + (a ⬝ᵥ c) * ((a ⬝ᵥ b) * (b ⬝ᵥ c) - (b ⬝ᵥ b) * (a ⬝ᵥ c)) := by
  simp [cross, dens_det4_eq, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  ring

theorem dot_self_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

def dens_det2 (y z : Fin 2 → ℝ) : ℝ := y 0 * z 1 - y 1 * z 0

theorem dens_unit2_neg (y : Fin 2 → ℝ) : unit2 (-y) = -unit2 y := by
  simp [unit2, dotProduct_neg, neg_dotProduct]

theorem eq_sqrt_smul_unit2 (y : Fin 2 → ℝ) : y = Real.sqrt (y ⬝ᵥ y) • unit2 y := by
  by_cases hy : y = 0
  · simp [hy, unit2]
  have hpos : 0 < Real.sqrt (y ⬝ᵥ y) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (dot_self_nonneg y)
      (fun h => hy (dotProduct_self_eq_zero.1 h.symm)))
  rw [unit2, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem eq_zero_of_unit2_eq_zero {y : Fin 2 → ℝ} (h : unit2 y = 0) : y = 0 := by
  rw [eq_sqrt_smul_unit2 y, h, smul_zero]

theorem det2_eq_zero_of_unit2_eq {y z : Fin 2 → ℝ} (h : unit2 y = unit2 z) : dens_det2 y z = 0 := by
  rw [eq_sqrt_smul_unit2 y, eq_sqrt_smul_unit2 z, h]
  simp only [dens_det2, Pi.smul_apply, smul_eq_mul]
  ring

theorem unit2_smul_of_pos {c : ℝ} (hc : 0 < c) (y : Fin 2 → ℝ) : unit2 (c • y) = unit2 y := by
  simp only [unit2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le, mul_inv]
  congr 1
  field_simp

theorem dens_continuousAt_unit2 {y : Fin 2 → ℝ} (hy : y ≠ 0) : ContinuousAt unit2 y := by
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dot_self_nonneg y)
      (fun h => hy (dotProduct_self_eq_zero.1 h.symm))
  unfold unit2
  refine ContinuousAt.smul (f := fun y : Fin 2 → ℝ => (Real.sqrt (y ⬝ᵥ y))⁻¹) ?_ continuousAt_id
  refine ContinuousAt.inv₀ ?_ (Real.sqrt_pos.2 hpos).ne'
  exact (Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)).continuousAt

theorem clusterPt_nhds_eq {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}
    (h : ClusterPt x (𝓝 y)) : x = y := by
  by_contra hne
  exact h.ne (disjoint_nhds_nhds.2 hne).eq_bot


theorem det4_self_14 (a b w : V4) : det4 w a b w = 0 := by
  rw [dens_det4_eq]; ring

theorem cross_eq_zero {u : Fin 3 → V4} {w a b : V4} (hu : det4 (u 0) (u 1) (u 2) w ≠ 0)
    (h : ∀ j, det4 (u j) a b w = 0) : cross a b w = 0 := by
  set W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![u 0, u 1, u 2, w] with hW
  have hdet : W.det = det4 (u 0) (u 1) (u 2) w := by
    rw [det4, ← Matrix.det_transpose]
    congr 1
  apply Matrix.eq_zero_of_mulVec_eq_zero (M := W) (hdet ▸ hu)
  funext i
  fin_cases i <;>
    simp [W, Matrix.mulVec, ← det4_eq_dot_cross, h, det4_self_14]

theorem eq_or_eq_neg_of_det4 {u : Fin 3 → V4} {w a b : V4} (hu : det4 (u 0) (u 1) (u 2) w ≠ 0)
    (hw : w ≠ 0) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (haw : a ⬝ᵥ w = 0) (hbw : b ⬝ᵥ w = 0)
    (h : ∀ j, det4 (u j) a b w = 0) : b = a ∨ b = -a := by
  have hN := cross_dot_self a b w
  rw [cross_eq_zero hu h, dotProduct_zero, ha, hb, haw, hbw] at hN
  have hww : w ⬝ᵥ w ≠ 0 := fun h0 => hw (dotProduct_self_eq_zero.1 h0)
  have hab : (a ⬝ᵥ b) ^ 2 = 1 := by
    have : w ⬝ᵥ w * (1 - (a ⬝ᵥ b) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hww
    · linarith
  have e1 : (b - a) ⬝ᵥ (b - a) * ((b + a) ⬝ᵥ (b + a)) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, ha, hb,
      dotProduct_comm b a]
    nlinarith [hab]
  rcases mul_eq_zero.1 e1 with h1 | h1
  · left; exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1)
  · right; exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 h1)

theorem false_of_det4_all {u : Fin 3 → V4} {w a : V4} (hu : det4 (u 0) (u 1) (u 2) w ≠ 0)
    (hw : w ≠ 0) (ha : a ⬝ᵥ a = 1) (haw : a ⬝ᵥ w = 0)
    (h : ∀ j b, det4 (u j) a b w = 0) : False := by
  have hc : ∀ i : Fin 4, cross a (Pi.single i 1) w = 0 := fun i =>
    cross_eq_zero hu fun j => h j _
  have key : ∑ i : Fin 4, cross a (Pi.single i 1) w ⬝ᵥ cross a (Pi.single i 1) w =
      2 * ((a ⬝ᵥ a) * (w ⬝ᵥ w) - (a ⬝ᵥ w) ^ 2) := by
    simp [cross, dens_det4_eq, dotProduct, Fin.sum_univ_four, Pi.single_apply]
    ring
  simp only [hc, dotProduct_zero, Finset.sum_const_zero, ha, haw] at key
  have hww : w ⬝ᵥ w ≠ 0 := fun h0 => hw (dotProduct_self_eq_zero.1 h0)
  exact hww (by linarith)


/-- `a` is compatible with the planar tangent `K` through `F`. -/
def Good (F : V4 → Fin 2 → ℝ) (K : Fin 2 → ℝ) (a : V4) : Prop := F a = 0 ∨ unit2 (F a) = K

theorem good_of_mapClusterPt {F : V4 → Fin 2 → ℝ} (hF : Continuous F) {K : Fin 2 → ℝ}
    {L : Filter ℝ} {n : ℝ → V4} (hlim : Tendsto (fun r => unit2 (F (n r))) L (𝓝 K)) {a : V4}
    (ha : MapClusterPt a L n) : Good F K a := by
  by_cases h0 : F a = 0
  · exact Or.inl h0
  right
  have hc : ContinuousAt (unit2 ∘ F) a := (dens_continuousAt_unit2 h0).comp hF.continuousAt
  have := ha.continuousAt_comp hc
  exact clusterPt_nhds_eq (ClusterPt.mono this hlim)

theorem det2_eq_zero_of_good {F : V4 → Fin 2 → ℝ} {K : Fin 2 → ℝ} {a b : V4} (ha : Good F K a)
    (hb : Good F K b) : dens_det2 (F a) (F b) = 0 := by
  rcases ha with ha | ha
  · simp [ha, dens_det2]
  rcases hb with hb | hb
  · simp [hb, dens_det2]
  exact det2_eq_zero_of_unit2_eq (ha.trans hb.symm)

theorem eq_zero_of_good_neg {F : V4 → Fin 2 → ℝ} (hneg : ∀ a, F (-a) = -F a) {K : Fin 2 → ℝ}
    {a : V4} (ha : Good F K a) (hna : Good F K (-a)) : F a = 0 := by
  rcases ha with ha | ha
  · exact ha
  rcases hna with hna | hna
  · rw [hneg] at hna; exact neg_eq_zero.1 hna
  rw [hneg, dens_unit2_neg, ha] at hna
  have hK : K = 0 := by
    have := congrArg (· + K) hna
    simp only [neg_add_cancel] at this
    have h2 : (2 : ℝ) • K = 0 := by rw [two_smul]; exact this.symm
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact eq_zero_of_unit2_eq_zero (ha.trans hK)

theorem good_neg {F : V4 → Fin 2 → ℝ} (hneg : ∀ a, F (-a) = -F a) {K : Fin 2 → ℝ} {b : V4}
    (hb : Good F (-K) b) : Good F K (-b) := by
  rcases hb with hb | hb
  · left; rw [hneg, hb, neg_zero]
  · right; rw [hneg, dens_unit2_neg, hb, neg_neg]

/-- Three planar tangents determine the two one-sided limits of `n`, opposite to each other. -/
theorem smooth_of_three {w : V4} (hw : w ≠ 0) {u : Fin 3 → V4}
    (hu : det4 (u 0) (u 1) (u 2) w ≠ 0) {F : Fin 3 → V4 → Fin 2 → ℝ}
    (hFc : ∀ j, Continuous (F j)) (hFneg : ∀ j a, F j (-a) = -F j a)
    (hdet : ∀ j, ∃ κ ≠ 0, ∀ a b, dens_det2 (F j a) (F j b) = κ * det4 (u j) a b w)
    {n : ℝ → V4} {s : ℝ} (hn : ∀ᶠ r in 𝓝[≠] s, n r ⬝ᵥ n r = 1 ∧ n r ⬝ᵥ w = 0)
    (K : Fin 3 → Fin 2 → ℝ)
    (hR : ∀ j, Tendsto (fun r => unit2 (F j (n r))) (𝓝[>] s) (𝓝 (K j)))
    (hL : ∀ j, Tendsto (fun r => unit2 (F j (n r))) (𝓝[<] s) (𝓝 (-K j))) :
    ∃ k, Tendsto n (𝓝[>] s) (𝓝 k) ∧ Tendsto n (𝓝[<] s) (𝓝 (-k)) := by
  set S : Set V4 := {a | a ⬝ᵥ a = 1 ∧ a ⬝ᵥ w = 0} with hS
  have hSc : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ => (-1 : ℝ))
      (b := fun _ => 1)) ?_ ?_
    · exact (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const)
    · intro a ha
      have hle : ∀ i, a i ^ 2 ≤ 1 := fun i => by
        rw [← ha.1]
        have := Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg (a j))
          (Finset.mem_univ i)
        simpa [dotProduct, sq] using this
      exact ⟨fun i => (abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 (hle i))).1,
        fun i => (abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 (hle i))).2⟩
  have hnR : ∀ᶠ r in 𝓝[>] s, n r ∈ S :=
    nhdsWithin_mono _ (fun x hx => ne_of_gt hx) hn
  have hnL : ∀ᶠ r in 𝓝[<] s, n r ∈ S :=
    nhdsWithin_mono _ (fun x hx => ne_of_lt hx) hn
  -- uniqueness of a point of `S` compatible with all three tangents
  have huniq : ∀ a ∈ S, ∀ b ∈ S, (∀ j, Good (F j) (K j) a) → (∀ j, Good (F j) (K j) b) →
      a = b := by
    intro a ha b hb hga hgb
    have h0 : ∀ j, det4 (u j) a b w = 0 := by
      intro j
      obtain ⟨κ, hκ, hκd⟩ := hdet j
      have := hκd a b
      rw [det2_eq_zero_of_good (hga j) (hgb j)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ
    rcases eq_or_eq_neg_of_det4 hu hw ha.1 hb.1 ha.2 hb.2 h0 with h | h
    · exact h.symm
    · exfalso
      have hz : ∀ j, F j a = 0 := fun j =>
        eq_zero_of_good_neg (hFneg j) (hga j) (h ▸ hgb j)
      refine false_of_det4_all hu hw ha.1 ha.2 fun j c => ?_
      obtain ⟨κ, hκ, hκd⟩ := hdet j
      have := hκd a c
      rw [hz j] at this
      simp only [dens_det2, Pi.zero_apply, zero_mul, sub_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ
  obtain ⟨k, hkS, hk⟩ := hSc.exists_clusterPt (f := map n (𝓝[>] s))
    (le_principal_iff.2 hnR)
  have hgk : ∀ j, Good (F j) (K j) k := fun j => good_of_mapClusterPt (hFc j) (hR j) hk
  refine ⟨k, ?_, ?_⟩
  · refine hSc.tendsto_nhds_of_unique_mapClusterPt hnR fun a ha hac => ?_
    exact huniq a ha k hkS (fun j => good_of_mapClusterPt (hFc j) (hR j) hac) hgk
  · refine hSc.tendsto_nhds_of_unique_mapClusterPt hnL fun b hb hbc => ?_
    have hnb : -b ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact hb.1
      · rw [neg_dotProduct, hb.2, neg_zero]
    have := huniq (-b) hnb k hkS
      (fun j => good_neg (hFneg j) (good_of_mapClusterPt (hFc j) (hL j) hbc)) hgk
    rw [← this, neg_neg]

end BKP
