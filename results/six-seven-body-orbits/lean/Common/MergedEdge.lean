import Common.EdgeChart

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Metric Module Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {m : ι → ℝ} {i j : ι}
local notation "d" => Setting.d

def mergedEdge (m : ι → ℝ) (i j : ι) (B W U P R : ℝ) : Set (FullPhase ι) :=
  {z ∈ mergedBox m i j B W U | ‖z.2 j - z.2 i‖ ≤ P ∧
    ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 →
      |wedge (z.1 j - z.1 i) (z.2 j - z.2 i) a b| ≤ R}

omit [Setting] [Fintype ι] [DecidableEq ι] in
lemma reduced_pos (hm : ∀ a, 0 < m a) (i j : ι) : 0 < reduced m i j :=
  div_pos (mul_pos (hm i) (hm j)) (add_pos (hm i) (hm j))

lemma merged_edge_subset (hm : ∀ a, 0 < m a) (hc : Fintype.card ι = k+2)
    (e : Fin (k+1) ≃ {l // l ≠ i}) (he : (e (Fin.last k)).val = j)
    {B D W U P R : ℝ} (hD : 0 < D)
    (hd : ∀ z, ‖marked (frac m i j) (chart e hm hc z)‖ ≤ D * ‖z‖) :
    mergedEdge m i j B W U P R ⊆ ((chart e hm hc).trans (marked (frac m i j))) ⁻¹'
      ((closedBall (0 : Space × Space) B) ×ˢ
        edgeWindow k (B + (∑ a, m a)⁻¹ * (2 * (B * B))) (D*W) U
          (reduced m i j * P) (reduced m i j * R) 0) := by
  rintro z ⟨⟨hq,hu,hs,hz,hj⟩,hp,hR⟩
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ t, m t := Finset.sum_pos (fun t _ => hm t) Finset.univ_nonempty
  have hn := (hd z).trans (mul_le_mul_of_nonneg_left hz hD.le)
  rw [Prod.norm_def,max_le_iff] at hn
  have hr := hn.2
  rw [Prod.norm_def,max_le_iff] at hr
  refine ⟨?_,⟨hr.1,hr.2,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hq,hu⟩
  · intro a b
    have hs' := (shear_spin (frac m i j) (linear e m z)
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)).trans
      (spin e hm z _ _)
    simp only [totalSpin,spin_minor] at hs'
    let w := shear (frac m i j) (linear e m z)
    change |(∑ l, minor (w.2.1 l) (w.2.2 l) a b) - 0| ≤ _
    unfold w
    rw [sub_zero,hs']
    refine (abs_sub _ _).trans (add_le_add (hs a b) ?_)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),← spin_minor]
    exact mul_le_mul_of_nonneg_left ((wedge_bound _ _ _ _ (unit_axis a) (unit_axis b)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hq hu (norm_nonneg _) ((norm_nonneg _).trans hq))
        (by norm_num))) (by positivity)
  · have hrp := reduced_pos hm i j
    let w := shear (frac m i j) (linear e m z)
    have hx : w.2.1 (Fin.last k) = z.1 j - z.1 i := by
      change (if Fin.last k = Fin.last k then z.1 (e (Fin.last k)) - z.1 i
        else z.1 (e (Fin.last k)) - z.1 i - frac m i j • (z.1 (e (Fin.last k)) - z.1 i)) = _
      simp only [ite_true,he]
    have hy : w.2.2 (Fin.last k) = reduced m i j • (z.2 j - z.2 i) := edge_momentum e he hm z
    change (w.2.1 (Fin.last k),w.2.2 (Fin.last k)) ∈ edgeSet _ _ _
    rw [hx,hy]
    refine ⟨hj,?_,fun a b ha hb => ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
      exact mul_le_mul_of_nonneg_left hp hrp.le
    · have hw (x y : Space) : wedge x (reduced m i j • y) a b =
          reduced m i j * wedge x y a b := by
        simp only [wedge,real_inner_smul_left]
        ring
      rw [hw,abs_mul,abs_of_pos hrp]
      exact mul_le_mul_of_nonneg_left (hR a b ha hb) hrp.le

theorem edge_transfer (hm : ∀ a, 0 < m a) (hc : Fintype.card ι = k+2) (hij : i ≠ j)
    {B : ℝ} (hb : 0 < B) :
    ∃ c D H : ℝ, 0 ≤ c ∧ 0 < D ∧ 0 < H ∧ ∀ W U P R : ℝ,
      volume (mergedEdge m i j B W U P R) ≤ ENNReal.ofReal c *
      volume (edgeWindow k H (D*W) U (reduced m i j * P) (reduced m i j * R) 0) := by
  obtain ⟨e,he⟩ := Relative.index hc hij
  let L := (chart e hm hc).trans (marked (frac m i j))
  obtain ⟨c, hc', hL⟩ := relative_measure L
  obtain ⟨D, hD,hd⟩ := L.toContinuousLinearEquiv.toContinuousLinearMap.bound
  let H := B + (∑ a, m a)⁻¹ * (2 * (B * B))
  have hM := Finset.sum_nonneg (s := Finset.univ) fun l _ => (hm l).le
  let A := closedBall (0 : Space × Space) B
  have hA : volume A ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨c * (volume A).toReal,D,H,by positivity,hD,by unfold H; positivity,
    fun W U P R => ?_⟩
  apply (measure_mono (merged_edge_subset hm hc e he hD hd (B := B) (W := W)
    (U := U) (P := P) (R := R))).trans
  change volume (L ⁻¹' (A ×ˢ edgeWindow k H (D*W) U (reduced m i j * P) (reduced m i j * R) 0)) ≤ _
  rw [hL,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.ofReal_mul hc',
    ENNReal.ofReal_toReal hA,mul_assoc]

theorem merged_edge_volume (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 ≤ R →
      volume (mergedEdge m i j B W U P R) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^(d-1)) := by
  obtain ⟨c,D,H,hc',hd,hh,h⟩ := edge_transfer hm hc hij hb
  obtain ⟨K,hK,hA⟩ := volume_edgeWindow (Nat.le_of_succ_le hk) hh.le
  have hμ := reduced_pos hm i j
  refine ⟨c * K * D^((k+1)*k) * reduced m i j * reduced m i j ^ (d-1),by positivity,
    fun W U P R hw hu hp hr => ?_⟩
  apply (h W U P R).trans
  apply (mul_le_mul_of_nonneg_left (hA _ U _ _ (mul_pos hd hw) hu (mul_pos hμ hp)
    (mul_nonneg hμ.le hr) 0) bot_le).trans_eq
  rw [← ENNReal.ofReal_mul hc', mul_pow, mul_pow (reduced m i j) R]
  congr 1
  ring

theorem single_small (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 ≤ R → R ≤ 1 →
      volume (mergedEdge m i j B W U P R) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^k * (min 1 R)^(d-(k+1))) := by
  obtain ⟨C,hC,h⟩ := merged_edge_volume hm hc hk hij hb
  refine ⟨C,hC,fun W U P R hw hu hp hr hr' => ?_⟩
  rw [min_eq_right hr',mul_assoc _ (R^k),← pow_add,show k + (d-(k+1)) = d-1 by omega]
  exact h W U P R hw hu hp hr

#print axioms single_small
end SixSeven
