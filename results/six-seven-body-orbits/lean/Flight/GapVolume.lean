import Flight.GapChart

/-! # Fixed-slope price and the inverse gap factor -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}

lemma gapMeasure (k : ℕ) (r p f : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ U V Q D t s : ℝ, ∀ R : Set (Phase k),
      volume (gapMap k r p f U V Q D t s ⁻¹' R) ≤ ENNReal.ofReal G * volume R := by
  obtain ⟨L,hL,h⟩ := mix_volume r⁻¹ (ab (k:=k)).symm
  obtain ⟨J,hJ,h'⟩ := mix_volume 0 (ab (k:=k)).symm
  refine ⟨max L J,le_max_of_le_left hL,fun U V Q D t s R => ?_⟩
  unfold gapMap adjust
  rw [preimage_comp,preimage_comp]
  refine ((tilt_mp _).measure_preimage_le _).trans ?_
  have hg := (pushPair_mp (k:=k) (drift r f Q D s t) (second r p f U V)).measure_preimage_le R
  unfold coeff
  split_ifs
  · rw [h]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hg
  rw [h']
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hg

set_option maxHeartbeats 1000000 in
theorem fixed_price (hm : ∀ u, 0 < m u) (hc : Fintype.card ι = k+3) (hk : k+2 ≤ d)
    (hb : 0 < B) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U V P Q D t s : ℝ,
      0 < W → 0 < U → 0 < V → 0 < P → P ≤ Q → Q ≤ D →
      |s-t| * min U V ≤ 2*D → (D ≤ 8*Q ∨ D ≤ 4*(|s-t| * min U V)) →
      volume (alignedPair m i j l B W U V P Q t s) ≤ ENNReal.ofReal
        (C * W^(k*(k+1)) * (max V U*D)^(k+1) * (min U V*P*Q/D)^(k+2)) := by
  obtain ⟨e,hj,hl⟩ := indices hc hij hil hjl
  let r := frac m i j
  let p := reduced m i j
  let f := red m i j l
  let A := gain r p f
  have hr : 0 < r := div_pos (hm j) (add_pos (hm i) (hm j))
  have hp : 0 < p := reduced_pos hm i j
  have hf : 0 < f := div_pos (mul_pos (add_pos (hm i) (hm j)) (hm l))
    (add_pos (add_pos (hm i) (hm j)) (hm l))
  have ha : 0 < A := zero_lt_one.trans_le (gain_one hr hp hf)
  let L := ((chart e hm hc).trans (marked r)).trans (changeEquiv k (ratio m i j l))
  obtain ⟨a',ha',hL⟩ := relative_measure L
  obtain ⟨K,hK,hz⟩ := L.toContinuousLinearEquiv.toContinuousLinearMap.bound
  obtain ⟨g,hg,hG⟩ := gapMeasure k r p f
  let H := B + (∑ u, m u)⁻¹*(2*B*B)
  have hM := Finset.sum_nonneg (s := Finset.univ) fun u _ => (hm u).le
  have hh : 0 ≤ H := by unfold H; positivity
  let E := Metric.closedBall (0 : Space × Space) B
  have he : volume E ≠ ⊤ := measure_closedBall_lt_top.ne
  have hs := spinConst_nonneg hh d (k+2)
  refine ⟨a'*(volume E).toReal*g*spinConst H d (k+2)*K^(k*(k+1))*
    ((A+A^2)*A)^(k+1)*((8*A+A^2)*A)^(k+2),by positivity,
    fun W U V P Q D t s hw hu hv hP hpq hd h₁ h₂ => ?_⟩
  have hQ := hP.trans_le hpq
  have hD := hQ.trans_le hd
  have hmi := lt_min hu hv
  have hma := hv.trans_le (le_max_left V U)
  let R := rect k H (K*W) ((A+A^2)*max V U) ((8*A+A^2)*(min U V*Q/D)) (A*D) (A*P)
  have hsub : alignedPair m i j l B W U V P Q t s ⊆
      L ⁻¹' (E ×ˢ (gapMap k r p f U V Q D t s ⁻¹' R)) := by
    intro z h
    refine ⟨?_,gap_rect e hj hl hm hu hv hP hpq hd h₁ h₂ h
      ((hz z).trans (mul_le_mul_of_nonneg_left h.1.cap hK.le))⟩
    change (moment m z.1,moment m z.2) ∈ E
    rw [show E = Metric.closedBall _ _ from rfl,Metric.mem_closedBall,dist_zero_right,
      Prod.norm_def,max_le_iff]
    exact ⟨h.1.x,h.1.p⟩
  apply (measure_mono hsub).trans
  rw [hL,Measure.volume_eq_prod,Measure.prod_prod]
  have ht := rect_bound hk hh (mul_pos hK hw)
    (show 0 < (A+A^2)*max V U by positivity) (show 0 < (8*A+A^2)*(min U V*Q/D) by positivity)
    (mul_pos ha hD) (mul_pos ha hP)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hG _ _ _ _ _ _ R).trans (mul_le_mul_of_nonneg_left ht bot_le)) bot_le) bot_le).trans_eq
  rw [←ENNReal.ofReal_mul hg,← ENNReal.ofReal_toReal he,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul ha',ENNReal.ofReal_toReal he]
  congr 1
  rw [show (A+A^2)*max V U*(A*D) = (A+A^2)*A*(max V U*D) by ring,
    show (8*A+A^2)*(min U V*Q/D)*(A*P) = (8*A+A^2)*A*(min U V*P*Q/D) by ring]
  simp only [mul_pow]
  ring

end SixSeven.Flight.Twin
