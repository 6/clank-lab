import Flight.GapUnion
import Common.OOInterface

/-! # Two ordinary edges with a common endpoint -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}


open Filter

omit [Setting] in
lemma small_triples : ∀ᶠ W : ℝ in atTop, Up W ((triples W).card:ℝ) 0.01 := by
  filter_upwards [eventual_base,(tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually
    mesh_small] with W b h
  have h' : Up W ((gapBins W).card:ℝ) 0.0006 := by
    refine ⟨h.1,h.2.trans_eq ?_⟩
    rw [← Real.rpow_natCast_mul b.pos.le]
    norm_num
  simp only [triples,Finset.card_product,Nat.cast_mul]
  exact b.upper (b.um h' (b.um h' h')) (by norm_num)

lemma joint_price (hm : ∀ u, 0 < m u) (hc : Fintype.card ι = k+3) (hk : k+2 ≤ d)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ W : ℝ in atTop, ∀ R S : ℝ, W^(-60:ℝ) ≤ R → W^(-60:ℝ) ≤ S →
      volume (mergedEdge m i j B W (2*W) (2*W) R ∩ mergedEdge m i l B W (2*W) (2*W) S) ≤
        ENNReal.ofReal (C * W ^ (0.01 : ℝ) * W ^ (k*(k+1)+2) * (R*S)^(k+1)) := by
  have hb' : 0 < B+d*(d*B) := by positivity
  obtain ⟨C,hC,h⟩ := slab_price hm hc hk hb' hij hil hjl
  refine ⟨C*2^(k*(k+1)+2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 8,small_triples] with W hw ht
  intro R S hr hs
  have hw' : 0 < W := by linarith
  have hr' := (Real.rpow_pos_of_pos hw' _).trans_le hr
  have hs' := (Real.rpow_pos_of_pos hw' _).trans_le hs
  refine (measure_mono (pair_cover hw hb hr hs)).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a _ => h W a.1 a.2.1 R S a.2.2 hw).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq ?_
  rw [mul_pow (2:ℝ)]
  ring

theorem joint_estimate (m : ι → ℝ) (i j l : ι) (B : ℝ) (k : ℕ) :
    JointOEstimate m i j l B k := by
  intro hm hc hk h hij hil hjl hb
  rcases h with rfl | rfl
  · exact joint_price (k:=1) hm hc hk hij hil hjl hb
  · exact joint_price (k:=2) hm hc hk hij hil hjl hb

end SixSeven.Flight.Twin
