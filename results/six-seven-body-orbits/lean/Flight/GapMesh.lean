import Flight.GapCover

/-! # Dyadic positions and gaps, including zero-length edges -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}

def gapBins (W : ℝ) := mesh (W^2)

omit [Setting] in
lemma bin_cover {x : ℝ} (hw : 8 ≤ W) (hx : W^(-100:ℝ) ≤ x) (hx' : x ≤ 8*W) :
    ∃ U ∈ gapBins W, U/2 < x ∧ x ≤ U := by
  have h : 0 < W := by linarith
  have h' : 1 ≤ W := by linarith
  apply mesh_covers (by positivity)
  · rw [← Real.rpow_natCast_mul h.le]
    exact (Real.rpow_le_rpow_of_exponent_le h' (by norm_num : (2:ℝ)*(-60) ≤ -100)).trans hx
  · refine hx'.trans ?_
    rw [← pow_mul,show 2*3 = 1+5 by decide,pow_add,pow_one,mul_comm W (W^5)]
    exact mul_le_mul_of_nonneg_right (hw.trans (le_self_pow₀ h' (by decide : (5:ℕ) ≠ 0))) h.le

omit [Setting] in
lemma small_bin (hw : 8 ≤ W) : 4*W*W^(-100:ℝ) ≤ W^(-60:ℝ) := by
  have h : 0 < W := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 4 ≤ W by linarith) h.le) (by positivity : 0 ≤ W^(-100:ℝ))).trans ?_
  rw [←sq,← Real.rpow_natCast,←Real.rpow_add h]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

def err (W R U : ℝ) := min (2*W) (R/U)

lemma edge_bin (hw : 8 ≤ W) (hr : W^(-60:ℝ) ≤ R) {x u : Space}
    (h : (x,u) ∈ edgeSet (2*W) (2*W) R) :
    ∃ U ∈ gapBins W, let P := err W R U
      0 < U ∧ U ≤ 4*W ∧ W^(-100:ℝ) ≤ P ∧ P ≤ 2*W ∧ U*P ≤ R ∧ ‖x‖ ≤ U ∧
      ∃ t : ℝ, |t| * U ≤ 2*(2*W) ∧ ‖u - t • x‖ ≤ 2*P := by
  have hw' : 0 < W := by linarith
  have hr' := (Real.rpow_pos_of_pos hw' _).trans_le hr
  have h₀ : W^(-100:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h₁ : max (W^(-100:ℝ)) ‖x‖ ≤ 2*W := max_le (by linarith) h.1
  obtain ⟨U,hu,hlo,hhi⟩ := bin_cover hw (le_max_left _ _) (h₁.trans (by linarith))
  have hU := (Real.rpow_pos_of_pos hw' _).trans_le ((le_max_left _ _).trans hhi)
  have hx := (le_max_right _ _).trans hhi
  have hU' : U ≤ 4*W := by linarith
  refine ⟨U,hu,hU,hU',le_min (by linarith) ((le_div_iff₀ hU).mpr ?_),min_le_left _ _,
    (le_div_iff₀' hU).mp (min_le_right _ _),hx,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hU' (by positivity)).trans ((small_bin hw).trans hr)
  rcases le_total (2*W) (R/U) with hp|hp
  · refine ⟨0,by simp;linarith,?_⟩
    simp only [err,min_eq_left hp,zero_smul,sub_zero]
    exact h.2.1.trans (by linarith)
  have he : U/2 < ‖x‖ := by
    rcases lt_max_iff.mp hlo with h'|h'
    · exfalso
      have he := (mul_lt_mul_of_pos_left h' (show 0 < 4*W by positivity)).trans_le
        ((small_bin hw).trans hr)
      linarith [(div_le_iff₀ hU).mp hp]
    exact h'
  obtain ⟨t,ht,he'⟩ := Edge.line hU (by positivity : 0 < 2*W) hr'
    (show (x,u) ∈ edgeSet U (2*W) R from ⟨hx,h.2⟩) he
  refine ⟨t,(le_div_iff₀ hU).mp ht,he'.trans_eq ?_⟩
  rw [err,min_eq_right hp,mul_div_assoc]

end SixSeven.Flight.Twin
