import Common.EdgeCover
import Common.MergedEdge

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Metric Module Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {m : ι → ℝ} {i j : ι}
local notation "d" => Setting.d

theorem volume_edgeWindow_large (hk : k+1 ≤ d) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 < R → ∀ A,
      volume (edgeWindow k B W U P R A) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^k) := by
  let H : ℝ := d*(d*B)
  have hh : 0 ≤ H := by unfold H; positivity
  have hc := spinConst_nonneg hh d (k+1)
  refine ⟨10 * 3^(k+1) * spinConst H d (k+1),by positivity,fun W U P R hw hu hp hr A => ?_⟩
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space (Fin (k+1))).measure_preimage_equiv]
  refine (measure_mono ?_).trans (Edge.cover hk hh hw hu hp hr (form A))
  rintro z ⟨hz,he⟩
  exact ⟨in_spinSet (z:=z) hz,he⟩

theorem merged_edge_large (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 < R →
      volume (mergedEdge m i j B W U P R) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^k) := by
  obtain ⟨c,D,H,hc',hd,hh,h⟩ := edge_transfer hm hc hij hb
  obtain ⟨K,hK,hA⟩ := volume_edgeWindow_large hk hh.le
  have hμ := reduced_pos hm i j
  refine ⟨c * K * D^((k+1)*k) * reduced m i j * reduced m i j ^ k,by positivity,
    fun W U P R hw hu hp hr => ?_⟩
  apply (h W U P R).trans
  apply (mul_le_mul_of_nonneg_left (hA _ U _ _ (mul_pos hd hw) hu (mul_pos hμ hp)
    (mul_pos hμ hr) 0) bot_le).trans_eq
  rw [← ENNReal.ofReal_mul hc', mul_pow, mul_pow (reduced m i j) R]
  congr 1
  ring

theorem single_O (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 < R →
      volume (mergedEdge m i j B W U P R) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^k * (min 1 R)^(d-(k+1))) := by
  obtain ⟨C,hC,h⟩ := single_small hm hc hk hij hb
  obtain ⟨D,hD,g⟩ := merged_edge_large hm hc hk hij hb
  refine ⟨max C D,le_max_of_le_left hC,fun W U P R hw hu hp hr => ?_⟩
  rcases le_total R 1 with hR | hR
  · apply (h W U P R hw hu hp hr.le hR).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_max_left _ _
  · rw [min_eq_left hR,one_pow,mul_one]
    apply (g W U P R hw hu hp hr).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_max_right _ _

open Filter in
theorem single_O_eventually (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ W : ℝ in atTop, ∀ U P R : ℝ,
      W^(-100:ℝ) ≤ U → W^(-100:ℝ) ≤ P → W^(-100:ℝ) ≤ R →
      volume (mergedEdge m i j B W U P R) ≤
        ENNReal.ofReal (C * W^(0.001:ℝ) * W^((k+1)*k) * P * U * R^k * (min 1 R)^(d-(k+1))) := by
  obtain ⟨C,hC,h⟩ := single_O hm hc hk hij hb
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with W hw
  intro U P R hU hP hR
  have hw0 : 0 < W := by linarith
  have hl : 0 < W^(-100:ℝ) := by positivity
  have hu := hl.trans_le hU
  have hp := hl.trans_le hP
  have hr := hl.trans_le hR
  apply (h W U P R hw0 hu hp hr).trans
  apply ENNReal.ofReal_le_ofReal
  have hw1 : 1 ≤ W^(0.001:ℝ) := Real.one_le_rpow hw (by norm_num)
  gcongr
  exact le_mul_of_one_le_right hC hw1

#print axioms single_O
#print axioms single_O_eventually
end SixSeven
