import Flight.GapSlice

/-! # Cover of the physical two-edge region, including degenerate edges -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}


omit [DecidableEq ι] in
lemma edge_frame (hw : 8 ≤ W) (hb : 0 < B) {z : FullPhase ι}
    (h : z ∈ mergedEdge m i j B W (2*W) (2*W) R) :
    Frame m (B+d*(d*B)) (2*W) z := by
  have hB : B ≤ B+d*(d*B) := le_add_of_nonneg_right (by positivity)
  refine ⟨h.1.1.trans hB,h.1.2.1.trans hB,?_,h.1.2.2.2.1.trans (by linarith)⟩
  intro u w hu hw
  have hspin : totalSpin m z.1 z.2 u w =
      form (fun a b => ∑ l, m l * SixSeven.minor (z.1 l) (z.2 l) a b) u w := by
    simp only [totalSpin,← form_minor,form,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hspin]
  exact (form_bound h.1.2.2.1 u w hu hw).trans (le_add_of_nonneg_left hb.le)

def triples (W : ℝ) := gapBins W ×ˢ gapBins W ×ˢ gapBins W

omit [DecidableEq ι] in
lemma pair_cover (hw : 8 ≤ W) (hb : 0 < B) (hr : W^(-60:ℝ) ≤ R) (hs : W^(-60:ℝ) ≤ S) :
    mergedEdge m i j B W (2*W) (2*W) R ∩ mergedEdge m i l B W (2*W) (2*W) S ⊆
      ⋃ a ∈ triples W, slabPair m i j l (B+d*(d*B)) W a.1 a.2.1 R S a.2.2 := by
  rintro z ⟨hj,hl⟩
  obtain ⟨U,hU,hu,hU',hp,hp',hR,hx,t,ht,he⟩ := edge_bin hw hr
    (x:=z.1 j-z.1 i) (u:=z.2 j-z.2 i) ⟨hj.1.2.2.2.2,hj.2⟩
  obtain ⟨V,hV,hv,hV',hq,hq',hS,hy,s,ht',he'⟩ := edge_bin hw hs
    (x:=z.1 l-z.1 i) (u:=z.2 l-z.2 i) ⟨hl.1.2.2.2.2,hl.2⟩
  let P := err W R U
  let Q := err W S V
  have hgap : |s-t| * min U V ≤ 8*W := by
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (le_min hu.le hv.le)).trans ?_
    rw [add_mul]
    linarith [(mul_le_mul_of_nonneg_left (min_le_left U V) (abs_nonneg t)).trans ht,
      (mul_le_mul_of_nonneg_left (min_le_right U V) (abs_nonneg s)).trans ht']
  have hlo : W^(-100:ℝ) ≤ max (max P Q) (|s-t| * min U V) :=
    le_max_of_le_left (le_max_of_le_left hp)
  obtain ⟨D,hD,hd,hd'⟩ := bin_cover hw hlo
    (max_le ((max_le hp' hq').trans (by linarith)) hgap)
  have hw' := Real.rpow_pos_of_pos (show 0 < W by linarith) (-100:ℝ)
  exact mem_iUnion₂.mpr ⟨(U,V,D),Finset.mem_product.mpr ⟨hU,Finset.mem_product.mpr ⟨hV,hD⟩⟩,
    ⟨edge_frame hw hb hj,hx,hy,t,s,ht,ht',he,he',hd,(le_max_right _ _).trans hd'⟩,
    hu,hU',hv,hV',hw'.trans_le hp,hw'.trans_le hq,hp',hq',hR,hS,(le_max_left _ _).trans hd'⟩

end SixSeven.Flight.Twin
