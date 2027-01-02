import Flight.Frame

/-! # A common resolution for longitudinal velocity grids -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal
variable [Setting] {U W Q R : ℝ}

def Annulus (U W R : ℝ) (x u : Space) :=
  U/2 < ‖x‖ ∧ (x,u) ∈ edgeSet U W R

lemma slope_grid (hu : 0 < U) (hw : 0 < W) (hq : 0 < Q) (hle : Q ≤ W)
    (h : R ≤ U*Q ∨ Q = W) :
    ∃ (N : ℕ) (f : ℕ → ℝ), (N:ℝ) ≤ 5*W/Q ∧ ∀ x u, Annulus U W R x u →
      ∃ n ∈ Finset.range N, ‖u - f n • x‖ ≤ 3*Q ∧ ‖f n • x‖ ≤ 4*W := by
  rcases h with h|rfl
  · obtain ⟨N,f,hN,hf⟩ := Edge.grid hu hw (mul_pos hu hq) (by gcongr)
    refine ⟨N,f,hN.trans_eq (by field_simp),?_⟩
    rintro x u ⟨hx,he⟩
    have he' : (x,u) ∈ edgeSet U W (U*Q) :=
      ⟨he.1,he.2.1,fun a b ha hb => (he.2.2 _ _ ha hb).trans h⟩
    obtain ⟨n,hn,h'⟩ := hf (x,u) he' hx
    have hy : ‖u - f n • x‖ ≤ 3*Q := h'.trans_eq (by field_simp)
    refine ⟨n,hn,hy,?_⟩
    have hl : ‖u‖ ≤ W := he.2.1
    linarith [norm_sub_norm_le (f n • x) u,norm_sub_rev (f n • x) u]
  · refine ⟨1,fun _ => 0,by push_cast; field_simp; norm_num,fun x u he => ⟨0,by simp,?_⟩⟩
    have hl : ‖u‖ ≤ Q := he.2.2.1
    simp only [zero_smul,sub_zero,norm_zero]
    constructor <;> linarith

omit [Setting] in
lemma grid_cost {X : Type*} [MeasureSpace X] {S : Set X} {N : ℕ} {A D : ℝ} (hN : (N:ℝ) ≤ A)
    (F : ℕ → X → Prop) (hf : ∀ z ∈ S, ∃ n ∈ Finset.range N, F n z)
    (h : ∀ n, volume {z ∈ S | F n z} ≤ ENNReal.ofReal D) :
    volume S ≤ ENNReal.ofReal (A*D) := by
  have hA := (Nat.cast_nonneg N (α := ℝ)).trans hN
  have hs : S ⊆ ⋃ n ∈ Finset.range N, {z ∈ S | F n z} := by
    intro z hz
    obtain ⟨n,hn,hz'⟩ := hf z hz
    exact mem_iUnion₂.mpr ⟨n,hn,hz,hz'⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun n _ => h n).trans ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul hA]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hN) bot_le

end SixSeven.Flight.Twin
