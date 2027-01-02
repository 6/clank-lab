import Flight.Powers
import Flight.Slope

/-! # A finite descending dyadic grid with the endpoint in the upper bin -/

noncomputable section
namespace SixSeven.Flight
open Filter MeasureTheory
open scoped ENNReal
variable {v x r s y : ℝ}

lemma Base.un (h : Base v) (hx : Up v x r) (k : ℕ) : Up v (x^k) (r*k) := by
  rw [Up,Real.rpow_mul_natCast h.pos.le]
  exact ⟨pow_nonneg hx.1 _,pow_le_pow_left₀ hx.1 hx.2 _⟩

lemma Base.dn (h : Base v) (hx : Down v x r) (k : ℕ) : Down v (x^k) (r*k) := by
  rw [Down,Real.rpow_mul_natCast h.pos.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg h.pos.le _) hx _

def gridCount (v : ℝ) := ⌈(63/Real.log 2)*Real.log v⌉₊ + 1
def mesh (v : ℝ) : Finset ℝ := (Finset.range (gridCount v)).image (fun j => v^3 / (2:ℝ)^j)

lemma mesh_small : ∀ᶠ v in atTop, Up v ((mesh v).card:ℝ) 0.0003 := by
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventual_base,up_const (63/Real.log 2) (by positivity)] with v hv hc
  have hn : ((mesh v).card:ℝ) ≤ (gridCount v:ℝ) := by
    exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
  have hl := Real.log_nonneg hv.large.le
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 63/Real.log 2*Real.log v by positivity)
  refine ⟨by positivity,hn.trans ?_⟩
  apply le_trans _ (hv.upper (hv.plus (hv.um hc hv.log) hv.two) (by norm_num : _ ≤ (0.0003:ℝ))).2
  unfold gridCount
  push_cast
  linarith

lemma mesh_covers (hv : 0 < v) (hx : v^(-60:ℝ) ≤ x) (hy : x ≤ v^3) :
    ∃ U ∈ mesh v, U/2 < x ∧ x ≤ U := by
  have hp := (Real.rpow_pos_of_pos hv _).trans_le hx
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hy) (one_lt_two : (1:ℝ)<2)
  have hl := Real.log_le_log (by positivity) (hj.trans (div_le_div_of_nonneg_left (by positivity)
    (show 0 < v^(-60:ℝ) by positivity) hx))
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_rpow hv] at hl
  have hjc : (j:ℝ) ≤ 63/Real.log 2*Real.log v := by
    field_simp
    push_cast at hl
    linarith
  have hn : j < gridCount v := Nat.lt_succ_of_le (by
    exact_mod_cast (hjc.trans (Nat.le_ceil _)))
  refine ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hn,rfl⟩,?_,?_⟩
  · field_simp at hj' ⊢
    rw [pow_succ (2:ℝ) j] at hj'
    linarith
  · field_simp at hj ⊢
    linarith

def Fits {X : Type*} [MeasureSpace X] (v r : ℝ) (S : Set X) :=
  volume S ≤ ENNReal.ofReal (v^r)

variable {X : Type*} [MeasureSpace X] {S T : Set X}

lemma Fits.mono (h : Fits v r S) (hT : T ⊆ S) : Fits v r T := (measure_mono hT).trans h

lemma Fits.by_cost (ha : volume S ≤ ENNReal.ofReal x) (hx : Up v x r) : Fits v r S :=
  ha.trans (ENNReal.ofReal_le_ofReal hx.2)

lemma Fits.cover {ι : Type*} (hv : Base v) {I : Finset ι} (hc : Up v (I.card:ℝ) s)
    (F : ι → Set X) (h : S ⊆ ⋃ i ∈ I, F i) (hf : ∀ i ∈ I, Fits v r (F i)) :
    Fits v (s+r) S := by
  apply Fits.by_cost _ (hv.um hc (hv.up r))
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i hi => hf i hi).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,ENNReal.ofReal_mul hc.1]

end SixSeven.Flight
