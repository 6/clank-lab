import Flight.Scales
import Flight.Dyadic

/-! # Scalar bounds uniform over real speed exponents -/

noncomputable section
namespace SixSeven.Flight
open Filter

def Up (v x r : ℝ) := 0 ≤ x ∧ x ≤ v^r
def Down (v x r : ℝ) := v^r ≤ x
variable {v x y r s t : ℝ}

lemma up_const (x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ v in atTop, Up v x 0.0001 := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0001)).eventually_ge_atTop x]
    with v h using ⟨hx,h⟩

lemma down_const (x : ℝ) (hx : 0 < x) :
    ∀ᶠ v in atTop, Down v x (-0.0001) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0001)).eventually_le_const hx

structure Base (v : ℝ) : Prop where
  large : 1 < v
  two : Up v 2 0.0001
  log : Up v (Real.log v) 0.0001

lemma eventual_base : ∀ᶠ v in atTop, Base v := by
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ)<0.0001 by norm_num)).bound one_pos
  filter_upwards [eventually_gt_atTop 1,up_const 2 (by norm_num),hs] with v hv ht he
  rw [Real.rpow_one,one_mul,Real.norm_of_nonneg (Real.log_nonneg hv.le),
    Real.norm_of_nonneg (by positivity : 0 ≤ v^(0.0001:ℝ))] at he
  exact ⟨hv,ht,Real.log_nonneg hv.le,he⟩

namespace Base
variable (h : Base v)
include h

lemma pos : 0 < v := zero_lt_one.trans h.large
lemma up (r : ℝ) : Up v (v^r) r := ⟨Real.rpow_nonneg h.pos.le _,le_rfl⟩
lemma down (r : ℝ) : Down v (v^r) r := by have := h.pos; exact le_rfl
lemma high : Up v v 1 := by simpa using h.up 1
lemma low : Down v v 1 := by simpa using h.down 1
lemma u1 : Up v 1 0 := by simpa using h.up 0
lemma d1 : Down v 1 0 := by simpa using h.down 0
lemma upper (hx : Up v x r) (he : r ≤ t) : Up v x t :=
  ⟨hx.1,hx.2.trans (Real.rpow_le_rpow_of_exponent_le h.large.le he)⟩
lemma lower (hx : Down v x r) (he : t ≤ r) : Down v x t :=
  (Real.rpow_le_rpow_of_exponent_le h.large.le he).trans hx
lemma le (hx : Up v x r) (hy : Down v y s) (he : r ≤ s) : x ≤ y :=
  (h.upper hx he).2.trans hy
lemma lt (hx : Up v x r) (hy : Down v y s) (he : r < s) : x < y :=
  hx.2.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt h.large he).trans_le hy)
lemma um (hx : Up v x r) (hy : Up v y s) : Up v (x*y) (r+s) := by
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  rw [Real.rpow_add h.pos]
  exact mul_le_mul hx.2 hy.2 hy.1 (Real.rpow_nonneg h.pos.le _)
lemma dm (hx : Down v x r) (hy : Down v y s) : Down v (x*y) (r+s) := by
  rw [Down,Real.rpow_add h.pos]
  exact mul_le_mul hx hy (Real.rpow_nonneg h.pos.le _) ((Real.rpow_nonneg h.pos.le _).trans hx)
lemma ud (hx : Up v x r) (hy : Down v y s) : Up v (x/y) (r-s) := by
  have hp := Real.rpow_pos_of_pos h.pos s
  refine ⟨div_nonneg hx.1 (hp.le.trans hy),?_⟩
  rw [Real.rpow_sub h.pos]
  exact div_le_div₀ (Real.rpow_nonneg h.pos.le _) hx.2 hp hy
lemma dd (hx : Down v x r) (hy : Up v y s) (hp : 0 < y) : Down v (x/y) (r-s) := by
  rw [Down,Real.rpow_sub h.pos]
  exact div_le_div₀ ((Real.rpow_nonneg h.pos.le _).trans hx) hx hp hy.2
lemma us (hx : Up v x r) : Up v (x^2) (r+r) := by rw [sq]; exact h.um hx hx
lemma ds (hx : Down v x r) : Down v (x^2) (r+r) := by rw [sq]; exact h.dm hx hx
lemma plus (hx : Up v x r) (hy : Up v y s) : Up v (x+y) (0.0001+max r s) := by
  have hu := h.um h.two (h.up (max r s))
  exact ⟨add_nonneg hx.1 hy.1, le_trans (by linarith only
    [(h.upper hx (le_max_left r s)).2,(h.upper hy (le_max_right r s)).2]) hu.2⟩

end Base
end SixSeven.Flight
