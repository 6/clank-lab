import Main.Impulse
import Main.Direction

/-! All constants in the last-crossing argument are uniform over labels.
The width of the time window is s / (K max(cut,exit speed)). -/
noncomputable section
namespace SixSeven.Last
open NBody Filter Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
local notation "d" => Setting.d

def amp (w : Triple n) := Real.sqrt (2 * (w.mx hm).μ * (m w.i * m w.j)^2 / 0.3)

def rate (w : Triple n) (c : ℝ) := 2*(w.my hm).μ*(∑ i, m i)/c^2

structure Scale (w : Triple n) (v c C : ℝ) : Prop where
  one : 1 ≤ v
  layer : SlabScale hm v c
  narrow : h n v ≤ s n v
  short : m w.i*m w.j/(0.3*v^2) < c*s n v
  small : amp hm w/v ≤ s n v * speedCut v
  angular : (d:ℝ)*(d*(C*lam n v)) + 3*(amp hm w/v) < c*s n v*speedCut v/2
  remainder : 2*((∑ i, m i)^2/(c*s n v)) + 3/(4*(w.my hm).μ*s n v) ≤ v^2/10

structure Width (w : Triple n) (c K : ℝ) : Prop where
  force : 2*rate hm w c ≤ K
  radial : 2*(1 + 4*w.upper hm) ≤ K

omit [Setting] in
lemma width (c : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ w, Width hm w c K := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun w : Triple n =>
    max (2*rate hm w c) (2*(1+4*w.upper hm)))).bddAbove
  refine ⟨max 1 B,by positivity,fun w => ?_⟩
  exact ⟨(le_max_left _ _).trans ((hB (mem_range_self w)).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((hB (mem_range_self w)).trans (le_max_right _ _))⟩

omit [Setting] in
lemma angular_gap (n : ℕ) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in atTop, B*lam n v < c*s n v * speedCut v := by
  have ha : 0 < (-a n + 0.40) - (1 + (-2 + eps n)) := by
    unfold a eps; split <;> norm_num
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_gt_atTop (B/c)),
    eventually_gt_atTop 0] with v hh hv
  rw [Real.rpow_sub hv,Real.rpow_add hv,Real.rpow_add hv,Real.rpow_one,
    div_lt_div_iff₀ hc (by positivity)] at hh
  rw [mul_assoc c,mul_comm c]
  exact hh

lemma scales (w : Triple n) (C : ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ v in atTop, SlabScale hm v c) : ∀ᶠ v in atTop, Scale hm w v c C := by
  have hR := eventually_hard n (2*(∑ i, m i)^2/c + 3/(4*(w.my hm).μ))
    (show 0 < (1:ℝ)/10 by norm_num)
  filter_upwards [hs,eventually_ge_atTop 1,
    eventually_hard n (m w.i*m w.j/0.3) hc,
    angular_gap n (amp hm w) zero_lt_one,
    angular_gap n ((d:ℝ)*(d*C)+3*amp hm w) (half_pos hc),hR] with v hs hv hx ha hb hr
  have hp := hs.positive
  have hμ := (w.my hm).μ_pos
  have hs' := s_pos n hp
  have hl : 1/v ≤ lam n v := by
    rw [lam,h,one_div,← Real.rpow_neg_one,show v * v ^ (-2 + eps n) = v ^ (1 + (-2 + eps n)) by rw [Real.rpow_add hp 1,Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hv (by unfold eps; split <;> norm_num)
  have he : amp hm w / v ≤ amp hm w * lam n v := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa using hl) (Real.sqrt_nonneg _)
  refine ⟨hv,hs,?_,?_,he.trans (by simpa using ha.le),?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hv (by unfold eps a; split <;> norm_num)
  · field_simp at hx ⊢; exact hx
  · linarith only [he,hb]
  · field_simp at hr ⊢
    linarith only [hr]

end SixSeven.Last
