import Main.SevenGeneric
import NBody.Reduction
import NBody.Select

/-! For Newtonian gravity, the stopping length is v⁻². A binary below
that length has small angular momentum even when its internal speed
is large. At the larger length c/v we use the speed cap for centers. -/

noncomputable section
namespace SixSeven.Seven
open NBody MeasureTheory Filter Set
open scoped Matrix.Norms.Elementwise Topology

set_option synthInstance.maxSize 4096

variable [Setting] {m : Fin 7 → ℝ} {hm : ∀ i, 0 < m i}
  {A B C δ c v : ℝ} {q u : Config (Fin 7)} {i j k : Fin 7}

lemma len_newton (hα : α = 1) (hv : 0 < v) : len v = (v^2)⁻¹ := by
  rw [len, hα, div_one, Real.rpow_neg hv.le, Real.rpow_ofNat]

omit [Setting] in
lemma mass_le (hm : ∀ i, 0 < m i) (i : Fin 7) : m i ≤ ∑ j, m j :=
  Finset.single_le_sum (f := m) (fun j _ => (hm j).le) (Finset.mem_univ i)

lemma reduced_le (p : PairMass) : p.μ ≤ p.b := by
  rw [PairMass.μ, div_le_iff₀ p.total_pos, PairMass.total]
  nlinarith [sq_nonneg p.b]

/-- The two smallness conditions have distinct uses. The first controls
a binary via its energy, the second compares the two distance scales. -/
structure Scale (m : Fin 7 → ℝ) (A B C δ c v : ℝ) : Prop where
  speed : 0 < v
  radius : 0 < c
  gap : 0 < δ
  energy : 8 * (∑ i, m i) * (allowance (Fin 7) B + B) * len v < (δ / 2)^2
  short : 2 * enlarged A v < c / v
  orbit : 8 * c * (∑ i, m i) * C < δ / 2

theorem scales (hα : α = 1) (hp : Parameters hm A B C) (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ v : ℝ in atTop, Scale m A B C δ c v := by
  have hC := hp.speed
  have hS := (hm 0).trans_le (mass_le hm 0)
  let c := δ / (32 * (∑ i, m i) * C)
  have hc : 0 < c := by unfold c; positivity
  have horb : 8 * c * (∑ i, m i) * C < δ / 2 := by
    unfold c
    field_simp
    linarith
  have hl : Tendsto len atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (show 0 < 2/α from div_pos two_pos α_pos)
  have ht := (hl.const_mul (8 * (∑ i, m i) * (allowance (Fin 7) B + B))).eventually_lt_const
    (show 8 * (∑ i, m i) * (allowance (Fin 7) B + B) * 0 < (δ / 2)^2 by
      rw [mul_zero]; positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [ht, eventually_gt_atTop ((4*A+12)/c), eventually_gt_atTop 0] with v ht hv hv'
  refine ⟨hv',hc,hδ,ht,?_,horb⟩
  rw [div_lt_iff₀ hc] at hv
  rw [enlarged, len_newton hα hv']
  field_simp
  linarith

namespace Scale

variable (s : Scale m A B C δ c v) (hp : Parameters hm A B C)

include s hp in
lemma level : A * len v ≤ enlarged A v := by
  have hA : 0 < A := by linarith [hp.size]
  have hl := len_pos s.speed
  unfold enlarged
  nlinarith

include s in
lemma small_joint (p : PairMass) (hb : p.b ≤ ∑ i, m i) (x y w z : Space)
    (hr : ‖y - x‖ ≤ c / v) (hu : ‖z - w‖ ≤ 4 * C * v) :
    ‖joint p x y w z‖ < δ / 2 := by
  have hv := s.speed
  have hc := s.radius
  have hμ := p.μ_pos
  calc
    _ ≤ 2 * (‖y - x‖ * (p.μ * ‖z - w‖)) := norm_joint ..
    _ ≤ 2 * (c / v * ((∑ i, m i) * (4 * C * v))) := by
      have ht := (reduced_le p).trans hb
      have hS := hμ.trans_le ht
      gcongr
    _ = 8 * c * (∑ i, m i) * C := by field_simp; ring
    _ < _ := s.orbit

omit [Setting] in
private lemma internal_estimate {μ a b r w R D S : ℝ}
    (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hm : μ ≤ S) (hd : 0 < D) (hs : r ≤ R) (hR : R = (v^2)⁻¹) (hv : 0 < v)
    (h : μ / 2 * w^2 ≤ a * v^2 + b * r⁻¹)
    (he : 8 * S * (a + b) * R < (D / 2)^2) :
    2 * (r * (μ * w)) < D / 2 := by
  have hr' : r * v^2 ≤ 1 := by
    rw [hR, ← one_div, le_div_iff₀ (by positivity)] at hs
    exact hs
  have hi : μ / 2 * w^2 * r ≤ a + b := calc
    _ ≤ (a * v^2 + b * r⁻¹) * r := mul_le_mul_of_nonneg_right h hr.le
    _ = a * (r * v^2) + b := by field_simp
    _ ≤ _ := by simpa using add_le_add_left (mul_le_mul_of_nonneg_left hr' ha) b
  have hS := hμ.trans_le hm
  have hsq : (2 * (r * (μ * w)))^2 < (D / 2)^2 := calc
    _ = 8 * μ * (μ / 2 * w^2 * r) * r := by ring
    _ ≤ 8 * S * (a + b) * R := by gcongr
    _ < _ := he
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

include s hp in
lemma tiny (hα : α = 1) (g : Guard hm (len v) (B*v^2) q u)
    (hij : i ≠ j) (hr : ‖q j - q i‖ < len v) :
    ‖binary hm q u i j‖ < δ / 2 := by
  have h := g.relative hij (hr.trans_le (by linarith [g.positive]))
  have hb : 0 < B := by linarith [hp.energy]
  have ha : 0 ≤ allowance (Fin 7) B := by unfold allowance; positivity
  have hr' := norm_pos_iff.mpr (sub_ne_zero.mpr (g.free.ne hij.symm))
  rw [hα, Real.rpow_neg_one, show allowance (Fin 7) (B*v^2) = allowance (Fin 7) B * v^2 by
    unfold allowance; ring] at h
  have hh := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp.mass i j)
    (inv_nonneg.mpr hr'.le)))
  apply (norm_joint (massesAt hm i j) (q i) (q j) (u i) (u j)).trans_lt
  exact internal_estimate (massesAt hm i j).μ_pos ha hb.le hr'
    ((reduced_le _).trans (mass_le hm j)) s.gap hr.le (len_newton hα s.speed) s.speed hh s.energy

end Scale
end SixSeven.Seven
