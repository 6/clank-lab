import Common.Pretest
import Common.Relabel
import Main.Count
import Main.Decay

noncomputable section
namespace SixSeven
open NBody Binding Filter Set

variable {n : ℕ} [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

structure SlabScale (v c : ℝ) : Prop where
  positive : 0 < v
  lower : ∀ t : Triple n, c * t.lower hm ≤ 1
  outer : ∀ t : Triple n, c*s n v + t.upper hm * (2*s n v) ≤ qScale n v
  gap : c*s n v ≤ qScale n v
  hard : ∀ i j, (massesAt hm i j).hardRadius / v^2 < c*s n v

omit [Setting] in
lemma eventually_s (n : ℕ) (C : ℝ) : ∀ᶠ v in atTop, C * s n v ≤ qScale n v := by
  have he : 0 < a n - gamma n := by unfold a gamma; split <;> norm_num
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with v h hv
  rw [← le_div_iff₀ (s_pos n hv),qScale,s,← Real.rpow_sub hv]
  rwa [show -gamma n - -a n = a n - gamma n by ring]

omit [Setting] in
lemma eventually_hard (n : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in atTop, C / v^2 < c * s n v := by
  have he : 0 < -a n + 2 := by linarith [a_upper n]
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_gt_atTop (C/c)),
    eventually_gt_atTop 0] with v h hv
  rw [Real.rpow_add hv,Real.rpow_two,div_lt_iff₀' hc] at h
  rw [div_lt_iff₀ (sq_pos_of_pos hv),mul_assoc]
  exact h

theorem slab_scales :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ v in atTop, SlabScale hm v c := by
  obtain ⟨c,hc,hc'⟩ := scale_coeff hm
  have ho : ∀ᶠ v in atTop, ∀ t : Triple n,
      c*s n v + t.upper hm * (2*s n v) ≤ qScale n v := by
    refine eventually_all.mpr fun t => ?_
    filter_upwards [eventually_s n (c + 2*t.upper hm)] with v h
    exact le_trans (by ring_nf; exact le_rfl) h
  have hh : ∀ᶠ v in atTop, ∀ i j, (massesAt hm i j).hardRadius / v^2 < c*s n v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_hard n _ hc
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,ho,eventually_s n c,hh] with v hv h₁ h₂ h₃
  exact ⟨hv,hc',h₁,h₂,h₃⟩

/-- The closest pair can differ between entry and exit. -/
theorem endpoint_state (hα : α = 1) {c v : ℝ} (hc : 0 < c) (hv : SlabScale hm v c)
    {G : ℝ → ℝ} (hG : Cutoff G) {q : Config (Fin n)} (u : Config (Fin n))
    (t : Triple n) (hq : t.Qge hm q (qScale n v)) (hs : t.S hm q ∈ Icc (s n v) (2*s n v)) :
    ∃ w, t.Same w ∧ w.Closest q ∧
      count hm G v q u = G (w.e hm q u / v^2) ∧
      |t.Hstar hm q u - w.e hm q u - ‖w.p hm u‖^2 / (2*(w.my hm).μ)| ≤
        (∑ l, m l)^2 / (c*s n v) := by
  obtain ⟨w,hw,hw'⟩ := t.closest_exists q
  rw [hw.S_eq hm] at hs
  have hq' := hw.separated hm hq
  have hp := s_pos n hv.positive
  have hl : c*s n v ≤ w.S hm q / w.lower hm := by
    rw [le_div_iff₀ (w.lower_pos hm),mul_right_comm]
    exact (mul_le_of_le_one_left hp.le (hv.lower w)).trans hs.1
  have ho : c*s n v + w.upper hm * w.S hm q ≤ qScale n v := by
    have hu : 0 ≤ w.upper hm := by unfold Triple.upper; positivity
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hu)).trans (hv.outer w)
  have ha := w.slab_apart hm hq' hw' hv.gap ho hl
  refine ⟨w,hw,hw',count_single hm w u hα hv.positive ha hv.hard hG,?_⟩
  rw [hw.energy_eq hm]
  exact w.slab_energy hm hα (mul_pos hc hp) hq' hw' hv.gap ho hl u

end SixSeven
