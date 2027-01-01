import Common.Bounded
import Common.Geometry
import Common.Relabel

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma scale_coeff : ∃ c : ℝ, 0 < c ∧ ∀ t : Triple n, c * t.lower hm ≤ 1 := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun t : Triple n => t.lower hm)).bddAbove
  refine ⟨1 / (|K|+1),by positivity,fun t => ?_⟩
  have hk : t.lower hm ≤ K := hK (mem_range_self t)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < |K| + 1)]
  linarith [le_abs_self K]

lemma h_pos (n : ℕ) {v : ℝ} (hv : 0 < v) : 0 < h n v := Real.rpow_pos_of_pos hv _

lemma eventually_below_h (n : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in atTop, K / v^2 < c * h n v := by
  have he : 0 < eps n := by unfold eps; split <;> norm_num
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_gt_atTop (K/c)),
    eventually_gt_atTop 0] with v h' hv
  rw [div_lt_iff₀' hc] at h'
  rw [div_lt_iff₀ (sq_pos_of_pos hv),mul_assoc,h,← Real.rpow_two,← Real.rpow_add hv,
    show -2 + eps n + 2 = eps n by ring]
  exact h'

variable [Setting] {q u : Config (Fin n)} {v c : ℝ}

lemma Triple.S_diameter (t : Triple n) (q : Config (Fin n)) :
    t.S hm q ≤ t.lower hm * diameter q t.i t.j t.k := by
  have hx : ‖t.x q‖ ≤ diameter q t.i t.j t.k := (le_max_left _ _).trans (le_max_left _ _)
  have hy : ‖q t.k - q t.i‖ ≤ diameter q t.i t.j t.k :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hg : ‖t.g hm q - q t.i‖ ≤ ‖t.x q‖ := by
    simpa [g,x,PairMass.center] using (t.mx hm).left_norm (q t.j - q t.i)
  apply t.S_le hm hx
  rw [y]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q t.i) _).trans (by
    rw [norm_sub_rev (q t.i)]; linarith)

lemma ordinary_fixed (hv : 0 < v) (hc : ∀ t : Triple n, c * t.lower hm ≤ 1)
    (ho : Ordinary hm v q u) : FixedBounds hm (v^2) (c*h n v) q u := by
  refine ⟨ho.1,fun i j k hij hik hjk => ?_⟩
  let t : Triple n := ⟨i,j,k,hij,hik,hjk⟩
  apply le_of_mul_le_mul_left _ (t.lower_pos hm)
  rw [← mul_assoc,mul_comm (t.lower hm)]
  exact (mul_le_of_le_one_left (h_pos n hv).le (hc t)).trans
    ((ho.2 t).trans (t.S_diameter hm q))

theorem ordinary_safe (hα : α = 1) (A : ℝ) :
    ∀ᶠ v in atTop, ∀ q u, Ordinary hm v q u → Safe hm A v q u := by
  obtain ⟨c,hc,hc'⟩ := scale_coeff hm
  filter_upwards [eventually_below_h n (2*A) hc,eventually_gt_atTop 0] with v he hv q u ho
  have hs := ordinary_fixed hm hv hc' ho
  rintro (⟨⟨i,j⟩,hij⟩|⟨⟨i,j,k⟩,hij,hik,hjk⟩)
  · exact neg_le_iff_add_nonneg.mp (hs.lower i j hij)
  · apply sub_nonneg.mpr
    refine le_trans ?_ (hs.spread i j k hij hik hjk)
    simpa [len,hα,Real.rpow_neg hv.le,div_eq_mul_inv] using he.le

theorem ordinary_guard (hα : α = 1) {A B C : ℝ} (hp : Parameters hm A B C) :
    ∀ᶠ v in atTop, ∀ q u, Ordinary hm v q u → totalEnergy m q u ≤ B*v^2 →
      Function.Injective q → Guard hm (len v) (B*v^2) q u := by
  filter_upwards [ordinary_safe hm hα A,eventually_gt_atTop 0] with v hs hv q u ho he
  exact fun hf => hp.guard hv (hs q u ho) hf he

theorem ordinary_motion (hα : α = 1) {A B C : ℝ} (hp : Parameters hm A B C) :
    ∀ᶠ v in atTop, ∀ {a b : ℝ} {q u : ℝ → Config (Fin n)}, a ≤ b →
      Regular m q u (Icc a b) →
      (∀ t ∈ Icc a b, Ordinary hm v (q t) (u t)) →
      (∀ t ∈ Icc a b, totalEnergy m (q t) (u t) ≤ B*v^2) →
      ‖q b-q a‖ ≤ 3*(len v + (b-a)*(C*v)) ∧
      (b-a ≤ duration C v → ‖q b-q a‖ ≤ 3*len v) := by
  filter_upwards [ordinary_guard hm hα hp,eventually_gt_atTop 0] with v hg hv
  intro a b q u hab hr ho he
  have hs := fun t ht => hg _ _ (ho t ht) (he t ht) (hr.free t ht)
  refine ⟨hr.displacement hab (hp.speed_cap hv) hs,fun h => ?_⟩
  exact hr.short_motion hab (hp.speed_cap hv) hs
    ((mul_le_mul_of_nonneg_right h (mul_pos hp.speed hv).le).trans_eq (hp.times_speed hv))

theorem must_leave_ordinary {M T a : ℝ} {z : FullPhase (Fin n)} (hv : 0 < v)
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (ha : 0 ≤ a) (har : Reaches m z a) :
    ∃ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Ioc a T ∧ (q 0,u 0) = z ∧
      Regular m q u (Icc 0 τ) ∧ ¬ Ordinary hm v (q τ) (u τ) := by
  obtain ⟨c,hc,hc'⟩ := scale_coeff hm
  obtain ⟨τ,q,u,ht,he,hr,hf⟩ := must_exit hm hz hex ha har (v^2) (mul_pos hc (h_pos n hv))
  exact ⟨τ,q,u,ht,he,hr,fun ho => hf (ordinary_fixed hm hv hc' ho)⟩

end SixSeven
