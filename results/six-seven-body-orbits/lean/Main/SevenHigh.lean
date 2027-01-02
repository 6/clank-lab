import Main.SevenGeneric
import Main.Global

/-! Uniform separation for seven bodies with a rank gap above ten.
At a closest pair at distance r ≤ 1, kinetic energy times r stays
bounded. Removing the pair costs O(√r) in relative angular momentum. -/

noncomputable section
namespace SixSeven.Seven
open NBody MeasureTheory Filter Set
open scoped Matrix.Norms.Elementwise Topology

set_option synthInstance.maxSize 4096

section
variable [Setting] {m : Fin 7 → ℝ} (hm : ∀ i, 0 < m i)
  {q u : Config (Fin 7)} {r E δ : ℝ}

def budget (m : Fin 7 → ℝ) (E : ℝ) : ℝ :=
  |E| + (∑ i, ∑ j, m i * m j) / 2

include hm in
lemma scaled_energy (hα : α = 1) (he : totalEnergy m q u = E)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : Separated r q) :
    kinetic m u * r ≤ budget m E := by
  have hp : ∑ i, ∑ j, m i * m j * newton (q j - q i) * r ≥
      ∑ i, ∑ j, -(m i * m j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc, ← mul_neg_one]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hm i) (hm j)).le
    by_cases hij : i = j
    · simp [hij, newton_zero]
    have h := hs i j hij
    rw [newton, hα, Real.rpow_neg_one, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ (hr.trans_le h),
      mul_one]
    exact h
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib] at hp
  have hE : E * r ≤ |E| := (mul_le_mul_of_nonneg_right (le_abs_self E) hr.le).trans
    (mul_le_of_le_one_right (abs_nonneg _) hr')
  rw [← he, totalEnergy, potential] at hE ⊢
  unfold budget
  linarith only [hp, hE]

include hm in
private lemma speed_at_min (hk : kinetic m u * r ≤ budget m E) (hr : 0 < r)
    (i : Fin 7) {b : ℝ} (hb : 0 < b) (hi : budget m E * r < m i / 2 * b^2) :
    ‖u i‖ * r < b := by
  have h : m i / 2 * ‖u i‖^2 ≤ kinetic m u :=
    Finset.single_le_sum (f := fun j => m j / 2 * ‖u j‖^2)
      (fun j _ => mul_nonneg (half_pos (hm j)).le (sq_nonneg _)) (Finset.mem_univ i)
  have hh := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h hr.le).trans hk) hr.le).trans_lt hi
  have ht : (‖u i‖ * r)^2 < b^2 := by
    apply lt_of_mul_lt_mul_left _ (half_pos (hm i)).le
    linarith only [hh]
  nlinarith only [ht, hb, mul_nonneg (norm_nonneg (u i)) hr.le]

include hm in
private lemma pair_threshold (hα : α = 1) (E : ℝ) (hδ : 0 < δ) (i j : Fin 7) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ q u : Config (Fin 7), i ≠ j → r = ‖q j - q i‖ → 0 < r →
      Separated r q → totalEnergy m q u = E → Gap (spin m q u) 10 δ → False := by
  let b (i j : Fin 7) := δ / (4 * (massesAt hm i j).μ)
  have hb (i j) : 0 < b i j := div_pos hδ (by have := (massesAt hm i j).μ_pos; positivity)
  have ht (l : Fin 7) : ∀ᶠ r : ℝ in 𝓝 0, budget m E * r < m l / 2 * (b i j)^2 := by
    have hc : Continuous fun r : ℝ => budget m E * r := by fun_prop
    exact (hc.tendsto 0).eventually (eventually_lt_nhds
      (show budget m E * 0 < m l / 2 * (b i j)^2 by
        simpa using mul_pos (half_pos (hm l)) (pow_pos (hb i j) 2)))
  filter_upwards [ht i, ht j, eventually_lt_nhds zero_lt_one] with r hi hj hr'
  intro q u hij heq hr hs he hg
  have hk := scaled_energy hm hα he hr hr'.le hs
  have hrel : ‖u j - u i‖ * r < 2 * b i j := by
    have h := mul_le_mul_of_nonneg_right (norm_sub_le (u j) (u i)) hr.le
    linarith only [h, speed_at_min hm hk hr i (hb i j) hi, speed_at_min hm hk hr j (hb i j) hj]
  have hm' := (massesAt hm i j).μ_pos
  have h := (hg _ (after_one hm q u hij)).trans (norm_joint (massesAt hm i j) (q i) (q j) (u i) (u j))
  rw [← heq] at h
  unfold b at hrel
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at hrel
  linarith only [h, hrel]

include hm in
/-- Uniform over the entire energy and angular momentum level set with
collision-free positions. The radius is independent of the time horizon. -/
theorem separation (hα : α = 1) (E : ℝ) (hδ : 0 < δ) :
    ∃ d > 0, ∀ q u : Config (Fin 7), Function.Injective q → totalEnergy m q u = E →
      Gap (spin m q u) 10 δ → Separated d q := by
  have ht : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j : Fin 7, ∀ q u : Config (Fin 7), i ≠ j →
      r = ‖q j - q i‖ → 0 < r → Separated r q → totalEnergy m q u = E →
      Gap (spin m q u) 10 δ → False :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    pair_threshold hm hα E hδ i j
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨d,hd,fun q u hq he hg a c hac => le_of_not_gt fun hlt => ?_⟩
  let S : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let D (p : Fin 7 × Fin 7) := ‖q p.2 - q p.1‖
  have hmem (i j) (hij : i ≠ j) : (i,j) ∈ S := by simp [S,hij]
  obtain ⟨⟨i,j⟩,hp,hmin⟩ := S.exists_min_image D ⟨(a,c),hmem a c hac⟩
  have hij : i ≠ j := (Finset.mem_filter.mp hp).2
  let r := ‖q j - q i‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.ne hij.symm))
  have hrd : r < d := (hmin (a,c) (hmem a c hac)).trans_lt hlt
  have hh := hs (y := r) (by simpa [Real.dist_eq, abs_of_pos hr] using hrd)
  have sep : Separated r q := fun s t h => hmin (s,t) (hmem s t h)
  exact hh i j q u hij rfl hr sep he hg

include hm in
theorem uniform_separation (hα : α = 1) {z : FullPhase (Fin 7)} (hδ : 0 < δ)
    (hg : Gap (spin m z.1 z.2) 10 δ) :
    ∃ d > 0, ∀ T, UniformGap m z T d := by
  obtain ⟨d,hd,h⟩ := separation hm hα (totalEnergy m z.1 z.2) hδ
  refine ⟨d,hd,fun T t q u ht hz hr => ?_⟩
  have ht' : t ∈ Icc (0:ℝ) t := ⟨ht.1,le_rfl⟩
  subst z
  apply h (q t) (u t) (hr.free _ ht') (hr.conserve_energy ht')
  rwa [conserve hr ht']

include hm in
lemma separated_forward (hα : α = 1) {z : FullPhase (Fin 7)} (hz : Function.Injective z.1)
    (hr : 10 < (spin m z.1 z.2).rank) :
    ∃ d > 0, ∃ q u : ℝ → Config (Fin 7), (q 0,u 0) = z ∧ Regular m q u (Ici 0) ∧
      ∀ t ≥ 0, Separated d (q t) := by
  obtain ⟨δ,hδ,hg⟩ := gap_of_rank hr
  obtain ⟨d,hd,hu⟩ := uniform_separation hm hα hδ hg
  obtain ⟨q,u,h₀,h⟩ := forward_of_reaches hm (z := z)
    fun T hT => (hu T).reaches hm hd hz hT
  exact ⟨d,hd,q,u,h₀,h,fun t ht =>
    hu t t q u ⟨ht,le_rfl⟩ h₀ (h.mono Icc_subset_Ici_self)⟩

lemma spin_reverse (m : Fin 7 → ℝ) (q u : Config (Fin 7)) :
    (spin m q (-u)).rank = (spin m q u).rank := by
  have hn (x p : Space) : biv x (-p) = -biv x p := by ext; simp [biv]; abel
  have he : spin m q (-u) = -spin m q u := by
    simp only [spin, moment, Pi.neg_apply, hn, smul_neg, Finset.sum_neg_distrib]
    abel
  rw [he]
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors (spin m q u)
    (mem_nonZeroDivisors_of_ne_zero (show (-1:ℝ) ≠ 0 by norm_num))

include hm in
/-- Pointwise two-sided motion with one global lower bound on all distances.
The rank hypothesis alone suffices once the initial positions are distinct. -/
theorem separated_motion (hα : α = 1) {z : FullPhase (Fin 7)} (hz : Function.Injective z.1)
    (hr : 10 < (spin m z.1 z.2).rank) :
    ∃ d > 0, ∃ q u : ℝ → Config (Fin 7), (q 0,u 0) = z ∧ Regular m q u univ ∧
      ∀ t, Separated d (q t) := by
  obtain ⟨a,ha,x,y,hxy,h,hsep⟩ := separated_forward hm hα hz hr
  obtain ⟨b,hb,q,u,hqu,h',hsep'⟩ := separated_forward hm hα (z := (z.1,-z.2)) hz
    (by simpa only [spin_reverse] using hr)
  obtain ⟨hq,hu⟩ := Prod.mk.inj hqu
  have he : (q (-0),-u (-0)) = z := by simp [hq,hu]
  refine ⟨min a b,lt_min ha hb,_,_,?_,h'.reverse.join_zero h (he.trans hxy.symm),?_⟩
  · simpa only [splice,ite_true,le_refl] using he
  intro t i j hij
  by_cases ht : t ≤ 0
  · simp only [splice, ite_eq_left ht]
    exact (min_le_right a b).trans (hsep' _ (neg_nonneg.mpr ht) i j hij)
  simp only [splice, ite_eq_right ht]
  exact (min_le_left a b).trans (hsep _ (le_of_not_ge ht) i j hij)

include hm in
theorem separated_ae (hα : α = 1) (hd : 12 ≤ Setting.d) :
    ∀ᵐ z : FullPhase (Fin 7), ∃ d > 0, ∃ q u : ℝ → Config (Fin 7), (q 0,u 0) = z ∧
      Regular m q u univ ∧ ∀ t, Separated d (q t) := by
  filter_upwards [initial_injective, generic_twelve hm hd] with z hz h
  exact separated_motion hm hα hz (by rw [h.1]; decide)

include hm in
theorem twelve_forward (hα : α = 1) (hd : 12 ≤ Setting.d) :
    ∀ᵐ z : FullPhase (Fin 7), Forward m z := by
  filter_upwards [separated_ae hm hα hd] with z hz
  obtain ⟨_,_,q,u,h₀,h,_⟩ := hz
  exact ⟨q,u,h₀,h.mono (subset_univ _)⟩

end

theorem twelve_global {d : ℕ} (hd : 12 ≤ d) (m : Fin 7 → ℝ) (hm : ∀ i, 0 < m i) :
    Global d m := by
  let _ : Setting := ⟨d,1,by omega,by norm_num,by norm_num⟩
  exact global_of_forward rfl (twelve_forward hm rfl hd)

end SixSeven.Seven
