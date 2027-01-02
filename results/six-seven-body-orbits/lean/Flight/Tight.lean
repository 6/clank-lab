import Flight.Spread

/-! On every component below a fixed distance threshold, the third
relative momentum stays bounded by its entry value plus a bounded impulse. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

lemma tight_entry {a t r : ℝ} (hat : a ≤ t) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a t))
    (ht : f t < r) :
    ∃ b ∈ Icc a t, (b = a ∨ f b = r) ∧ ∀ s ∈ Icc b t, f s ≤ r := by
  by_cases he : ∃ s ∈ Icc a t, f s = r
  · obtain ⟨b,⟨hb,hbr⟩,hm⟩ := (isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hc (continuousOn_const (c := r))) (fun _ hx => hx.1)).exists_isGreatest he
    refine ⟨b,hb,.inr hbr,fun s hs => ?_⟩
    have has := hb.1.trans hs.1
    by_contra! hn
    obtain ⟨w,hw,heq⟩ := intermediate_value_Icc' hs.2 (hc.mono (Icc_subset_Icc_left has))
      ⟨ht.le,hn.le⟩
    have hwb := hm ⟨⟨has.trans hw.1,hw.2⟩,heq⟩
    exact hn.ne' (by rwa [le_antisymm (hw.1.trans hwb) hs.1])
  refine ⟨a,left_mem_Icc.mpr hat,.inl rfl,fun s hs => ?_⟩
  by_contra! hn
  obtain ⟨w,hw,heq⟩ := intermediate_value_Icc' hs.2 (hc.mono (Icc_subset_Icc_left hs.1))
    ⟨ht.le,hn.le⟩
  exact he ⟨w,⟨hs.1.trans hw.1,hw.2⟩,heq⟩

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {D R H a t L : ℝ} {q u : ℝ → Config (Fin n)}

def entryCap (D H : ℝ) :=
  Real.sqrt ((H + (∑ i, m i)^2/(2*D) + m d.i*m d.j/(D/2)) * (2*(d.my hm).μ))

lemma entry_bound (hα : α = 1) (hD : 0 < D) {x y : Config (Fin n)}
    (ho : OffPair d x D) (hv : d.OuterBound hm y R) (he : |totalEnergy m x y| ≤ H)
    (hx : ‖d.x x‖ = D/2) : ‖d.p hm y‖ ≤ entryCap d hm D H := by
  have hu := (binding_bounds d hm hα hD ho hv he).2
  rw [binding_eq d hm hα,hx] at hu
  apply Real.le_sqrt_of_sq_le
  apply (div_le_iff₀ (mul_pos two_pos (d.my hm).μ_pos)).mp
  have hp := (d.mx hm).μ_pos
  linarith only [hu,show 0 ≤ ‖d.px hm y‖^2 / (2*(d.mx hm).μ) by positivity]

def tightCap (D H A : ℝ) (y : Config (Fin n)) :=
  A * ((d.my hm).μ * (2 * (∑ j, m j) * (D^2)⁻¹)) + max ‖d.p hm y‖ (entryCap d hm D H)

lemma p_deriv {I : Set ℝ} (hr : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => d.p hm (u s)) (d.p hm (force m (q t))) t := by
  have h := hasDerivAt_pi.mp (hr.velocity t ht)
  exact ((h d.k).fun_sub ((d.mx hm).center_deriv (h d.i) (h d.j))).const_smul (d.my hm).μ

theorem tight_bound (hα : α = 1) (hD : 0 < D) (hat : a ≤ t) (htL : t ≤ L)
    (hr : Regular m q u (Icc a t)) (ho : ∀ s ∈ Icc a t, ∃ w, OffPair w (q s) D)
    (hv : ∀ s ∈ Icc a t, d.OuterBound hm (u s) R)
    (he : ∀ s ∈ Icc a t, |totalEnergy m (q s) (u s)| ≤ H)
    (hx : ‖d.x (q t)‖ < D/2) : ‖d.p hm (u t)‖ ≤ tightCap d hm D H (L-a) (u a) := by
  have hc : ContinuousOn (fun s => d.x (q s)) (Icc a t) :=
    fun s hs => (x_deriv d hr hs).continuousAt.continuousWithinAt
  obtain ⟨b,hb,heq,hsmall⟩ := tight_entry hat hc.norm hx
  have off (s) (hs : s ∈ Icc b t) : OffPair d (q s) D := by
    obtain ⟨w,hw⟩ := ho s ⟨hb.1.trans hs.1,hs.2⟩
    exact hw.change ((hsmall s hs).trans_lt (half_lt_self hD))
  have hi : ‖d.p hm (u b)‖ ≤ max ‖d.p hm (u a)‖ (entryCap d hm D H) := by
    rcases heq with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (entry_bound d hm hα hD (off b (left_mem_Icc.mpr hb.2))
      (hv b hb) (he b hb) h)
  let K := (d.my hm).μ * (2 * (∑ j, m j) * (D^2)⁻¹)
  have hu : ContinuousOn (fun s => d.p hm (u s)) (Icc b t) := fun s hs =>
    (p_deriv d hm hr ⟨hb.1.trans hs.1,hs.2⟩).continuousAt.continuousWithinAt
  have hs : ‖d.p hm (u t)-d.p hm (u b)‖ ≤ (t-b)*K := by
    apply open_speed hb.2 hu
    intro s hs
    refine ⟨_,p_deriv d hm hr ⟨hb.1.trans hs.1.le,hs.2.le⟩,?_⟩
    rw [Triple.p,norm_smul,Real.norm_of_nonneg (d.my hm).μ_pos.le]
    exact mul_le_mul_of_nonneg_left ((off s (Ioo_subset_Icc_self hs)).accel hm hα hD) (d.my hm).μ_pos.le
  have hk : 0 ≤ K := by
    have hp := (d.my hm).μ_pos
    have hm' : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
    unfold K
    positivity
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub htL hb.1) hk)) hi)

end SixSeven.Flight
