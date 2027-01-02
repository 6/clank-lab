import Flight.Contact
import Flight.Scales
import Common.Geometry

/-! # Restart geometry

No triple, including a relabeling of the previous one, can start strictly
inside the outer shell at a valid restart. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable {n : ℕ}

private def members (d : Triple n) : Finset (Fin n) := {d.i,d.j,d.k}

private lemma members_card (d : Triple n) : (members d).card = 3 := by
  simp [members,d.hij,d.hik,d.hjk]

private lemma mem_iff (d : Triple n) (l : Fin n) : l ∈ members d ↔ ¬ d.Outside l := by
  simp [members,Triple.Outside]
  tauto

lemma outside_member {d w : Triple n} (hn : ¬ d.Same w) :
    ∃ i, d.Outside i ∧ ¬w.Outside i := by
  by_contra! h
  have hs : members w ⊆ members d := fun i hi =>
    (mem_iff d i).mpr fun he => (mem_iff w i).mp hi (h i he)
  have he := Finset.eq_of_subset_of_card_le hs (by rw [members_card,members_card])
  apply hn
  intro i
  apply not_iff_not.mp
  rw [← mem_iff,← mem_iff,he]

variable [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma member_dist (d : Triple n) {i j : Fin n} (hi : ¬d.Outside i) (hj : ¬d.Outside j)
    (q : Config (Fin n)) : ‖q i-q j‖ ≤ 2*d.upper hm*d.S hm q := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (d.cm hm q) _).trans ?_
  rw [norm_sub_rev (d.cm hm q)]
  linarith [d.member_le hm hi q,d.member_le hm hj q]

lemma upper_pos (d : Triple n) : 0 < d.upper hm := by
  have := (d.mx hm).μ_pos
  have := (d.my hm).μ_pos
  unfold Triple.upper
  positivity

theorem restart_size {M : ℝ} (hM : 0 < M) :
    ∀ᶠ v in atTop, ∀ q : ℝ → Config (Fin n), Separated (1/M) (q 0) →
      ∀ t, restart hm v q t → ∀ w : Triple n, 2 * s n v ≤ w.S hm (q t) := by
  have he : ∀ᶠ v in atTop, ∀ w : Triple n,
      4*w.upper hm*s n v ≤ 1/M ∧ 4*w.upper hm*s n v ≤ qScale n v / 2 := by
    refine eventually_all.mpr fun w => ?_
    have hp : 0 < a n := by unfold a; split <;> norm_num
    filter_upwards [eventually_power (neg_lt_neg (gamma_lt_a n)) (8*w.upper hm),
      ((tendsto_rpow_neg_atTop hp).const_mul (4*w.upper hm)).eventually_le_const
        (show 4*w.upper hm*0 < 1/M by rw [mul_zero]; positivity)] with v hv hv'
    exact ⟨hv',by unfold s qScale; linarith⟩
  filter_upwards [he,eventual_separation hm] with v he hs q hq t ht w
  have hp := upper_pos hm w
  apply le_of_mul_le_mul_left _ (show 0 < 2 * w.upper hm by positivity)
  rcases ht with rfl | ⟨d,hd,hQ⟩
  · have h := member_dist hm w (i := w.j) (j := w.i) (by simp [Triple.Outside])
      (by simp [Triple.Outside]) (q 0)
    linarith [(he w).1,hq w.i w.j w.hij]
  by_cases hh : d.Same w
  · rw [← hh.S_eq hm,hd]
  obtain ⟨i,hi,hw⟩ := outside_member hh
  obtain ⟨j,hj,hij⟩ : ∃ j, ¬w.Outside j ∧ i ≠ j := by
    by_cases hij : i = w.i
    · exact ⟨w.j,by simp [Triple.Outside],hij ▸ w.hij⟩
    exact ⟨w.i,by simp [Triple.Outside],hij⟩
  have hl : qScale n v / 2 ≤ ‖q t i - q t j‖ := by
    by_cases hj' : d.Outside j
    · linarith [hQ.2 i j hi hj' hij,norm_nonneg (q t i - q t j)]
    linarith [hQ.1 i hi,half_separated d hm hs hd.le le_rfl j hj',
      norm_sub_le_norm_sub_add_norm_sub (q t i) (q t j) (d.cm hm (q t))]
  linarith [(he w).2,member_dist hm w hw hj (q t)]

end SixSeven.Flight
