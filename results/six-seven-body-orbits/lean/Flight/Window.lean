import Flight.ContactBounds

/-! # Isolation window before a deep hit

A failure of the separation test at contact pays for one whole ordinary
motion interval. The enlarged tests concern the same labeled triple
throughout, even if its closest pair changes. -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma cm_sub (x y : Config (Fin n)) :
    d.cm hm x - d.cm hm y = d.cm hm (x-y) := by
  simp only [Triple.cm,Triple.g,PairMass.center_sub,Pi.sub_apply]

lemma separation_motion {x y : Config (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (h : d.OuterBound hm (x-y) R) :
    separation d hm x ≤ separation d hm y + 2*R := by
  obtain ⟨h₁,h₂⟩ := separation_spec d hm x
  rw [← sub_le_iff_le_add,le_separation]
  refine ⟨by linarith,?_,?_⟩
  · intro i hi
    have he := norm_sub_norm_le (x i-d.cm hm x) (y i-d.cm hm y)
    rw [show x i-d.cm hm x-(y i-d.cm hm y) = (x-y) i-d.cm hm (x-y) by
      rw [← cm_sub,Pi.sub_apply]; abel] at he
    linarith [h₂.1 _ hi,norm_sub_le ((x-y) i) (d.cm hm (x-y)),h.1,h.2 i hi]
  intro i j hi hj hij
  have he := norm_sub_norm_le (x i-x j) (y i-y j)
  rw [show x i-x j-(y i-y j) = (x-y) i-(x-y) j by simp only [Pi.sub_apply]; abel] at he
  linarith [h₂.2 i j hi hj hij,norm_sub_le ((x-y) i) ((x-y) j),h.2 i hi,h.2 j hj]

lemma diameter_motion {x y : Config (Fin n)} :
    diameter x d.i d.j d.k ≤ 2*d.upper hm*d.S hm y + 2*‖x-y‖ := by
  have h (i j : Fin n) (hi : ¬d.Outside i) (hj : ¬d.Outside j) :
      ‖x i-x j‖ ≤ 2*d.upper hm*d.S hm y + 2*‖x-y‖ := by
    have he := norm_sub_norm_le (x i-x j) (y i-y j)
    rw [show x i-x j-(y i-y j) = (x-y) i-(x-y) j by simp only [Pi.sub_apply]; abel] at he
    linarith [member_dist hm d hi hj y,norm_sub_le ((x-y) i) ((x-y) j),
      norm_le_pi_norm (x-y) i,norm_le_pi_norm (x-y) j]
  exact max_le (max_le (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside]))
    (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside])))
    (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside]))

def nearContact (v : ℝ) (x : Config (Fin n)) : Prop :=
  diameter x d.i d.j d.k ≤ (2*d.upper hm + 1)*h n v ∧
  separation d hm x ≤ 5*qScale n v

variable {d}

theorem isolation_window (hα : α = 1) {A B D : ℝ} (hp : Parameters hm A B D) :
    ∀ᶠ v in atTop, ∀ (q u : ℝ → Config (Fin n)) (l t : ℝ) (d : Triple n),
      Regular m q u (Icc l t) → Incoming hm v q u d l t → duration D v < t-l →
      (∀ x ∈ Icc l t, totalEnergy m (q x) (u x) ≤ B*v^2) →
      ¬ d.Qge hm (q t) (4*qScale n v) →
      ∀ x ∈ Icc (t-duration D v) t, nearContact d hm v (q x) := by
  have hlt : (-2:ℝ) < -gamma n := by unfold gamma; split <;> norm_num
  filter_upwards [ordinary_motion hm hα hp,h_above_binary n 6,eventually_power hlt 6,
    eventually_gt_atTop 0] with v hm' hh hq hv q u l t d hr hi hd he hf x hx
  have hs : Icc x t ⊆ Icc l t := Icc_subset_Icc (by linarith [hx.1]) le_rfl
  have hm'' := (hm' hx.2 (hr.mono hs) (fun y hy => hi.ordinary y (hs hy))
    (fun y hy => he y (hs hy))).2 (by linarith [hx.1])
  rw [norm_sub_rev] at hm''
  have hlen : 6*len v ≤ h n v := by rwa [len_newton hα hv,← mul_div_assoc,mul_one]
  have hlen' : 6*len v ≤ qScale n v := by rwa [len,hα,div_one,qScale]
  refine ⟨?_,?_⟩
  · have h := diameter_motion d hm (x := q x) (y := q t)
    rw [hi.hits] at h
    linarith
  have hn : separation d hm (q t) < 4*qScale n v :=
    lt_of_not_ge fun h => hf ((le_separation d hm).mp h).2
  linarith [separation_motion d hm (norm_nonneg (q x-q t)) (outer_of_norm hm d le_rfl)]

lemma isolation_payment (hα : α = 1) {v D t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (ht : duration D v ≤ t) {G : ℝ → ℝ≥0∞}
    (hg : ∀ x ∈ Icc (t-duration D v) t, ENNReal.ofReal (D*v^3) ≤ G x) :
    1 ≤ ∫⁻ x in Icc 0 t, G x := by
  have he : duration D v * (D*v^3) = 1 := by
    rw [duration,len_newton hα hv]
    field_simp
  have hd := div_pos (len_pos hv) (mul_pos hD hv)
  change 0 < duration D v at hd
  refine le_trans ?_ (lintegral_mono_set
    (Icc_subset_Icc (sub_nonneg.mpr ht) le_rfl))
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hg)
  rw [setLIntegral_const,Real.volume_Icc,sub_sub_cancel,
    ← ENNReal.ofReal_mul (by positivity),mul_comm,he,ENNReal.ofReal_one]

end SixSeven.Flight
