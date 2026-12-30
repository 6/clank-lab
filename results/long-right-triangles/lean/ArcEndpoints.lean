import ArcOverlap

/-! Christ–Iliopoulou use closed centered arcs. The circle pairing in
`ChristIliopoulouThm1_5` uses open arcs and has the same value. -/
noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Interval

namespace Graham.ArcOverlap

/-- The closed centered arc from Christ–Iliopoulou, Theorem 1.5. -/
def centeredClosedArc (a : ℝ) : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Icc (-a / 2) (a / 2)

/-- Closed-interval centred-arc upper bound on `𝕋 = ℝ/ℤ`: `⟨1_{A⋆} * 1_{B⋆}, 1_{C⋆}⟩_𝕋`. -/
def circleUpperClosed (a b c : ℝ) : ℝ :=
  triplePairing (AddCircle (1 : ℝ)) (@AddCircle.haarAddCircle 1 ⟨one_pos⟩)
    ((centeredClosedArc a).indicator 1) ((centeredClosedArc b).indicator 1)
    ((centeredClosedArc c).indicator 1)

/-- Singletons have measure zero under `AddCircle.haarAddCircle`. -/
lemma haarAddCircle_singleton (x : AddCircle (1 : ℝ)) :
    (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) {x} = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have h1 : (∫ t : AddCircle (1 : ℝ), ({x} : Set (AddCircle (1 : ℝ))).indicator (1 : AddCircle (1 : ℝ) → ℝ) t
      ∂AddCircle.haarAddCircle) = 0 := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x
    let r0 : ℝ := Int.fract r
    have hr0_mem : r0 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
    have hr0_eq : ((r0 : ℝ) : AddCircle (1 : ℝ)) = x := by
      rw [← hr, QuotientAddGroup.eq]
      refine ⟨Int.floor r, ?_⟩
      simp only [zsmul_eq_mul, mul_one, r0, Int.fract]
      ring
    have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ({x} : Set (AddCircle (1 : ℝ))).indicator (1 : AddCircle (1 : ℝ) → ℝ) (t : AddCircle (1 : ℝ)) = 0 := by
      have hfin : ({r0, (1 : ℝ)} : Set ℝ).Finite := Set.toFinite _
      have hnull : volume.restrict (Ioc (0 : ℝ) 1) {r0, (1 : ℝ)} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hfin.measure_zero volume)) bot_le
      have hae_set : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 :=
        ae_restrict_mem measurableSet_Ioc
      filter_upwards [hae_set, compl_mem_ae_iff.mpr hnull] with t ht hnot
      have hne_r0 : t ≠ r0 := fun h => hnot (Or.inl h)
      have hne_1 : t ≠ 1 := fun h => hnot (Or.inr h)
      have hnot_eq : ((t : ℝ) : AddCircle (1 : ℝ)) ≠ x := by
        intro hEq
        rw [← hr0_eq, QuotientAddGroup.eq] at hEq
        obtain ⟨k, hk⟩ := hEq
        simp only [zsmul_eq_mul, mul_one] at hk
        have htlt : t < 1 := lt_of_le_of_ne ht.2 hne_1
        have hlt1 : (-1 : ℝ) < (k : ℝ) := by linarith [htlt, hr0_mem.1]
        have hlt2 : (k : ℝ) < 1 := by linarith [ht.1, hr0_mem.2]
        have hk0 : k = 0 := by
          have h1' : (-1 : ℤ) < k := by exact_mod_cast hlt1
          have h2' : k < (1 : ℤ) := by exact_mod_cast hlt2
          omega
        rw [hk0, Int.cast_zero] at hk
        exact hne_r0 (by linarith)
      exact Set.indicator_of_notMem hnot_eq 1
    rw [integral_congr_ae hae, integral_zero]
  rw [integral_indicator_one (measurableSet_singleton x)] at h1
  have hfin : (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) {x} ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_zero_iff _).mp (by simpa [Measure.real_def] using h1) |>.resolve_right hfin

/-- `centeredClosedArc a` and `centeredArc a` differ by at most two endpoints, hence agree
almost everywhere under Haar measure on `AddCircle (1 : ℝ)`. -/
theorem centeredClosedArc_ae_eq_centeredArc (a : ℝ) :
    (centeredClosedArc a : Set (AddCircle (1 : ℝ))) =ᵐ[@AddCircle.haarAddCircle 1 ⟨one_pos⟩]
      centeredArc a := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hsub : centeredArc a ⊆ centeredClosedArc a :=
    Set.image_mono Set.Ioo_subset_Icc_self
  have hdiff_sub : centeredClosedArc a \ centeredArc a ⊆
      {((-a / 2 : ℝ) : AddCircle (1 : ℝ)), ((a / 2 : ℝ) : AddCircle (1 : ℝ))} := by
    rintro x ⟨⟨t, ht, rfl⟩, hnot⟩
    rcases lt_or_eq_of_le ht.1 with hlt1 | heq1
    · rcases lt_or_eq_of_le ht.2 with hlt2 | heq2
      · exact False.elim (hnot ⟨t, ⟨hlt1, hlt2⟩, rfl⟩)
      · exact Or.inr (by simp [heq2])
    · exact Or.inl (by simp [← heq1])
  have hpair_null : μ {((-a / 2 : ℝ) : AddCircle (1 : ℝ)), ((a / 2 : ℝ) : AddCircle (1 : ℝ))} = 0 := by
    have hEq : ({((-a / 2 : ℝ) : AddCircle (1 : ℝ)), ((a / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _) =
        {((-a / 2 : ℝ) : AddCircle (1 : ℝ))} ∪ {((a / 2 : ℝ) : AddCircle (1 : ℝ))} :=
      Set.insert_eq _ _
    rw [hEq]
    exact measure_union_null (haarAddCircle_singleton _) (haarAddCircle_singleton _)
  have hnull : μ (centeredClosedArc a \ centeredArc a) = 0 :=
    measure_mono_null hdiff_sub hpair_null
  have hdiff_null : μ (centeredArc a \ centeredClosedArc a) = 0 := by
    have hempty : centeredArc a \ centeredClosedArc a = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hx => hsub hx
    rw [hempty, measure_empty]
  rw [MeasureTheory.ae_eq_set]
  exact ⟨hnull, hdiff_null⟩

/-- Closed-interval and open-interval `circleUpper` agree identically on `ℝ³`. -/
theorem circleUpperClosed_eq_circleUpper (a b c : ℝ) :
    circleUpperClosed a b c = circleUpper a b c := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have hind_ae : ∀ t : ℝ, (centeredClosedArc t).indicator (1 : AddCircle (1 : ℝ) → ℝ) =ᵐ[μ]
      (centeredArc t).indicator 1 := fun t => by
    filter_upwards [centeredClosedArc_ae_eq_centeredArc t] with x hx
    change (x ∈ centeredClosedArc t) = (x ∈ centeredArc t) at hx
    by_cases hmem : x ∈ centeredArc t
    · simp [Set.indicator_of_mem (hx.mpr hmem), Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem (mt hx.mp hmem), Set.indicator_of_notMem hmem]
  have hb_ind := hind_ae b
  have hc_ind := hind_ae c
  have hinner : ∀ x : AddCircle (1 : ℝ),
      (∫ y, (centeredClosedArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x - y) *
          (centeredClosedArc b).indicator 1 y ∂μ) =
      (∫ y, (centeredArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x - y) *
          (centeredArc b).indicator 1 y ∂μ) := by
    intro x
    let E : Set (AddCircle (1 : ℝ)) :=
      {x - ((-a / 2 : ℝ) : AddCircle (1 : ℝ)), x - ((a / 2 : ℝ) : AddCircle (1 : ℝ))}
    have hEnull : μ E = 0 := by
      have hEq : E = {x - ((-a / 2 : ℝ) : AddCircle (1 : ℝ))} ∪
          {x - ((a / 2 : ℝ) : AddCircle (1 : ℝ))} := Set.insert_eq _ _
      rw [hEq]
      exact measure_union_null (haarAddCircle_singleton _) (haarAddCircle_singleton _)
    have hcomp : (fun y : AddCircle (1 : ℝ) => (centeredClosedArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x - y)) =ᵐ[μ]
        fun y => (centeredArc a).indicator 1 (x - y) := by
      filter_upwards [compl_mem_ae_iff.mpr hEnull] with y hy
      have hnot1 : x - y ≠ ((-a / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        intro h; apply hy; left; simp [← h]
      have hnot2 : x - y ≠ ((a / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        intro h; apply hy; right; simp [← h]
      have hiff : x - y ∈ centeredClosedArc a ↔ x - y ∈ centeredArc a := by
        constructor
        · rintro ⟨t, ht, hEq⟩
          rcases lt_or_eq_of_le ht.1 with hlt1 | heq1
          · rcases lt_or_eq_of_le ht.2 with hlt2 | heq2
            · exact ⟨t, ⟨hlt1, hlt2⟩, hEq⟩
            · exact False.elim (hnot2 (by rw [← hEq, heq2]))
          · exact False.elim (hnot1 (by rw [← hEq, ← heq1]))
        · exact fun h => Set.image_mono Set.Ioo_subset_Icc_self h
      by_cases hmem : x - y ∈ centeredArc a
      · simp [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
    exact integral_congr_ae (hcomp.mul hb_ind)
  unfold circleUpperClosed circleUpper triplePairing
  change ∫ x, (∫ y, (centeredClosedArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x - y) *
      (centeredClosedArc b).indicator 1 y ∂μ) * (centeredClosedArc c).indicator 1 x ∂μ =
    ∫ x, (∫ y, (centeredArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ) (x - y) *
      (centeredArc b).indicator 1 y ∂μ) * (centeredArc c).indicator 1 x ∂μ
  simp_rw [hinner]
  exact integral_congr_ae (EventuallyEq.rfl.mul hc_ind)

end Graham.ArcOverlap
