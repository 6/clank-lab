import Scottish110.Singular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact half-turns of long bands with straight (or sheared) sides. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Real Set Filter Topology

namespace Scottish110

/-- Entry-exit relation of a half-turn `h` of the open region `S` with closure `B`. -/
def HT (S B : Set Pl) (h : Pl → Pl) (w w' : Pl) : Prop := (w ∈ S ∧ w' = h w) ∨ (w ∉ B ∧ w' = w)

/-- A positive function bounded below integrates to a diffeomorphism of the line. -/
lemma mkHomeo {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (h : ∀ x, b ≤ φ x) (c : ℝ) :
    ∃ F : ℝ ≃ₜ ℝ, (∀ x, HasDerivAt F (φ x) x) ∧ F c = 0 ∧ StrictMono F ∧
      ∀ x, F x = ∫ s in c..x, φ s := by
  set F : ℝ → ℝ := fun x => ∫ s in c..x, φ s with hF
  have d : ∀ x, HasDerivAt F (φ x) x := fun x =>
    (hφ.continuous.integral_hasStrictDerivAt c x).hasDerivAt
  have hm : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(d x).deriv]; exact hb.trans_le (h x)
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have grow : ∀ x y, x ≤ y → b * (y - x) ≤ F y - F x := fun x y hxy =>
    (convex_univ).mul_sub_le_image_sub_of_le_deriv hc.continuousOn
      (fun x _ => (d x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(d x).deriv]; exact h x) x trivial y trivial hxy
  have F0 : F c = 0 := by simp [hF]
  have hs : Function.Surjective F := by
    intro y
    have h1 : F (c - |y| / b) ≤ y := by
      have := grow (c - |y| / b) c (by have := div_nonneg (abs_nonneg y) hb.le; linarith)
      rw [F0, sub_sub_cancel, mul_div_cancel₀ _ hb.ne'] at this
      linarith [neg_abs_le y]
    have h2 : y ≤ F (c + |y| / b) := by
      have := grow c (c + |y| / b) (by have := div_nonneg (abs_nonneg y) hb.le; linarith)
      rw [F0, add_sub_cancel_left, mul_div_cancel₀ _ hb.ne'] at this
      linarith [le_abs_self y]
    have h3 : c - |y| / b ≤ c + |y| / b := by
      have := div_nonneg (abs_nonneg y) hb.le; linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc h3 hc.continuousOn ⟨h1, h2⟩
    exact ⟨x, hx⟩
  exact ⟨(hm.orderIsoOfSurjective F hs).toHomeomorph, d, F0, hm, fun _ => rfl⟩

lemma symm_smooth {F : ℝ ≃ₜ ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x)
    (d : ∀ x, HasDerivAt F (φ x) x) : ContDiff ℝ ∞ F.symm := by
  have hF : ContDiff ℝ ∞ F := by
    have hd : deriv F = φ := funext fun x => (d x).deriv
    exact contDiff_infty_iff_deriv.2 ⟨fun x => (d x).differentiableAt, hd ▸ hφ⟩
  exact F.contDiff_symm_deriv (fun x => (h0 x).ne') d hF

lemma symm_deriv {F : ℝ ≃ₜ ℝ} {φ : ℝ → ℝ} (h0 : ∀ x, 0 < φ x)
    (d : ∀ x, HasDerivAt F (φ x) x) (x : ℝ) : HasDerivAt F.symm (φ (F.symm x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse F.symm.continuous.continuousAt (d _) (h0 _).ne'
    (Eventually.of_forall F.apply_symm_apply)

/-- The profile used to straighten the disc `ξ² + y² < R`. -/
lemma profile {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : ∃ r x₁ b : ℝ, ∃ φ : ℝ → ℝ, 0 < r ∧ 0 < x₁ ∧
    x₁ < r ∧ 0 < b ∧ ContDiff ℝ ∞ φ ∧ (∀ x, b ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
    (∀ x, |x| ≤ x₁ → φ x = √(r ^ 2 - x ^ 2)) ∧ (∀ x, √(r ^ 2 - x ^ 2) ≤ φ x) ∧
    L ≤ ∫ s in (0 : ℝ)..x₁, φ s ∧ ∫ s in (0 : ℝ)..r, φ s < L + D := by
  set a := ∫ s in (0 : ℝ)..1, √(1 - s ^ 2) with ha
  have ha0 : 0 < a := by
    have c1 : Continuous fun s : ℝ => √(1 - s ^ 2) := by fun_prop
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (c1.intervalIntegrable 0 1)
      (fun x hx => Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])) one_pos
  set r := √((L + D / 2) / a) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 * a = L + D / 2 := by
    rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  set A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, √(r ^ 2 - s ^ 2) with hA
  have ci : Continuous fun s : ℝ => √(r ^ 2 - s ^ 2) := by fun_prop
  have Ar : A r = L + D / 2 := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun s : ℝ => √(r ^ 2 - s ^ 2)) (c := r)
    rw [mul_zero, mul_one] at this
    simp only [hA]
    rw [← this, ← hr2, ha, pow_two, mul_assoc, ← intervalIntegral.integral_const_mul r (fun s => √(1 - s ^ 2))]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show r * r - (r * s) ^ 2 = r ^ 2 * (1 - s ^ 2) by ring, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr0.le]
  have cA : Continuous A := continuous_iff_continuousAt.2 fun x =>
    (ci.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have e1 : ∀ᶠ x in 𝓝[<] r, L < A x := nhdsWithin_le_nhds
    (cA.continuousAt.eventually_const_lt (by rw [Ar]; linarith))
  have e2 : ∀ᶠ x in 𝓝[<] r, (r - x) * √(r ^ 2 - x ^ 2) < D / 2 := nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun x : ℝ => (r - x) * √(r ^ 2 - x ^ 2)).continuousAt.eventually_lt_const
      (by simp; linarith))
  have e3 : ∀ᶠ x in 𝓝[<] r, 0 < x := nhdsWithin_le_nhds (lt_mem_nhds hr0)
  obtain ⟨x₁, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
    (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  have h4 : x₁ < r := h4
  set x₂ := (x₁ + r) / 2 with hx2
  have h5 : x₁ < x₂ := by rw [hx2]; linarith
  have h6 : x₂ < r := by rw [hx2]; linarith
  have h7 : 0 < x₂ ^ 2 - x₁ ^ 2 := by nlinarith
  set c := √(r ^ 2 - x₁ ^ 2) with hc
  set χ : ℝ → ℝ := fun x => smoothTransition ((x₂ ^ 2 - x ^ 2) / (x₂ ^ 2 - x₁ ^ 2)) with hχ
  have χs : ContDiff ℝ ∞ χ := by have := st_smooth; fun_prop
  have χ0 : ∀ x, 0 ≤ χ x := fun x => smoothTransition.nonneg _
  have χ1 : ∀ x, χ x ≤ 1 := fun x => smoothTransition.le_one _
  have χa : ∀ x, x ^ 2 ≤ x₁ ^ 2 → χ x = 1 := fun x hx =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ h7]; linarith)
  have χb : ∀ x, x₂ ^ 2 ≤ x ^ 2 → χ x = 0 := fun x hx =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h7.le)
  set φ : ℝ → ℝ := fun x => √(r ^ 2 - x ^ 2) * χ x + (1 - χ x) * c with hφ
  have cle : ∀ x, x₁ ^ 2 ≤ x ^ 2 → √(r ^ 2 - x ^ 2) ≤ c := fun x hx =>
    Real.sqrt_le_sqrt (by linarith)
  have φge : ∀ x, √(r ^ 2 - x ^ 2) ≤ φ x := fun x => by
    rcases le_total (x ^ 2) (x₁ ^ 2) with h | h
    · simp only [hφ]; rw [χa x h]; linarith
    · have := cle x h
      simp only [hφ]; nlinarith [χ1 x]
  have φle : ∀ x, x₁ ^ 2 ≤ x ^ 2 → φ x ≤ c := fun x h => by
    have := cle x h
    simp only [hφ]; nlinarith [χ0 x]
  have φs : ContDiff ℝ ∞ φ := by
    refine ContDiff.add ?_ (by fun_prop)
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge (x ^ 2) (r ^ 2) with h | h
    · have q : ContDiffAt ℝ ∞ (fun x : ℝ => r ^ 2 - x ^ 2) x := by fun_prop
      exact (q.sqrt (sub_pos.2 h).ne').mul χs.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have cq : Continuous fun x : ℝ => x ^ 2 := by fun_prop
      filter_upwards [cq.continuousAt.eventually_const_lt
        (show x₂ ^ 2 < x ^ 2 by nlinarith)] with y hy
      rw [χb y hy.le, mul_zero]
  set b := √(r ^ 2 - x₂ ^ 2) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by nlinarith)
  have hbc : b ≤ c := Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨r, x₁, b, φ, hr0, h3, h4, hb0, φs, ?_, ?_, ?_, φge, ?_, ?_⟩
  · intro x
    rcases le_total (x ^ 2) (x₂ ^ 2) with h | h
    · exact (Real.sqrt_le_sqrt (by linarith)).trans (φge x)
    · simp only [hφ]; rw [χb x h]; linarith
  · intro x; simp only [hφ, hχ, neg_sq]
  · intro x hx
    have : x ^ 2 ≤ x₁ ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    simp only [hφ]; rw [χa x this]; ring
  · refine h1.le.trans (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_))
    rw [uIcc_of_le h3.le] at hs
    have : s ^ 2 ≤ x₁ ^ 2 := by nlinarith [hs.1, hs.2]
    simp only [hφ]; rw [χa s this]; ring
  · have I := fun p q : ℝ => φs.continuous.intervalIntegrable (μ := MeasureTheory.volume) p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 x₁) (I x₁ r)]
    have i1 : ∫ s in (0 : ℝ)..x₁, φ s ≤ L + D / 2 := by
      rw [← Ar]
      have e : ∫ s in (0 : ℝ)..x₁, φ s = A x₁ := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le h3.le] at hs
        have : s ^ 2 ≤ x₁ ^ 2 := by nlinarith [hs.1, hs.2]
        simp only [hφ]; rw [χa s this]; ring
      rw [e]
      have := intervalIntegral.integral_add_adjacent_intervals
        (ci.intervalIntegrable (μ := MeasureTheory.volume) 0 x₁) (ci.intervalIntegrable x₁ r)
      have h8 : 0 ≤ ∫ s in x₁..r, √(r ^ 2 - s ^ 2) :=
        intervalIntegral.integral_nonneg h4.le fun s _ => Real.sqrt_nonneg _
      simp only [hA]; linarith
    have i2 : ∫ s in x₁..r, φ s ≤ (r - x₁) * c := by
      have := intervalIntegral.integral_mono_on h4.le (I x₁ r)
        (intervalIntegrable_const (c := c)) fun s hs => φle s (by nlinarith [hs.1])
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- A region slightly larger than a closed disc, inside an open set. -/
lemma disc_room {R : ℝ} (hR : 0 < R) {O : Set Pl} (hO : IsOpen O)
    (h : ∀ w : Pl, w.1 ^ 2 + w.2 ^ 2 ≤ R → w ∈ O) :
    ∃ e, 0 < e ∧ 2 * e ≤ R ∧ ∀ w : Pl, w.1 ^ 2 + w.2 ^ 2 < R + 2 * e → w ∈ O := by
  have cρ : Continuous fun w : Pl => w.1 ^ 2 + w.2 ^ 2 := by fun_prop
  set K : Set Pl := {w | w.1 ^ 2 + w.2 ^ 2 ≤ 2 * R} ∩ Oᶜ with hK
  have Kc : IsCompact K := by
    refine (isCompact_closedBall (0 : Pl) (2 * R + 1)).of_isClosed_subset
      ((isClosed_le cρ continuous_const).inter hO.isClosed_compl) fun w hw => ?_
    have hw := hw.1
    simp only [mem_ofPred_eq] at hw
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor <;> rw [Real.norm_eq_abs] <;> refine abs_le_of_sq_le_sq ?_ (by linarith) <;>
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  rcases K.eq_empty_or_nonempty with hE | hE
  · refine ⟨R / 2, by linarith, by linarith, fun w hw => ?_⟩
    by_contra hc
    have : w ∈ K := ⟨by simp only [mem_ofPred_eq]; linarith, hc⟩
    rw [hE] at this; exact this
  · obtain ⟨p, hp, hmin⟩ := Kc.exists_isMinOn hE cρ.continuousOn
    have hpR : R < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hc; exact hp.2 (h p (not_lt.1 hc))
    refine ⟨min (R / 2) ((p.1 ^ 2 + p.2 ^ 2 - R) / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (R / 2) ((p.1 ^ 2 + p.2 ^ 2 - R) / 2)], fun w hw => ?_⟩
    by_contra hc
    have m1 := min_le_left (R / 2) ((p.1 ^ 2 + p.2 ^ 2 - R) / 2)
    have m2 := min_le_right (R / 2) ((p.1 ^ 2 + p.2 ^ 2 - R) / 2)
    have : w ∈ K := ⟨by simp only [mem_ofPred_eq]; linarith, hc⟩
    have := hmin this
    simp only [mem_ofPred_eq] at this
    linarith

/-- The straight band `|x| ≤ L, |s| < 1`, with caps of length less than `D`. -/
lemma straight {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : ∃ S B : Set Pl,
    (∀ w : Pl, |w.1| ≤ L → (w ∈ S ↔ |w.2| < 1) ∧ (w ∈ B ↔ |w.2| ≤ 1)) ∧
    (∀ w ∈ B, |w.1| < L + D ∧ |w.2| ≤ 1) ∧ (∀ w ∈ S, w ∈ B ∧ |w.2| < 1) ∧ (∀ w ∈ S, (-w.1, -w.2) ∈ S) ∧
    ∀ O : Set Pl, IsOpen O → Bornology.IsBounded O → B ⊆ O →
      Real O (HT S B fun w => (-w.1, -w.2)) := by
  obtain ⟨r, x₁, b, φ, hr, hx0, hx1, hb, φs, φb, φe, φa, φg, i1, i2⟩ := profile hL hD
  have φ0 : ∀ x, 0 < φ x := fun x => hb.trans_le (φb x)
  obtain ⟨F, dF, F0, Fm, FI⟩ := mkHomeo φs hb φb 0
  have Fo : ∀ x, F (-x) = -F x := by
    intro x
    have d : ∀ x, HasDerivAt (fun x => F (-x) + F x) 0 x := fun x => by
      have := (HasDerivAt.scomp x (dF (-x)) (hasDerivAt_neg x)).fun_add (dF x)
      refine this.congr_deriv ?_
      rw [φe]; simp
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) x 0
    simp only [neg_zero, F0, add_zero] at this
    linarith
  have Fso : ∀ x, F.symm (-x) = -F.symm x := fun x => by
    rw [← F.apply_symm_apply x, ← Fo, F.symm_apply_apply, F.symm_apply_apply]
  set f : Pl → Pl := fun w => (F.symm w.1, w.2 * φ (F.symm w.1)) with hf
  have fneg : ∀ w : Pl, f (-w.1, -w.2) = (-(f w).1, -(f w).2) := fun w => by
    simp only [hf, Fso, φe, neg_mul]
  have finj : Function.Injective f := by
    intro w w' h
    simp only [hf, Prod.mk.injEq] at h
    have h1 := F.symm.injective h.1
    rw [h1] at h
    exact Prod.ext h1 (mul_right_cancel₀ (φ0 _).ne' h.2)
  have absF : ∀ x y, 0 ≤ y → (|F.symm x| ≤ y ↔ |x| ≤ F y) := by
    intro x y _
    rw [abs_le, abs_le, ← Fo, ← Fm.le_iff_le, ← Fm.le_iff_le (b := y), F.apply_symm_apply]
  have hR : 0 < r ^ 2 := by positivity
  have core : ∀ w : Pl, (f w).1 ^ 2 + (f w).2 ^ 2 ≤ r ^ 2 →
      |w.1| < L + D ∧ |w.2| ≤ 1 ∧ ((f w).1 ^ 2 + (f w).2 ^ 2 < r ^ 2 → |w.2| < 1) := by
    intro w hw
    simp only [hf] at hw ⊢
    set x := F.symm w.1 with hx
    have p := φ0 x
    have h1 : |x| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w.2 * φ x)]) hr.le
    have h2 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [sq_nonneg (w.2 * φ x)]
    have h3 : r ^ 2 - x ^ 2 ≤ φ x ^ 2 := by
      have := φg x
      calc r ^ 2 - x ^ 2 = √(r ^ 2 - x ^ 2) ^ 2 := (Real.sq_sqrt h2).symm
        _ ≤ φ x ^ 2 := by gcongr
    have p2 : 0 < φ x ^ 2 := by positivity
    refine ⟨((absF w.1 r hr.le).1 h1).trans_lt (by rw [FI]; exact i2), ?_, fun h4 => ?_⟩
    · refine abs_le_of_sq_le_sq ?_ zero_le_one
      by_contra hc; push Not at hc
      nlinarith
    · refine abs_lt_of_sq_lt_sq ?_ zero_le_one
      by_contra hc; push Not at hc
      nlinarith
  refine ⟨{w | (f w).1 ^ 2 + (f w).2 ^ 2 < r ^ 2}, {w | (f w).1 ^ 2 + (f w).2 ^ 2 ≤ r ^ 2},
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun O Oo Ob hO => ?_⟩
  · have h1 : |F.symm w.1| ≤ x₁ := (absF _ _ hx0.le).2 (hw.trans (by rw [FI]; exact i1))
    have h2 := φa _ h1
    have h3 : 0 < r ^ 2 - F.symm w.1 ^ 2 := by
      nlinarith [sq_abs (F.symm w.1), abs_nonneg (F.symm w.1)]
    simp only [mem_ofPred_eq, hf]
    rw [h2, mul_pow, Real.sq_sqrt h3.le, ← sq_lt_one_iff_abs_lt_one, ← sq_le_one_iff_abs_le_one]
    constructor <;> constructor <;> intro h <;> nlinarith
  · simp only [mem_ofPred_eq] at hw
    exact ⟨(core w hw).1, (core w hw).2.1⟩
  · simp only [mem_ofPred_eq] at hw ⊢
    exact ⟨hw.le, (core w hw.le).2.2 hw⟩
  · simp only [mem_ofPred_eq, fneg, neg_sq] at hw ⊢; exact hw
  · -- the straightening is a homeomorphism, so there is room
    set k : Pl → Pl := fun w => (F w.1, w.2 / φ w.1) with hk
    have kc : Continuous k := by
      have := F.continuous
      exact (by fun_prop : Continuous fun w : Pl => F w.1).prodMk
        (Continuous.div (by fun_prop) (φs.continuous.comp continuous_fst) fun w => (φ0 _).ne')
    have kf : ∀ w, k (f w) = w := fun w => by
      simp only [hk, hf, F.apply_symm_apply]
      rw [mul_div_cancel_right₀ _ (φ0 _).ne']
    have fk : ∀ w, f (k w) = w := fun w => by
      simp only [hk, hf, F.symm_apply_apply]
      rw [div_mul_cancel₀ _ (φ0 _).ne']
    obtain ⟨e, he, heR, hroom⟩ := disc_room hR (Oo.preimage kc) fun w hw => by
      refine hO ?_
      simp only [mem_ofPred_eq, fk]; exact hw
    have hφs := symm_smooth φs φ0 dF
    have tri := (half_turn he heR).tri (Γ := F.symm) (g := fun x => (φ (F.symm x))⁻¹)
      (m := fun _ => 0) (U' := O) (symm_deriv φ0 dF)
      (ContDiff.inv (φs.comp hφs) fun x => (φ0 _).ne') (fun x => inv_pos.2 (φ0 _)) contDiff_const
      (fun w hw => by
        have := hroom (f w) (by simpa [hf, div_eq_mul_inv] using hw)
        simpa [kf] using this) Ob
    refine tri.mono subset_rfl Ob ?_
    intro w w' h
    simp only [sub_zero, div_inv_eq_mul] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, finj ?_⟩
      rw [fneg]; exact h2
    · exact Or.inr ⟨not_le.2 h1, finj h2⟩

/-- **Bands.** The region `|s - m x| < g x` over `|x - c| ≤ l`, closed off by caps of length less
than `d`, has an exact half-turn. -/
theorem band {c l d g₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hg0 : 0 < g₀) {g m : ℝ → ℝ}
    (gs : ContDiff ℝ ∞ g) (ms : ContDiff ℝ ∞ m) (hg : ∀ x, g₀ ≤ g x)
    (ge : ∀ x, g (2 * c - x) = g x) : ∃ S B : Set Pl,
    (∀ w : Pl, |w.1 - c| ≤ l → (w ∈ S ↔ |w.2 - m w.1| < g w.1) ∧
      (w ∈ B ↔ |w.2 - m w.1| ≤ g w.1)) ∧
    (∀ w ∈ B, |w.1 - c| < l + d ∧ |w.2 - m w.1| ≤ g w.1) ∧
    (∀ w ∈ S, w ∈ B ∧ |w.2 - m w.1| < g w.1) ∧
    (∀ w ∈ S, (2 * c - w.1, m (2 * c - w.1) - (w.2 - m w.1)) ∈ S) ∧
    ∀ O : Set Pl, IsOpen O → Bornology.IsBounded O → B ⊆ O →
      Real O (HT S B fun w => (2 * c - w.1, m (2 * c - w.1) - (w.2 - m w.1))) := by
  have gp : ∀ x, 0 < g x := fun x => hg0.trans_le (hg x)
  obtain ⟨Γ, dΓ, Γ0, Γm, -⟩ := mkHomeo gs hg0 hg c
  have Γo : ∀ x, Γ (2 * c - x) = -Γ x := by
    intro x
    have d : ∀ x, HasDerivAt (fun x => Γ (2 * c - x) + Γ x) 0 x := fun x => by
      have := (HasDerivAt.scomp x (dΓ (2 * c - x)) ((hasDerivAt_id' x).const_sub (2 * c))).fun_add
        (dΓ x)
      refine this.congr_deriv ?_
      rw [ge]; simp
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) x c
    simp only [show 2 * c - c = c by ring, Γ0, add_zero] at this
    linarith
  have hL : 0 < Γ (c + l) := by rw [← Γ0]; exact Γm (by linarith)
  have hD : 0 < Γ (c + l + d) - Γ (c + l) := sub_pos.2 (Γm (by linarith))
  obtain ⟨S, B, h1, h2, h3, h5, h4⟩ := straight hL hD
  rw [add_sub_cancel] at h2
  set f : Pl → Pl := fun w => (Γ w.1, (w.2 - m w.1) / g w.1) with hf
  have finj : Function.Injective f := by
    intro w w' h
    simp only [hf, Prod.mk.injEq] at h
    have h1 := Γ.injective h.1
    rw [h1, div_left_inj' (gp _).ne'] at h
    exact Prod.ext h1 (by linarith [h.2])
  have flat : ∀ w : Pl, |w.1 - c| ≤ l → |Γ w.1| ≤ Γ (c + l) := by
    intro w hw
    have := abs_le.1 hw
    rw [abs_le, ← Γo, Γm.le_iff_le, Γm.le_iff_le]
    constructor <;> linarith
  have ab : ∀ w : Pl, |(f w).2| = |w.2 - m w.1| / g w.1 := fun w => by
    simp only [hf]; rw [abs_div, abs_of_pos (gp _)]
  have fh : ∀ w : Pl, f (2 * c - w.1, m (2 * c - w.1) - (w.2 - m w.1)) = (-(f w).1, -(f w).2) :=
    fun w => by
      simp only [hf]
      rw [Γo, ge, sub_sub_cancel_left, neg_div]
  refine ⟨f ⁻¹' S, f ⁻¹' B, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    fun O Oo Ob hO => ?_⟩
  · have := h1 (f w) (flat w hw)
    rw [ab, div_lt_one (gp _), div_le_one (gp _)] at this
    exact this
  · obtain ⟨a1, a2⟩ := h2 _ hw
    rw [ab, div_le_one (gp _)] at a2
    refine ⟨?_, a2⟩
    have a1 : |Γ w.1| < Γ (c + l + d) := a1
    rw [abs_lt, ← Γo, Γm.lt_iff_lt, Γm.lt_iff_lt] at a1
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2]
  · obtain ⟨a1, a2⟩ := h3 _ hw
    rw [ab, div_lt_one (gp _)] at a2
    exact ⟨a1, a2⟩
  · rw [mem_preimage, fh]; exact h5 _ hw
  · set k : Pl → Pl := fun w => (Γ.symm w.1, m (Γ.symm w.1) + w.2 * g (Γ.symm w.1)) with hk
    have kc : Continuous k := by
      have := Γ.symm.continuous; have := gs.continuous; have := ms.continuous
      fun_prop
    have kf : ∀ w, k (f w) = w := fun w => by
      simp only [hk, hf, Γ.symm_apply_apply]
      rw [div_mul_cancel₀ _ (gp _).ne', add_sub_cancel]
    have fk : ∀ w, f (k w) = w := fun w => by
      simp only [hk, hf, Γ.apply_symm_apply]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (gp _).ne']
    have fc : Continuous f := by
      have := Γ.continuous; have := gs.continuous; have := ms.continuous
      exact (by fun_prop : Continuous fun w : Pl => Γ w.1).prodMk
        (Continuous.div (by fun_prop) (by fun_prop) fun w => (gp _).ne')
    have bO : Bornology.IsBounded (k ⁻¹' O) := by
      have : k ⁻¹' O ⊆ f '' closure O := fun w hw => ⟨k w, subset_closure hw, fk w⟩
      exact ((Ob.isCompact_closure.image fc).isBounded).subset this
    have tri := (h4 (k ⁻¹' O) (Oo.preimage kc) bO (fun w hw => hO (by
      change f (k w) ∈ B; rw [fk]; exact hw))).tri (U' := O) dΓ gs gp ms
      (fun w hw => by
        have : k (f w) ∈ O := hw
        rwa [kf] at this) Ob
    refine tri.mono subset_rfl Ob ?_
    rintro w w' (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · refine Or.inl ⟨a1, finj ?_⟩
      rw [fh]; exact a2
    · exact Or.inr ⟨a1, finj a2⟩

end Scottish110
