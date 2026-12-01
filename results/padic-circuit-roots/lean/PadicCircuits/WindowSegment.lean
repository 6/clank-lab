import PadicCircuits.DerivativeGauss
import PadicCircuits.WindowCount

/-! The window count for actual circuit products on a run of integral depths.

On integral depths `lo, …, hi` where the actual rational logarithmic derivative
has affine Gauss valuation `q t + c`, the roots at interior depths `lo < t < hi`
occupy at most `2 * chainCount p (log_p (2m)) 1 + 2` depths. The earlier
per-segment bound was `2 * (log_p (2m) + 1) + 2`. -/

noncomputable section
open scoped NNReal
open LocalFewnomial.Gauss

namespace LocalFewnomial

variable {p m : ℕ} [Fact p.Prime]

/-- Every weighted derivative coefficient is bounded by the Gauss norm of the
actual rational logarithmic derivative. -/
theorem derivative_coeff_le (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (w : ℚ_[p]) (hw : w ≠ 0)
    (hsmall : ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) (j : Bool × ℕ) :
    ‖rawMoment (annularIncrements v w) e j‖₊ ≤
      ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) := by
  let x := annularIncrements v w
  let x' := annularIncrements (fun i ↦ -v i) w
  let e' := oppositeWeight e
  have hneg : x' = fun i ↦ -x i := by funext i; exact neg_mul _ _
  have hraw (k : Bool × ℕ) : ‖rawMoment x' e' k‖ = ‖rawMoment x e k‖ := by
    rw [rawMoment_eq, rawMoment_eq, norm_mul, norm_mul, hneg, opposite_moment_norm]
  have hsmall' (i) : ‖x' i‖ ≤ ‖(p : ℚ_[p])‖ := by simpa only [hneg, norm_neg] using hsmall i
  by_cases hz : rawMoment x e j = 0
  · change ‖rawMoment x e j‖₊ ≤ _
    rw [hz, nnnorm_zero]
    positivity
  let A : ℝ≥0 := ∑ k ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range m, ‖rawMoment x' e' k‖₊
  have hAll (k : Bool × ℕ) : ‖rawMoment x' e' k‖₊ ≤ A := by
    have := rawMoment_le_initial x' e' hsmall' (A : ℝ) A.coe_nonneg (fun k hk => by
      have hmem : k ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range m :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk⟩
      have := Finset.single_le_sum (f := fun k => ‖rawMoment x' e' k‖₊)
        (fun _ _ => by positivity) hmem
      exact_mod_cast this) k
    exact_mod_cast this
  have hpos : 0 < ‖rawMoment x' e' j‖₊ := by
    have : 0 < ‖rawMoment x e j‖ := norm_pos_iff.mpr hz
    rw [← hraw] at this
    exact_mod_cast this
  have hb := (fraction_bounds (fun i ↦ -v i) e' w hw ‖(p : ℚ_[p])‖₊ Padic.norm_p_lt_one
    hsmall' A hAll j hpos).1
  rw [← derivative_eq_fraction] at hb
  have hn : ‖rawMoment x e j‖₊ = ‖rawMoment x' e' j‖₊ := by
    ext
    exact (hraw j).symm
  change ‖rawMoment x e j‖₊ ≤ _
  rw [hn]
  exact hb

/-- The signed moment with a given nonzero integer index. -/
def unsign (k : ℤ) : Bool × ℕ :=
  if 0 < k then (true, (k - 1).toNat) else (false, (-k - 1).toNat)

theorem unsign_signedDegree (j : Bool × ℕ) : unsign (signedDegree j) = j := by
  rcases j with ⟨b, k⟩
  cases b <;> simp [unsign, signedDegree] <;> omega

theorem signedDegree_natAbs (j : Bool × ℕ) : (signedDegree j).natAbs = j.2 + 1 := by
  rcases j with ⟨b, k⟩
  cases b <;> simp [signedDegree] <;> omega

/-- On a run of integral depths with affine derivative valuation, interior root
depths number at most `2 * chainCount p (log_p (2m)) 1 + 2`. -/
theorem derivative_run_depth_card (hp : 2 < p) (v : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty) (C : ℚ_[p])
    (lo hi q c : ℤ)
    (hsmall : ∀ w : ℚ_[p], w ≠ 0 → lo ≤ w.valuation → w.valuation ≤ hi →
      ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖)
    (haffine : ∀ (w : ℚ_[p]) (hw : w ≠ 0), lo ≤ w.valuation → w.valuation ≤ hi →
      (ratVal ‖w‖ (norm_pos_iff.mpr hw) (annularLogDerivative v e) : ℝ) =
        (p : ℝ) ^ (-(q * w.valuation + c)))
    (s : Finset ℤ) (hs : ∀ t ∈ s, lo < t ∧ t < hi)
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 2 := by
  classical
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let pt (t : ℤ) : ℚ_[p] := (p : ℚ_[p]) ^ t
  have hpt (t : ℤ) : pt t ≠ 0 := zpow_ne_zero _ hp0
  have hptv (t : ℤ) : (pt t).valuation = t := by
    simp only [pt, Padic.valuation_zpow, Padic.valuation_p, mul_one]
  let Φ (t : ℤ) : ℤ := q * t + c
  let h := segmentHeight v e hne
  -- the derivative lies below every derivative coefficient line
  have hderiv (t : ℤ) (hlo : lo ≤ t) (hhi : t ≤ hi) (j : Bool × ℕ) (hj : j ∈ activeMoments v e) :
      Φ t ≤ momentLine v e j t + padicValNat p (j.2 + 1) := by
    have hj0 := ((mem_active v e j).mp hj).2
    have hw := hpt t
    have hsm := hsmall (pt t) hw (by rw [hptv]; exact hlo) (by rw [hptv]; exact hhi)
    have hb := derivative_coeff_le v e (pt t) hw hsm j
    have hb' : ‖rawMoment (annularIncrements v (pt t)) e j‖ ≤ (p : ℝ) ^ (-Φ t) := by
      have := haffine (pt t) hw (by rw [hptv]; exact hlo) (by rw [hptv]; exact hhi)
      rw [hptv] at this
      rw [← this]
      exact_mod_cast hb
    have hx0 : sideMoment (annularIncrements v (pt t)) e j ≠ 0 := by
      rw [sideMoment_annular]
      exact mul_ne_zero hj0 (zpow_ne_zero _ hw)
    have hk0 : ((j.2 + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hval : (rawMoment (annularIncrements v (pt t)) e j).valuation =
        momentLine v e j t + padicValNat p (j.2 + 1) := by
      rw [rawMoment_eq, Padic.valuation_mul hx0 hk0, annular_valuation v e hw hj0, hptv,
        Padic.valuation_natCast]
    have hraw0 : rawMoment (annularIncrements v (pt t)) e j ≠ 0 := by
      rw [rawMoment_eq]; exact mul_ne_zero hx0 hk0
    rw [Padic.norm_eq_zpow_neg_valuation hraw0, hval, zpow_le_zpow_iff_right₀ hpR] at hb'
    omega
  -- the derivative lies above the primitive height
  have hband (t : ℤ) (hlo : lo ≤ t) (hhi : t ≤ hi) : h t ≤ Φ t := by
    have hw := hpt t
    have hsm := hsmall (pt t) hw (by rw [hptv]; exact hlo) (by rw [hptv]; exact hhi)
    have hu := (annularLogDerivative_height_band v e hne (pt t) hw hsm).2
    have := haffine (pt t) hw (by rw [hptv]; exact hlo) (by rw [hptv]; exact hhi)
    rw [this, hptv, zpow_le_zpow_iff_right₀ hpR] at hu
    show segmentHeight v e hne t ≤ q * t + c
    omega
  let K := (activeMoments v e).image signedDegree
  let c' (k : ℤ) : ℤ := (sideMoment v e (unsign k)).valuation
  have hline (j : Bool × ℕ) (t : ℤ) :
      c' (signedDegree j) + signedDegree j * t = momentLine v e j t := by
    simp only [c', unsign_signedDegree, momentLine]
    ring
  have hmin (t : ℤ) (j : Bool × ℕ) (hj : momentLine v e j t = h t) :
      ∀ k ∈ K, c' (signedDegree j) + signedDegree j * t ≤ c' k + k * t := by
    intro k hk
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hk
    rw [hline, hline, hj]
    exact height_le_line v e hne hj' t
  let η := (C - 1).valuation
  let T := s.filter fun t => h t ≠ η
  let ties := s.filter fun t => h t = η
  have hTcard : T.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 := by
    apply Window.interior_corner_card p (2 * m) K _ c' Φ lo hi q
    · intro t hlo hhi k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have := hderiv t hlo hhi j hj
      have hv : (padicValInt p (signedDegree j) : ℤ) = padicValNat p (j.2 + 1) := by
        rw [padicValInt, signedDegree_natAbs]
      have hl := hline j t
      rw [hv]
      omega
    · intro t _ _
      simp only [Φ]
      ring
    · intro t hlo hhi
      obtain ⟨j, hj, hjt⟩ := height_attained v e hne t
      exact ⟨signedDegree j, Finset.mem_image_of_mem _ hj, by
        rw [hline, hjt]; exact hband t hlo hhi⟩
    · intro t ht
      obtain ⟨hts, hdiff⟩ := Finset.mem_filter.mp ht
      obtain ⟨hlo, hhi⟩ := hs t hts
      obtain ⟨w, hw, hwt, hroot⟩ := hroots t hts
      have hsm := hsmall w hw (by rw [hwt]; exact hlo.le) (by rw [hwt]; exact hhi.le)
      obtain ⟨j, hj, k, hk, hjk, hjl, hkl⟩ :=
        two_lines_of_root hp v e hne C w hw hsm hroot (by rw [hwt]; exact hdiff)
      rw [hwt] at hjl hkl
      have hne' : signedDegree j ≠ signedDegree k := fun he => hjk (signedDegree_injective he)
      refine ⟨hlo, hhi, ?_⟩
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact ⟨_, Finset.mem_image_of_mem _ hj, _, Finset.mem_image_of_mem _ hk, hlt,
          hmin t j hjl, hmin t k hkl⟩
      · exact ⟨_, Finset.mem_image_of_mem _ hk, _, Finset.mem_image_of_mem _ hj, hlt,
          hmin t k hkl, hmin t j hjl⟩
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hj2 := ((mem_active v e j).mp hj).1
      have habs := signedDegree_natAbs j
      refine ⟨Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩, ?_⟩
      intro h0
      rw [h0] at habs
      simp at habs
  have hties : ties.card ≤ 2 := by
    apply integer_support_contact_card
    intro t ht
    obtain ⟨hts, hη⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, hj, hjt⟩ := height_attained v e hne t
    refine ⟨signedDegree j, (sideMoment v e j).valuation - η, ?_, ?_, ?_⟩
    · intro h0
      have := signedDegree_natAbs j
      rw [h0] at this
      simp at this
    · have : momentLine v e j t = η := hjt.trans hη
      simp only [momentLine] at this
      omega
    · intro x hx
      obtain ⟨-, hxη⟩ := Finset.mem_filter.mp hx
      have := height_le_line v e hne hj x
      have hxη' : h x = η := hxη
      simp only [momentLine] at this
      change segmentHeight v e hne x = η at hxη'
      omega
  have htotal := Finset.card_filter_add_card_filter_not (s := s) (p := fun t => h t = η)
  change ties.card + T.card = s.card at htotal
  omega

end LocalFewnomial
