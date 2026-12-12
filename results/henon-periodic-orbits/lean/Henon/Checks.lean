import Henon.Basic

/-!
# Checks of the definitions: sinks, the derivative of `H^p`, and the hypotheses at `N = 1`
-/

namespace Henon

open Matrix Polynomial

theorem sink_iff' (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) :
    IsSink M ↔ |M.trace| < 1 + M.det := by
  have hroot : ∀ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
    intro z
    rw [charpoly_fin_two]
    simp [Polynomial.IsRoot.def]
  have hd := abs_lt.mp hdet
  unfold IsSink
  simp only [hroot]
  generalize M.trace = t at hd ⊢
  generalize M.det = d at hd ⊢
  constructor
  · intro hs
    by_contra hc
    have hc' : 1 + d ≤ |t| := le_of_not_gt hc
    have hdisc : 0 ≤ t ^ 2 - 4 * d := by
      have h2 := pow_le_pow_left₀ (by linarith) hc' 2
      rw [sq_abs] at h2
      nlinarith [sq_nonneg (1 - d)]
    obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = t ^ 2 - 4 * d :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hdisc⟩
    obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 ≤ |r| ∧ r ^ 2 - t * r + d = 0 := by
      rcases le_or_gt 0 t with ht | ht
      · refine ⟨(t + s) / 2, ?_, by linear_combination (1 / 4) * hs2⟩
        rw [abs_of_nonneg ht] at hc'
        rw [le_abs]; left
        by_contra h
        have h' : s < 2 - t := by linarith [lt_of_not_ge h]
        nlinarith [mul_self_lt_mul_self hs0 h']
      · refine ⟨(t - s) / 2, ?_, by linear_combination (1 / 4) * hs2⟩
        rw [abs_of_neg ht] at hc'
        rw [le_abs]; right
        by_contra h
        have h' : s < 2 + t := by linarith [lt_of_not_ge h]
        nlinarith [mul_self_lt_mul_self hs0 h']
    have hz : ((r : ℂ)) ^ 2 - (t : ℂ) * (r : ℂ) + (d : ℂ) = 0 := by
      have : ((r ^ 2 - t * r + d : ℝ) : ℂ) = 0 := by rw [hr]; simp
      push_cast at this
      exact this
    have := hs (r : ℂ) hz
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · intro h z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [pow_two] at hre him
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have ht := abs_lt.mp h
    have key : ‖z‖ ^ 2 < 1 := by
      rw [hnorm]
      rcases eq_or_ne z.im 0 with hv | hv
      · rw [hv] at hre ⊢
        generalize z.re = u at hre ⊢
        by_contra hc
        have hc' : 1 ≤ u ^ 2 + 0 ^ 2 := le_of_not_gt hc
        have hu : 1 ≤ u ∨ u ≤ -1 := by
          rcases le_or_gt 0 u with h0 | h0
          · left; nlinarith
          · right; nlinarith
        rcases hu with hu | hu
        · rcases le_or_gt (t - u) 1 with hw | hw
          · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hw)]
          · nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : (0 : ℝ) ≤ t - u)]
        · rcases le_or_gt (-1) (t - u) with hw | hw
          · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - u)
              (by linarith : (0 : ℝ) ≤ 1 + (t - u))]
          · nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ -u)
              (by linarith : (0 : ℝ) ≤ -(t - u))]
      · have h2 : z.im * (2 * z.re - t) = 0 := by linear_combination him
        have h2u := (mul_eq_zero.mp h2).resolve_left hv
        have : z.re ^ 2 + z.im ^ 2 = d := by
          linear_combination (-1) * hre + z.re * h2u
        linarith
    have := abs_lt_of_sq_lt_sq (a := ‖z‖) (b := (1 : ℝ)) (by rw [one_pow]; exact key) zero_le_one
    rwa [abs_norm] at this

theorem H_hasFDerivAt (a b : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (H a b)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (J a b w))) w := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1 * y.1)
      (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (hasFDerivAt_fst (p := w)).mul hasFDerivAt_fst
  have h := (((h1.const_mul a).const_sub 1).add (hasFDerivAt_snd (p := w))).prodMk
    ((hasFDerivAt_fst (p := w)).const_mul b)
  have hH : H a b = fun y : ℝ × ℝ => (1 - a * (y.1 * y.1) + y.2, b * y.1) := by
    funext y; simp [H, sq]
  rw [hH]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [LinearMap.coe_toContinuousLinearMap', J, Matrix.toLin_finTwoProd_apply]
  refine Prod.ext ?_ ?_ <;> (simp; try ring)

theorem DHpow_hasFDerivAt' (a b : ℝ) (p : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt ((H a b)^[p])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
          (DHpow a b p z))) z := by
  induction p with
  | zero =>
    refine (hasFDerivAt_id z).congr_fderiv ?_
    ext v <;> simp [DHpow]
  | succ p ih =>
    rw [Function.iterate_succ']
    refine ((H_hasFDerivAt a b ((H a b)^[p] z)).comp z ih).congr_fderiv ?_
    show _ = LinearMap.toContinuousLinearMap (Matrix.toLin _ _
      (J a b ((H a b)^[p] z) * DHpow a b p z))
    rw [Matrix.toLin_mul (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)]
    rfl

theorem inputs_can_hold' :
    Inputs (7 / 5) (3 / 10) 8 (3 / 2) (1 / 10000000) (3 / 2) 1 ∅ Set.univ (fun _ => ∅) := by
  refine ⟨⟨by norm_num, by norm_num, fun z _ _ => Or.inr (Or.inl (Set.mem_univ z)),
    fun _ _ _ _ h => Set.notMem_empty _ h,
    fun ℓ _ x _ _ i h => (Set.notMem_empty _ h).elim⟩, ?_⟩
  intro p hp hp1 x hx hper _
  obtain rfl : p = 1 := by omega
  have h1 := hper 0
  have h2 := hper (-1)
  have h0 := hx 0
  norm_num at h1 h2 h0
  have htr : (Pi (7 / 5) (3 / 10) x 0 1).trace = -2 * (7 / 5) * x 0 := by
    show (D (7 / 5) (3 / 10) x (0 + ((0 : ℕ) : ℤ)) * 1).trace = _
    rw [Matrix.mul_one, Matrix.trace_fin_two]
    simp [D]
  rw [htr]
  have hc : 1 / 4 < |x 0| := by
    by_contra hc
    have hc' := abs_le.mp (le_of_not_gt hc)
    nlinarith
  have h14 : |(-2 : ℝ) * (7 / 5)| = 14 / 5 := by norm_num [abs_of_neg]
  calc (1 : ℝ) + (-(3 / 10 : ℝ)) ^ 1 = 7 / 10 := by norm_num
    _ < 14 / 5 * |x 0| := by linarith
    _ = |-2 * (7 / 5) * x 0| := by rw [abs_mul, h14]

end Henon
