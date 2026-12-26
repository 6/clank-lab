import Hurwitz.Growth

/-! From a factorization to a line: `f ∘ F` is affine. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- The direction of the lines. -/
def b : Fin S.n → ℂ := S.f S.v

lemma v_ne : S.v ≠ 0 := by
  intro h
  have := S.wt 0 0
  have h0 : (fun i => (0 : ℂ) ^ S.d i * (0 : Fin S.n → ℂ) i) = 0 := by funext i; simp
  rw [h0, zero_pow (Nat.mul_pos S.npos S.hpos).ne', zero_mul] at this
  exact S.reg (by rw [h, S.f_zero, this])

lemma pow_zeta_ne {k : ℕ} (hk : 0 < k) (hkh : k < S.h) :
    exp (2 * Real.pi * I / S.h) ^ k ≠ 1 := by
  have := (Complex.isPrimitiveRoot_exp S.h S.hpos.ne').pow_ne_one_of_pos_of_lt hk.ne' hkh
  exact this

lemma b_zero {i : Fin S.n} (hi : S.d i < S.h) : S.b i = 0 := by
  have h1 : S.f (S.c S.v) i = S.f S.v i := by rw [S.inv _ S.hc]
  rw [S.hcv, S.hom] at h1
  by_contra h
  change ¬ S.f S.v i = 0 at h
  have : exp (2 * Real.pi * I / S.h) ^ S.d i = 1 := mul_right_cancel₀ h (by rw [h1, one_mul])
  exact S.pow_zeta_ne (by have := S.two_le i; omega) hi this

/-- Size of `f`. -/
lemma f_upper : ∃ C, 0 ≤ C ∧ ∀ x i, ‖S.f x i‖ ≤ C * ‖x‖ ^ S.d i := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn
    S.f_cont.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun x i => ?_⟩
  by_cases hx : x = 0
  · rw [hx, S.f_zero, norm_zero, zero_pow (by have := S.two_le i; omega)]; simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set w := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hw
    have hws : ‖w‖ = 1 := by
      rw [hw, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hxw : x = ((‖x‖ : ℝ) : ℂ) • w := by
      rw [hw, smul_smul, ← ofReal_mul, mul_inv_cancel₀ hn.ne', ofReal_one, one_smul]
    have h1 : S.f x i = ((‖x‖ : ℝ) : ℂ) ^ S.d i * S.f w i := by
      conv_lhs => rw [hxw]
      exact S.hom _ _ _
    rw [h1, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    gcongr
    exact (norm_le_pi_norm (S.f w) i).trans (hC w (by simp [hws]))

/-- A sequence of partial products of a factorization of `c`. -/
structure Fact (Q : Partial V) : Prop where
  hn : Q.n = S.n
  mem : ∀ l, Q.G l ∈ S.W
  last : Q.G Q.n = S.c
  ne : ∀ l < Q.n, Q.G l ≠ Q.G (l + 1)
  refl : ∀ l < Q.n, ∃ e : V, ∀ x, Q.G (l + 1) x - Q.G l x ∈ Submodule.span ℂ {e}

lemma powb_pow (s : ℂ) (z : ℂ) (k : ℕ) : powb s z ^ k = exp (k * s * logb z) := by
  rw [powb, ← exp_nat_mul]; ring_nf

lemma powb_neg_mul (s : ℂ) (z : ℂ) : powb (-s) z * powb s z = 1 := by
  rw [powb, powb, ← exp_add]; ring_nf; exact exp_zero

lemma exists_sep (P : Finset ℝ) (p : ℝ) : ∃ r, 0 < r ∧ ∀ p' ∈ P, (p' : ℂ) ∈ ball (p : ℂ) r → p' = p := by
  have h1 : ∀ᶠ x in 𝓝 p, x ∉ (P.erase p : Finset ℝ) :=
    (P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r, hr, fun p' hp' h => ?_⟩
  by_contra hne
  refine h2 (y := p') ?_ (by simp [hp', hne])
  rwa [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real] at h

variable {S}

lemma f_tw {Q : Partial V} (hQ : S.Fact Q) (q : ℂ) (F : ℂ → V) (z : ℂ) :
    S.f (tw Q.jd q F z) = S.f (F z) := by
  unfold tw; split_ifs
  · exact S.inv _ (S.W.inv_mem (hQ.mem _)) _
  · rfl

/-- **From a factorization to a line.** -/
theorem realize {Q : Partial V} (hQ : S.Fact Q) :
    ∃ (a : Fin S.n → ℂ) (F : ℂ → V),
      (∀ q : ℂ, (∀ p ∈ Q.jd.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good Q.jd q r ∧
        ContinuousOn (tw Q.jd q F) (ball q r)) ∧
      (∀ z : ℂ, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → S.f (F z) = a + z • S.b) ∧
      Tendsto (fun t : ℝ => powb (-(1 / S.h : ℝ) : ℝ) (t * I) • F (t * I)) atTop (𝓝 S.v) := by
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hh2 : (2 : ℝ) ≤ S.h := by
    exact_mod_cast (S.two_le ⟨0, S.npos⟩).trans (S.d_le ⟨0, S.npos⟩)
  set s : ℝ := 1 / S.h with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hh]; linarith
  have hvs : Q.G Q.n ((s : ℂ) • S.v) = exp (2 * Real.pi * I * (s - 1 : ℝ)) • (s : ℂ) • S.v := by
    rw [hQ.last, map_smul, S.hcv, smul_comm]
    congr 1
    have : 2 * Real.pi * I * ((s - 1 : ℝ) : ℂ) = 2 * Real.pi * I / S.h - 2 * Real.pi * I := by
      rw [hs]; push_cast; ring
    rw [this, exp_sub, exp_two_pi_mul_I, div_one]
  obtain ⟨F, y, hloc, hsmall, C, R, hC, hR, hbig⟩ :=
    exists_section Q (S.rank.trans hQ.hn.symm) hQ.refl hvs
  have hM : 0 < Q.jd.M := Q.jd.hM
  have hR0 : 0 < R := hM.trans hR
  have hder : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : ℂ, 0 < σ * z.im → HasDerivAt F (y z) z := by
    intro σ _ z hz
    have hz0 : z.im ≠ 0 := fun h => by rw [h, mul_zero] at hz; exact lt_irrefl _ hz
    obtain ⟨r, hr, -, h⟩ := hloc z fun p _ h0 => hz0 (by rw [h0]; simp)
    have := h z (mem_ball_self hr)
    rwa [tw_nonreal _ hz0, tw_nonreal _ hz0] at this
  obtain ⟨Cf, hCf, hf⟩ := S.f_upper
  -- the components of `f ∘ F`
  let E : Fin S.n → ℂ → ℂ := fun i z => S.f (F z) i
  have hEd : ∀ i, ∀ q : ℂ, (∀ p ∈ Q.jd.P, q ≠ (p : ℂ)) → DifferentiableAt ℂ (E i) q := by
    intro i q hq
    obtain ⟨r, hr, -, h⟩ := hloc q hq
    have h1 : E i = fun z => S.f (tw Q.jd q F z) i := by funext z; rw [f_tw hQ]
    rw [h1]
    have h2 := (h q (mem_ball_self hr)).differentiableAt
    exact (differentiableAt_pi.1 ((S.smooth.differentiable (by simp) _).comp q h2)) i
  -- nonreal points are dense
  have hdense : ∀ z : ℂ, ∃ᶠ w in 𝓝 z, w.im ≠ 0 := by
    intro z hcon
    have h1 : Tendsto (fun t : ℝ => z + t * I) (𝓝[≠] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + t * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually hcon
    have h3 : ∀ᶠ t : ℝ in 𝓝[≠] 0, z.im + t ≠ 0 := by
      by_cases hz : z.im = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hz] using ht
      · have : ∀ᶠ t : ℝ in 𝓝 0, z.im + t ≠ 0 := by
          refine (continuous_const.add continuous_id).continuousAt.eventually_ne ?_
          simpa using hz
        exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, h4, h5⟩ := (h2.and h3).exists
    exact h4 (by simpa using h5)
  -- extension of bounds to real points
  have hext : ∀ i (B : ℂ → ℝ) (U : Set ℂ), IsOpen U → ContinuousOn B U →
      (∀ z ∈ U, z.im ≠ 0 → ‖E i z‖ ≤ B z) → ∀ z ∈ U, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) →
      ‖E i z‖ ≤ B z := by
    intro i B U hU hB h z hz hzP
    by_contra hcon
    have h1 : ∀ᶠ w in 𝓝 z, B w < ‖E i w‖ :=
      (hB.continuousAt (hU.mem_nhds hz)).eventually_lt (hEd i z hzP).continuousAt.norm (not_le.1 hcon)
    obtain ⟨w, h2, h3, h4⟩ := ((hdense z).and_eventually (h1.and (hU.mem_nhds hz))).exists
    exact absurd (h w h4 h2) (not_le.2 h3)
  -- size near the points
  have hnear : ∀ i, ∀ p ∈ Q.jd.P, ∀ ε, 0 < ε → ∃ r, 0 < r ∧ ∀ z : ℂ, z ≠ p → ‖z - p‖ < r →
      ‖E i z‖ ≤ ε / ‖z - p‖ := by
    intro i p hp ε hε
    obtain ⟨ρ, hρ, hy⟩ := hsmall p hp 1 one_pos
    have hε' : 0 < ε / (Cf + 1) := by positivity
    obtain ⟨r₁, hr₁, h₁⟩ := growth_near (Or.inl rfl) (hder 1 (Or.inl rfl)) hρ hy (S.d i) hε'
    obtain ⟨r₂, hr₂, h₂⟩ := growth_near (Or.inr rfl) (hder (-1) (Or.inr rfl)) hρ hy (S.d i) hε'
    obtain ⟨r₃, hr₃, h₃⟩ := exists_sep Q.jd.P p
    refine ⟨min r₁ (min r₂ r₃), by positivity, fun z hz hzr => ?_⟩
    have hn : ∀ w : ℂ, w ≠ p → 0 < ‖w - p‖ := fun w hw => norm_pos_iff.2 (sub_ne_zero.2 hw)
    refine hext i (fun z => ε / ‖z - p‖) (ball (p : ℂ) (min r₁ (min r₂ r₃)) ∩ {(p : ℂ)}ᶜ)
      (isOpen_ball.inter isOpen_compl_singleton) ?_ ?_ z
      ⟨by rwa [mem_ball, dist_eq_norm], hz⟩ ?_
    · intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      have : ‖w - p‖ ≠ 0 := (hn w hw.2).ne'
      fun_prop (disch := assumption)
    · rintro w ⟨hw, hwp⟩ hwi
      rw [mem_ball, dist_eq_norm] at hw
      have hwn := hn w hwp
      have h4 : ‖F w‖ ^ S.d i * ‖w - p‖ ≤ ε / (Cf + 1) := by
        rcases lt_or_gt_of_ne hwi with h | h
        · exact h₂ w (by linarith) (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        · exact h₁ w (by linarith) (hw.trans_le (min_le_left _ _))
      rw [le_div_iff₀ hwn]
      calc ‖E i w‖ * ‖w - p‖ ≤ (Cf * ‖F w‖ ^ S.d i) * ‖w - p‖ := by gcongr; exact hf _ _
        _ = Cf * (‖F w‖ ^ S.d i * ‖w - p‖) := by ring
        _ ≤ (Cf + 1) * (ε / (Cf + 1)) := by gcongr; linarith
        _ = ε := by field_simp
    · rintro p' hp' rfl
      refine hz ?_
      rw [h₃ p' hp' (by
        rw [mem_ball, dist_eq_norm]
        exact hzr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
  -- size at infinity
  have hinf : ∀ i, ∃ C' R', ∀ z : ℂ, R' < ‖z‖ → (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) →
      ‖E i z‖ ≤ C' * ‖z‖ := by
    intro i
    obtain ⟨A₁, R₁, hA₁, hR₁, h₁⟩ :=
      growth_infty (Or.inl rfl) (hder 1 (Or.inl rfl)) hs0 hs1 hC hR0 hbig
    obtain ⟨A₂, R₂, hA₂, hR₂, h₂⟩ :=
      growth_infty (Or.inr rfl) (hder (-1) (Or.inr rfl)) hs0 hs1 hC hR0 hbig
    refine ⟨Cf * (A₁ + A₂) ^ S.d i, max R₁ R₂, fun z hz hzP => ?_⟩
    refine hext i (fun z => Cf * (A₁ + A₂) ^ S.d i * ‖z‖) {z | max R₁ R₂ < ‖z‖}
      (isOpen_lt continuous_const continuous_norm) (by fun_prop) ?_ z hz hzP
    intro w hw hwi
    have hw1 : R₁ < ‖w‖ := (le_max_left _ _).trans_lt hw
    have hw2 : R₂ < ‖w‖ := (le_max_right _ _).trans_lt hw
    have hw3 : 1 ≤ ‖w‖ := by linarith
    have h3 : ‖F w‖ ≤ (A₁ + A₂) * ‖w‖ ^ s := by
      have : 0 ≤ ‖w‖ ^ s := by positivity
      rcases lt_or_gt_of_ne hwi with h | h
      · refine (h₂ w (by linarith) hw2).trans ?_; gcongr; linarith
      · refine (h₁ w (by linarith) hw1).trans ?_; gcongr; linarith
    have h4 : (‖w‖ ^ s) ^ S.d i ≤ ‖w‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      calc _ ≤ ‖w‖ ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hw3 ?_
            rw [hs, one_div, inv_mul_le_iff₀ hh, mul_one]
            exact_mod_cast S.d_le i
        _ = _ := Real.rpow_one _
    calc ‖E i w‖ ≤ Cf * ‖F w‖ ^ S.d i := hf _ _
      _ ≤ Cf * ((A₁ + A₂) * ‖w‖ ^ s) ^ S.d i := by gcongr
      _ = Cf * (A₁ + A₂) ^ S.d i * (‖w‖ ^ s) ^ S.d i := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  -- the ray
  have hray : Tendsto (fun t : ℝ => powb (-s : ℝ) (t * I) • F (t * I)) atTop (𝓝 S.v) := by
    obtain ⟨A, hA, h⟩ := ray_bound (Or.inl rfl) (hder 1 (Or.inl rfl)) hC hR0 hbig
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => t ^ (-s) * (A + C * Real.log t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (-s)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have h2 : Tendsto (fun t : ℝ => Real.log t / t ^ s) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hs0).tendsto_div_nhds_zero
      have h3 := (h1.const_mul A).add (h2.const_mul C)
      simp only [mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.rpow_neg ht.le]; field_simp
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (R + 1)] with t ht
    have ht0 : 0 < t := by linarith
    have htn : ‖(t : ℂ) * I‖ = t := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have ht1 : (t : ℂ) * I ≠ 0 := norm_pos_iff.1 (by rw [htn]; exact ht0)
    have h1 := h t ht
    rw [ofReal_one, one_mul] at h1
    have h2 : powb (-s : ℝ) (t * I) • F (t * I) - S.v =
        powb (-s : ℝ) (t * I) • (F (t * I) - powb s (t * I) • S.v) := by
      rw [smul_sub, smul_smul, ofReal_neg, powb_neg_mul, one_smul]
    rw [h2, norm_smul, norm_powb _ ht1, htn]
    gcongr
  -- remove the singularities
  let P' : Set ℂ := (fun p : ℝ => (p : ℂ)) '' (Q.jd.P : Set ℝ)
  have hP' : ∀ z : ℂ, z ∉ P' ↔ ∀ p ∈ Q.jd.P, z ≠ (p : ℂ) := by
    intro z
    constructor
    · intro h p hp h0; exact h ⟨p, hp, h0.symm⟩
    · rintro h ⟨p, hp, h0⟩; exact h p hp h0.symm
  classical
  let Et : Fin S.n → ℂ → ℂ := fun i z => if z ∈ P' then limUnder (𝓝[≠] z) (E i) else E i z
  have hEt : ∀ i z, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → Et i z = E i z := by
    intro i z hz
    simp only [Et, (hP' z).2 hz, ite_false]
  have hfin : IsClosed P' := (Q.jd.P.finite_toSet.image _).isClosed
  have hEtd : ∀ i, Differentiable ℂ (Et i) := by
    intro i z
    by_cases hz : z ∈ P'
    · obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨r, hr, hsep⟩ := exists_sep Q.jd.P p
      have hoff : ∀ w ∈ ball (p : ℂ) r, w ≠ p → ∀ p' ∈ Q.jd.P, w ≠ (p' : ℂ) := by
        rintro w hw hwp p' hp' rfl
        exact hwp (by rw [hsep p' hp' hw])
      have hlo : (fun z => E i z - E i p) =o[𝓝[≠] (p : ℂ)] fun z => (z - p)⁻¹ := by
        refine Asymptotics.IsLittleO.sub ?_ (Asymptotics.isLittleO_const_left.2 (Or.inr ?_))
        · refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
          obtain ⟨ρ, hρ, h⟩ := hnear i p hp ε hε
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (ball_mem_nhds (p : ℂ) hρ)] with w hw hwb
          rw [mem_ball, dist_eq_norm] at hwb
          rw [norm_inv, ← div_eq_mul_inv]
          exact h w hw hwb
        · exact (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp (by
            have : Tendsto (fun z : ℂ => z - p) (𝓝[≠] (p : ℂ)) (𝓝[≠] ((p : ℂ) - p)) :=
              ((continuous_id.sub continuous_const).tendsto (p : ℂ)).inf
                (tendsto_principal_principal.2 fun z hz h0 => hz (by simpa [sub_eq_zero] using h0))
            simpa using this)
      have h1 := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds (p : ℂ) hr)
        (fun w hw => (hEd i w (hoff w hw.1 hw.2)).differentiableWithinAt) hlo
      refine (h1.differentiableAt (ball_mem_nhds _ hr)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (p : ℂ) hr] with w hw
      by_cases hwp : w = p
      · subst hwp
        rw [Function.update_self]
        simp only [Et, show (p : ℂ) ∈ P' from ⟨p, hp, rfl⟩, ite_true]
      · rw [Function.update_of_ne hwp, hEt i w (hoff w hw hwp)]
    · refine (hEd i z ((hP' z).1 hz)).congr_of_eventuallyEq ?_
      filter_upwards [hfin.isOpen_compl.mem_nhds hz] with w hw
      exact hEt i w ((hP' w).1 hw)
  have hoffM : ∀ z : ℂ, Q.jd.M < ‖z‖ → ∀ p ∈ Q.jd.P, z ≠ (p : ℂ) := by
    rintro z hz p hp rfl
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [Q.jd.hP p hp]
  have haff : ∀ i, ∃ β, ∀ z, Et i z = Et i 0 + z * β := by
    intro i
    obtain ⟨C', R', h⟩ := hinf i
    refine affine_of_linear_growth (hEtd i) (C := C') (R := max R' Q.jd.M) fun z hz => ?_
    have h1 := hoffM z ((le_max_right _ _).trans_lt hz)
    rw [hEt i z h1]
    exact h z ((le_max_left _ _).trans_lt hz) h1
  choose β hβ using haff
  -- the leading coefficient
  have hβb : ∀ i, β i = S.b i := by
    intro i
    have hev : ∀ᶠ t : ℝ in atTop, 0 < t ∧ Q.jd.M < t := by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop Q.jd.M] with t h1 h2
      exact ⟨h1, h2⟩
    have htn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * I‖ = t := fun t ht0 => by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hinv : Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_inv_atTop_zero.congr' ?_
      filter_upwards [hev] with t ht
      rw [norm_inv, htn t ht.1]
    have h1 : Tendsto (fun t : ℝ => E i (t * I) * ((t : ℂ) * I)⁻¹) atTop (𝓝 (β i)) := by
      have h2 := (hinv.const_mul (Et i 0)).add_const (β i)
      rw [mul_zero, zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hev] with t ht
      have ht1 : (t : ℂ) * I ≠ 0 := norm_pos_iff.1 (by rw [htn t ht.1]; exact ht.1)
      rw [← hEt i _ (hoffM _ (by rw [htn t ht.1]; exact ht.2)), hβ i (t * I), add_mul,
        mul_comm _ (β i), mul_assoc, mul_inv_cancel₀ ht1, mul_one]
    have h3 : Tendsto (fun t : ℝ => powb (-s : ℝ) (t * I) ^ S.d i * E i (t * I)) atTop
        (𝓝 (S.b i)) := by
      have h4 := ((continuous_apply i).comp S.f_cont).tendsto S.v |>.comp hray
      refine h4.congr fun t => ?_
      exact S.hom _ _ _
    have h5 : Tendsto (fun t : ℝ => powb s (t * I) ^ S.d i * ((t : ℂ) * I)⁻¹) atTop
        (𝓝 (if S.d i = S.h then 1 else 0)) := by
      split_ifs with hd
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with t ht
        have ht1 : (t : ℂ) * I ≠ 0 := norm_pos_iff.1 (by rw [htn t ht.1]; exact ht.1)
        have : (S.d i : ℂ) * s = 1 := by
          rw [hd, hs]; push_cast; rw [mul_one_div, div_self]; exact_mod_cast S.hpos.ne'
        rw [powb_pow, this, one_mul, exp_logb ht1, mul_inv_cancel₀ ht1]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlt : S.d i < S.h := lt_of_le_of_ne (S.d_le i) hd
        have hneg : 0 < 1 - s * S.d i := by
          rw [hs, one_div, sub_pos, inv_mul_lt_iff₀ hh, mul_one]; exact_mod_cast hlt
        refine (tendsto_rpow_neg_atTop hneg).congr' ?_
        filter_upwards [hev] with t ht
        have ht1 : (t : ℂ) * I ≠ 0 := norm_pos_iff.1 (by rw [htn t ht.1]; exact ht.1)
        rw [norm_mul, norm_pow, norm_powb _ ht1, norm_inv, htn t ht.1, ← Real.rpow_natCast,
          ← Real.rpow_mul ht.1.le, ← Real.rpow_neg_one, ← Real.rpow_add ht.1]
        congr 1; ring
    have h6 := h3.mul h5
    have h7 : S.b i * (if S.d i = S.h then 1 else 0) = S.b i := by
      split_ifs with hd
      · rw [mul_one]
      · rw [mul_zero, S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]
    rw [h7] at h6
    refine tendsto_nhds_unique h1 (h6.congr fun t => ?_)
    have h8 : powb (-s : ℝ) (t * I) ^ S.d i * powb s (t * I) ^ S.d i = 1 := by
      rw [← mul_pow, ofReal_neg, powb_neg_mul, one_pow]
    calc _ = (powb (-s : ℝ) (t * I) ^ S.d i * powb s (t * I) ^ S.d i) *
          (E i (t * I) * ((t : ℂ) * I)⁻¹) := by ring
      _ = _ := by rw [h8, one_mul]
  refine ⟨fun i => Et i 0, F, fun q hq => ?_, fun z hz => ?_, hray⟩
  · obtain ⟨r, hr, hg, h⟩ := hloc q hq
    exact ⟨r, hr, hg, fun z hz => (h z hz).continuousAt.continuousWithinAt⟩
  · funext i
    have := hβ i z
    rw [hEt i z hz, hβb] at this
    exact this

end Inv

end CaseFree
