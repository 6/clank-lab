import Hurwitz.Model

/-! Primitives of a holomorphic section on the two half-planes, and the constants
that appear when they are compared across the axis. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

/-- Two primitives on a preconnected open set differ by a constant. -/
lemma prim_eq {S : Set ℂ} (hS : IsOpen S) (hc : IsPreconnected S) {f g y : ℂ → V}
    (hf : ∀ z ∈ S, HasDerivAt f (y z) z) (hg : ∀ z ∈ S, HasDerivAt g (y z) z) {a : ℂ}
    (ha : a ∈ S) : ∀ z ∈ S, f z - g z = f a - g a := by
  intro z hz
  have h : ∀ w ∈ S, HasDerivAt (fun w => f w - g w) 0 w := fun w hw =>
    ((hf w hw).sub (hg w hw)).congr_deriv (sub_self _)
  exact hS.is_const_of_deriv_eq_zero hc (fun w hw => (h w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (h w hw).deriv) hz ha

lemma upper_primitive {y : ℂ → V} (hy : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ y z) :
    ∃ F : ℂ → V, ∀ z : ℂ, 0 < z.im → HasDerivAt F (y z) z := by
  let B : ℕ → Set ℂ := fun k => ball (((k : ℝ) + 1 : ℝ) * I) (k + 1)
  have hB : ∀ k z, z ∈ B k ↔ z.re ^ 2 + z.im ^ 2 < 2 * (k + 1) * z.im := by
    intro k z
    have hk : (0 : ℝ) < k + 1 := by positivity
    simp only [B, mem_ball, dist_eq_norm]
    rw [← sq_lt_sq₀ (norm_nonneg _) hk.le, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    constructor <;> intro h <;> nlinarith
  have hpos : ∀ k z, z ∈ B k → 0 < z.im := by
    intro k z hz
    have h1 := (hB k z).1 hz
    have hk : (0 : ℝ) < 2 * (k + 1) := by positivity
    by_contra h2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 h2), sq_nonneg z.re, sq_nonneg z.im]
  have hmono : ∀ {j k}, j ≤ k → B j ⊆ B k := by
    intro j k hjk z hz
    have h1 := (hB j z).1 hz
    have h2 : (j : ℝ) ≤ k := by exact_mod_cast hjk
    refine (hB k z).2 (h1.trans_le ?_)
    nlinarith [mul_le_mul_of_nonneg_right h2 (hpos j z hz).le]
  have hI : ∀ k, I ∈ B k := fun k => (hB k I).2 (by
    simp only [I_re, I_im]; have : (0 : ℝ) ≤ k := by positivity
    linarith)
  have hF : ∀ k, ∃ F : ℂ → V, F I = 0 ∧ ∀ z ∈ B k, HasDerivAt F (y z) z := fun k =>
    (DifferentiableOn.isExactOn_ball (f := y) (c := ((k : ℝ) + 1 : ℝ) * I) (r := k + 1)
      fun z hz => (hy z (hpos k z hz)).differentiableWithinAt).with_val_at I 0
  choose F hF0 hF1 using hF
  have hagree : ∀ {j k}, j ≤ k → ∀ z ∈ B j, F k z = F j z := by
    intro j k hjk z hz
    have := prim_eq isOpen_ball (convex_ball _ _).isPreconnected
      (fun z hz => hF1 k z (hmono hjk hz)) (hF1 j) (hI j) z hz
    rwa [hF0, hF0, sub_zero, sub_eq_zero] at this
  have hex : ∀ z : ℂ, 0 < z.im → ∃ k, z ∈ B k := by
    intro z hz
    obtain ⟨k, hk⟩ := exists_nat_gt ((z.re ^ 2 + z.im ^ 2) / (2 * z.im))
    refine ⟨k, (hB k z).2 ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith
  classical
  refine ⟨fun z => if h : ∃ k, z ∈ B k then F (Nat.find h) z else 0, fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := hex z hz
  refine (hF1 k z hk).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hk] with w hw
  have h : ∃ k, w ∈ B k := ⟨k, hw⟩
  rw [dite_eq_left h]
  exact (hagree (Nat.find_min' h hw) w (Nat.find_spec h)).symm

lemma lower_primitive {y : ℂ → V} (hy : ∀ z : ℂ, z.im < 0 → DifferentiableAt ℂ y z) :
    ∃ F : ℂ → V, ∀ z : ℂ, z.im < 0 → HasDerivAt F (y z) z := by
  obtain ⟨F, hF⟩ := upper_primitive (y := fun z => y (-z)) fun z hz =>
    (hy (-z) (by simpa using hz)).comp z differentiable_neg.differentiableAt
  refine ⟨fun z => -F (-z), fun z hz => ?_⟩
  have h1 := hF (-z) (by simpa using hz)
  rw [neg_neg] at h1
  exact (h1.scomp z (hasDerivAt_neg z)).neg.congr_deriv (by simp)

/-- The convex halves of a disc centred on the axis. -/
lemma half_disc (x : ℝ) (r : ℝ) : IsOpen (ball (x : ℂ) r ∩ {z | 0 < z.im}) ∧
    IsPreconnected (ball (x : ℂ) r ∩ {z | 0 < z.im}) ∧ IsOpen (ball (x : ℂ) r ∩ {z | z.im < 0}) ∧
    IsPreconnected (ball (x : ℂ) r ∩ {z | z.im < 0}) :=
  ⟨isOpen_ball.inter (isOpen_lt continuous_const continuous_im),
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected,
    isOpen_ball.inter (isOpen_lt continuous_im continuous_const),
    ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected⟩

lemma up_mem (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (x : ℂ) + (r / 2 : ℝ) * I ∈ ball (x : ℂ) r ∩ {z | 0 < z.im} := by
  refine ⟨?_, by simp [hr]⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

lemma down_mem (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (x : ℂ) - (r / 2 : ℝ) * I ∈ ball (x : ℂ) r ∩ {z | z.im < 0} := by
  refine ⟨?_, by simp [hr]⟩
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, norm_I,
    mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

/-- The comparison of the primitives near a point `x` of the axis. -/
def Cross (D : JumpData V) (y Fp Fm : ℂ → V) (κ : V) (x : ℝ) : Prop :=
  ∃ r, 0 < r ∧ Good D x r ∧ ∃ Φ : ℂ → V, (∀ z ∈ ball (x : ℂ) r, HasDerivAt Φ (tw D x y z) z) ∧
    (∀ z ∈ ball (x : ℂ) r, 0 < z.im → Fp z = Φ z) ∧
    ∀ z ∈ ball (x : ℂ) r, z.im < 0 → Fm z = D.J x (Φ z) + κ

lemma exists_cross {y Fp Fm : ℂ → V} {x : ℝ} (hy : HoloAt D y x)
    (hp : ∀ z : ℂ, 0 < z.im → HasDerivAt Fp (y z) z)
    (hm : ∀ z : ℂ, z.im < 0 → HasDerivAt Fm (y z) z) : ∃ κ, Cross D y Fp Fm κ x := by
  obtain ⟨r, hr, hg, hd⟩ := hy
  obtain ⟨o1, c1, o2, c2⟩ := half_disc x r
  obtain ⟨Φ₀, hΦ₀⟩ := hd.isExactOn_ball
  have m1 := up_mem x hr
  have m2 := down_mem x hr
  set a := (x : ℂ) + (r / 2 : ℝ) * I
  set b := (x : ℂ) - (r / 2 : ℝ) * I
  let Φ : ℂ → V := fun z => Φ₀ z + (Fp a - Φ₀ a)
  have hΦ : ∀ z ∈ ball (x : ℂ) r, HasDerivAt Φ (tw D x y z) z := fun z hz =>
    (hΦ₀ z hz).add_const _
  refine ⟨Fm b - D.J x (Φ b), r, hr, hg, Φ, hΦ, fun z hz hi => ?_, fun z hz hi => ?_⟩
  · have := prim_eq o1 c1 (f := Fp) (g := Φ) (y := y) (fun z hz => hp z hz.2)
      (fun z hz => by simpa [tw_up D (le_of_lt hz.2)] using hΦ z hz.1) m1 z ⟨hz, hi⟩
    have h0 : Fp a - Φ a = 0 := by simp [Φ]
    rwa [h0, sub_eq_zero] at this
  · have := prim_eq o2 c2 (f := Fm) (g := fun z => D.J x (Φ z)) (y := y) (fun z hz => hm z hz.2)
      (fun z hz => by
        have h1 := (D.J x).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          z (hΦ z hz.1)
        have h2 : tw D x y z = (D.J x).symm (y z) := by rw [tw_down D (by simp) hz.2, ofReal_re]
        exact h1.congr_deriv (by rw [h2]; simp)) m2 z ⟨hz, hi⟩
    rw [← this]; abel

lemma Cross.eq {y Fp Fm : ℂ → V} {x : ℝ} {κ : V} (h : Cross D y Fp Fm κ x) :
    ∀ᶠ x' in 𝓝 x, ∀ κ', Cross D y Fp Fm κ' x' → κ' = κ := by
  obtain ⟨r, hr, hg, Φ, hΦ, hu, hl⟩ := h
  have h1 : ∀ᶠ x' : ℝ in 𝓝 x, (x' : ℂ) ∈ ball (x : ℂ) r :=
    continuous_ofReal.continuousAt.eventually (ball_mem_nhds (x : ℂ) hr)
  filter_upwards [h1] with x' hx' κ' h'
  obtain ⟨r', hr', hg', Φ', hΦ', hu', hl'⟩ := h'
  obtain ⟨-, -, hJ⟩ := hg x' hx'
  rw [ofReal_re] at hJ
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_ball.mem_nhds hx') (ball_mem_nhds (x' : ℂ) hr'))
  have htw : tw D x' y = tw D x y := by funext z; simp [tw, hJ]
  have m1 := up_mem x' hs
  have m2 := down_mem x' hs
  have h2 := prim_eq isOpen_ball (convex_ball _ _).isPreconnected (S := ball (x' : ℂ) s)
    (fun z hz => hΦ z (hsub hz).1) (fun z hz => by rw [← htw]; exact hΦ' z (hsub hz).2) m1.1 _ m2.1
  rw [← hu _ (hsub m1.1).1 m1.2, ← hu' _ (hsub m1.1).2 m1.2, sub_self, sub_eq_zero] at h2
  have h3 := hl _ (hsub m2.1).1 m2.2
  have h4 := hl' _ (hsub m2.1).2 m2.2
  rw [h3, hJ, h2] at h4
  exact (add_left_cancel h4).symm

/-- A functional that does not see the jump at `p` gives a removable singularity, so it takes the
same value on the constants on both sides. -/
lemma jump_const {y Fp Fm : ℂ → V} (hy : ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → HoloAt D y q)
    (hp : ∀ z : ℂ, 0 < z.im → HasDerivAt Fp (y z) z)
    (hm : ∀ z : ℂ, z.im < 0 → HasDerivAt Fm (y z) z) {p : ℝ}
    (hsmall : ∀ ε, 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ z : ℂ, z ≠ p → ‖z - p‖ < ρ → ‖y z‖ * ‖z - p‖ ≤ ε)
    {A : V ≃ₗᵢ[ℂ] V} {β : V →L[ℂ] ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) δ → x ≠ p → x ∉ D.P ∧ ∀ u, β (D.J x u) = β (A u))
    {x₁ x₂ : ℝ} (h₁ : (x₁ : ℂ) ∈ ball (p : ℂ) δ) (h₁' : x₁ ≠ p) (h₂ : (x₂ : ℂ) ∈ ball (p : ℂ) δ)
    (h₂' : x₂ ≠ p) {κ₁ κ₂ : V} (c₁ : Cross D y Fp Fm κ₁ x₁) (c₂ : Cross D y Fp Fm κ₂ x₂) :
    β κ₁ = β κ₂ := by
  let m : ℂ → ℂ := fun z => if z.im < 0 then β (y z) else β (A (y z))
  have hmtw : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) δ → x ≠ p → ∀ z, m z = β (A (tw D x y z)) := by
    intro x hx hxp z
    by_cases hz : z.im < 0
    · simp only [m, hz, ite_true]
      rw [tw_down D (by simp) hz, ofReal_re, ← (hP x hx hxp).2, LinearIsometryEquiv.apply_symm_apply]
    · simp only [m, hz, ite_false]
      rw [tw_up D (not_lt.1 hz)]
  have hbA : ∀ {g : ℂ → V} {g' : V} {z : ℂ}, HasDerivAt g g' z →
      HasDerivAt (fun z => β (A (g z))) (β (A g')) z := by
    intro g g' z h
    exact (β.comp A.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt z h
  have hmd : DifferentiableOn ℂ m (ball (p : ℂ) δ \ {(p : ℂ)}) := by
    rintro z ⟨hz, hzp⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hi : z.im = 0
    · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
      rw [hz'] at hz hzp ⊢
      have hzp' : z.re ≠ p := fun h => hzp (by rw [h]; rfl)
      have h1 : m = fun w => β (A (tw D (z.re : ℂ) y w)) := funext (hmtw _ hz hzp')
      obtain ⟨r, hr, -, hd⟩ := hy z.re fun p' hp' h0 => (hP _ hz hzp').1 (by
        rw [ofReal_inj.1 h0]; exact hp')
      rw [h1]
      exact (hbA ((hd.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt)).differentiableAt
    · obtain ⟨r, hr, -, hd⟩ := hy z fun p' _ h0 => hi (by rw [h0]; simp)
      have h2 := hd.differentiableAt (ball_mem_nhds _ hr)
      rw [tw_nonreal D hi] at h2
      rcases lt_or_gt_of_ne hi with h | h
      · refine (β.differentiableAt.comp z h2).congr_of_eventuallyEq ?_
        filter_upwards [im_neg_nhds h] with w hw; simp [m, hw]
      · refine (hbA h2.hasDerivAt).differentiableAt.congr_of_eventuallyEq ?_
        filter_upwards [im_pos_nhds h] with w hw; simp [m, not_lt.2 hw.le]
  have hmb : ∀ z, ‖m z‖ ≤ ‖β‖ * ‖y z‖ := by
    intro z
    simp only [m]; split_ifs
    · exact β.le_opNorm _
    · simpa using β.le_opNorm (A (y z))
  have hlo : (fun z => m z - m p) =o[𝓝[≠] (p : ℂ)] fun z => (z - p)⁻¹ := by
    have h1 : (fun z => m z) =o[𝓝[≠] (p : ℂ)] fun z => (z - p)⁻¹ := by
      refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
      obtain ⟨ρ, hρ, h⟩ := hsmall (ε / (‖β‖ + 1)) (by positivity)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (p : ℂ) hρ)]
        with z hz hzb
      rw [mem_ball, dist_eq_norm] at hzb
      have h2 := h z hz hzb
      have h3 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3]
      calc ‖m z‖ * ‖z - p‖ ≤ (‖β‖ * ‖y z‖) * ‖z - p‖ := by gcongr; exact hmb z
        _ = ‖β‖ * (‖y z‖ * ‖z - p‖) := by ring
        _ ≤ (‖β‖ + 1) * (ε / (‖β‖ + 1)) := by gcongr; linarith
        _ = ε := by field_simp
    refine h1.sub (Asymptotics.isLittleO_const_left.2 (Or.inr ?_))
    exact (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp (by
      have : Tendsto (fun z : ℂ => z - p) (𝓝[≠] (p : ℂ)) (𝓝[≠] ((p : ℂ) - p)) :=
        ((continuous_id.sub continuous_const).tendsto (p : ℂ)).inf
          (tendsto_principal_principal.2 fun z hz h0 => hz (by simpa [sub_eq_zero] using h0))
      simpa using this)
  obtain ⟨Ψ, hΨ⟩ := (differentiableOn_update_limUnder_of_isLittleO
    (ball_mem_nhds (p : ℂ) hδ) hmd hlo).isExactOn_ball
  have hΨ' : ∀ z ∈ ball (p : ℂ) δ, z ≠ p → HasDerivAt Ψ (m z) z := by
    intro z hz hzp
    have := hΨ z hz
    rwa [Function.update_of_ne hzp] at this
  obtain ⟨o1, d1, o2, d2⟩ := half_disc p δ
  have hside : ∃ e : ℂ, ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) δ → x ≠ p → ∀ κ, Cross D y Fp Fm κ x →
      β κ = e := by
    refine ⟨(Ψ (p + (δ / 2 : ℝ) * I) - β (A (Fp (p + (δ / 2 : ℝ) * I)))) -
      (Ψ (p - (δ / 2 : ℝ) * I) - β (Fm (p - (δ / 2 : ℝ) * I))), fun x hx hxp κ hκ => ?_⟩
    obtain ⟨r, hr, hg, Φ, hΦ, hu, hl⟩ := hκ
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (Filter.inter_mem (isOpen_ball.mem_nhds hx) (ball_mem_nhds (x : ℂ) hr))
      (isOpen_compl_singleton.mem_nhds (show (x : ℂ) ∈ ({(p : ℂ)}ᶜ : Set ℂ) from
        fun h => hxp (ofReal_inj.1 h))))
    have m1 := up_mem x hs
    have m2 := down_mem x hs
    have e1 := prim_eq isOpen_ball (convex_ball _ _).isPreconnected (S := ball (x : ℂ) s)
      (f := Ψ) (g := fun z => β (A (Φ z))) (y := m)
      (fun z hz => hΨ' z (hsub hz).1.1 (hsub hz).2)
      (fun z hz => by rw [hmtw x hx hxp]; exact hbA (hΦ z (hsub hz).1.2)) m1.1 _ m2.1
    have e2 := prim_eq o1 d1 (f := Ψ) (g := fun z => β (A (Fp z))) (y := m)
      (fun z hz => hΨ' z hz.1 fun h0 => by have := hz.2; simp [h0] at this)
      (fun z hz => by
        have : m z = β (A (y z)) := by simp [m, not_lt.2 (le_of_lt (show 0 < z.im from hz.2))]
        rw [this]; exact hbA (hp z hz.2)) (up_mem p hδ) _ ⟨(hsub m1.1).1.1, m1.2⟩
    have e3 := prim_eq o2 d2 (f := Ψ) (g := fun z => β (Fm z)) (y := m)
      (fun z hz => hΨ' z hz.1 fun h0 => by have := hz.2; simp [h0] at this)
      (fun z hz => by
        have : m z = β (y z) := by simp only [m, show z.im < 0 from hz.2, ite_true]
        rw [this]; exact β.hasFDerivAt.comp_hasDerivAt z (hm z hz.2))
        (down_mem p hδ) _ ⟨(hsub m2.1).1.1, m2.2⟩
    rw [← e2, ← e3, hu _ (hsub m1.1).1.2 m1.2, hl _ (hsub m2.1).1.2 m2.2, map_add,
      (hP x hx hxp).2, ← e1]
    ring
  obtain ⟨e, he⟩ := hside
  rw [he x₁ h₁ h₁' κ₁ c₁, he x₂ h₂ h₂' κ₂ c₂]

end CaseFree
