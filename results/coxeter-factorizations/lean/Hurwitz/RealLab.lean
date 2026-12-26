import Hurwitz.Ref

/-! The labels of the line obtained from a factorization are its partial products, and the points
used are roots of the discriminant on that line. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

namespace Inv

lemma off_axis {P : Finset ℝ} {z : ℂ} (h : z.im ≠ 0) : ∀ p ∈ P, z ≠ (p : ℂ) := by
  rintro p _ rfl; exact h (by simp)

/-- `F` is continuous off the axis. -/
lemma cont_off {D : JumpData V} {F : ℂ → V}
    (hc : ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good D q r ∧
        ContinuousOn (tw D q F) (ball q r)) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt F z := by
  obtain ⟨r, hr, -, h⟩ := hc z (off_axis hz)
  have := h.continuousAt (ball_mem_nhds z hr)
  rwa [tw_nonreal D hz] at this

lemma tw_cont {D : JumpData V} {F : ℂ → V}
    (hc : ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good D q r ∧
        ContinuousOn (tw D q F) (ball q r)) (x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousAt (tw D x F) z := by
  obtain ⟨e, he, -⟩ := tw_eventually (D := D) (x : ℂ) hz
  exact (e.continuous.continuousAt.comp (cont_off hc hz)).congr_of_eventuallyEq (he F)

/-- The points are roots. -/
theorem realize_roots {Q : Partial V} (hQ : S.Fact Q) {a : Fin S.n → ℂ} {F : ℂ → V}
    (hc : ∀ q : ℂ, (∀ p ∈ Q.jd.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good Q.jd q r ∧
        ContinuousOn (tw Q.jd q F) (ball q r))
    (hf : ∀ z : ℂ, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → S.f (F z) = S.pt a z) {l : ℕ} (hl : l < Q.n) :
    ¬ S.Reg (S.pt a l) := by
  intro hreg
  have hcont : Continuous fun z : ℂ => S.pt a z := by unfold pt; fun_prop
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 (S.isOpen_reg.preimage hcont) (l : ℂ) hreg
  set r := min r₀ 1 with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ z ∈ ball ((l : ℝ) : ℂ) r, S.Reg (S.pt a z) := fun z hz =>
    hball₀ (by
      rw [mem_ball] at hz ⊢
      have := hz.trans_le (min_le_left r₀ 1)
      simpa using this)
  -- labels near `l`
  have hx : ∀ x : ℝ, |x - l| < r → x ≠ l → x ∉ Q.jd.P ∧
      Q.jd.J x = if x < l then Q.G l else Q.G (l + 1) := by
    intro x hx hxl
    have hx' := abs_lt.1 (hx.trans_le (min_le_right _ _))
    constructor
    · intro hxP
      obtain ⟨k, -, rfl⟩ := Partial.mem_P.1 hxP
      have h4 : k < l + 1 := by exact_mod_cast (by linarith : (k : ℝ) < l + 1)
      have h5 : l < k + 1 := by exact_mod_cast (by linarith : (l : ℝ) < k + 1)
      exact hxl (by rw [show k = l by omega])
    · rw [Partial.J_eq]
      split_ifs with h
      · congr 1
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · subst h0; exact Nat.ceil_eq_zero.2 (by simpa using h.le)
        · refine (Nat.ceil_eq_iff h0.ne').2 ⟨?_, h.le⟩
          rw [Nat.cast_sub h0]; push_cast; linarith
      · congr 1
        have : (l : ℝ) < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxl)
        exact (Nat.ceil_eq_iff (by omega)).2 ⟨by simpa using this, by push_cast; linarith⟩
  -- the single-valued lift
  have m1 := up_mem l hr0
  have hfn : ∀ z : ℂ, z.im ≠ 0 → S.f (F z) = S.pt a z := fun z hz => hf z (off_axis hz)
  obtain ⟨o1, d1, o2, d2⟩ := half_disc (l : ℝ) r
  obtain ⟨L, hL, hL0, hLf⟩ := S.lift_exists isOpen_ball (convex_ball ((l : ℝ) : ℂ) r)
    hcont.continuousOn hball m1.1 (x₀ := F ((l : ℝ) + (r / 2 : ℝ) * I)) (hfn _ (ne_of_gt m1.2))
  have hup : ∀ z ∈ ball ((l : ℝ) : ℂ) r ∩ {z | 0 < z.im}, F z = L z :=
    S.lift_unique d1 (fun z hz => (cont_off hc (ne_of_gt hz.2)).continuousWithinAt)
      (hL.mono inter_subset_left) (fun z hz => by rw [hfn z (ne_of_gt hz.2)]; exact hball z hz.1)
      (fun z hz => by rw [hfn z (ne_of_gt hz.2), hLf z hz.1]) m1 hL0.symm
  -- crossing at a real point
  have hcross : ∀ x : ℝ, |x - l| < r → x ≠ l →
      ∀ z ∈ ball ((l : ℝ) : ℂ) r ∩ {z | z.im < 0}, F z = Q.jd.J x (L z) := by
    intro x hxr hxl
    obtain ⟨hxP, -⟩ := hx x hxr hxl
    have hxb : (x : ℂ) ∈ ball ((l : ℝ) : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real]; exact hxr
    obtain ⟨ρ, hρ, hg, hcx⟩ := hc x fun p hp h0 => hxP (by rw [ofReal_inj.1 h0]; exact hp)
    obtain ⟨σ, hσ, hsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (isOpen_ball.mem_nhds hxb) (ball_mem_nhds (x : ℂ) hρ))
    have n1 := up_mem x hσ
    have n2 := down_mem x hσ
    have hPf : ∀ z ∈ ball (x : ℂ) σ, S.f (tw Q.jd x F z) = S.pt a z := by
      intro z hz
      rw [f_tw hQ]
      refine hf z ?_
      rintro p hp rfl
      exact (hg p (hsub hz).2).1 hp
    have h1 := S.lift_unique (convex_ball (x : ℂ) σ).isPreconnected
      (hcx.mono fun z hz => (hsub hz).2) (hL.mono fun z hz => (hsub hz).1)
      (fun z hz => by rw [hPf z hz]; exact hball z (hsub hz).1)
      (fun z hz => by rw [hPf z hz, hLf z (hsub hz).1]) n1.1
      (by rw [tw_up _ (le_of_lt n1.2)]; exact hup _ ⟨(hsub n1.1).1, n1.2⟩) _ n2.1
    rw [tw_down _ (by simp) n2.2, ofReal_re, LinearIsometryEquiv.symm_apply_eq] at h1
    have hJ : Q.jd.J x ∈ S.W := hQ.mem _
    refine S.lift_unique d2 (fun z hz => (cont_off hc (ne_of_lt hz.2)).continuousWithinAt)
      ((Q.jd.J x).continuous.comp_continuousOn (hL.mono inter_subset_left))
      (fun z hz => by rw [hfn z (ne_of_lt hz.2)]; exact hball z hz.1)
      (fun z hz => by rw [hfn z (ne_of_lt hz.2), S.inv _ hJ, hLf z hz.1])
      ⟨(hsub n2.1).1, n2.2⟩ h1
  have m2 := down_mem l hr0
  have h1 := hcross (l - r / 2) (by rw [abs_lt]; constructor <;> linarith) (by linarith) _ m2
  have h2 := hcross (l + r / 2) (by rw [abs_lt]; constructor <;> linarith) (by linarith) _ m2
  rw [(hx _ (by rw [abs_lt]; constructor <;> linarith) (by linarith)).2,
    ite_eq_left (by linarith)] at h1
  rw [(hx _ (by rw [abs_lt]; constructor <;> linarith) (by linarith)).2,
    ite_eq_right (by linarith)] at h2
  refine hQ.ne l hl (S.free' (hQ.mem _) (hQ.mem _) (x := L _) ?_ (h1.symm.trans h2))
  rw [hLf _ m2.1]; exact hball _ m2.1

/-- The labels of the realized line. -/
theorem realize_label {Q : Partial V} (hQ : S.Fact Q) {a : Fin S.n → ℂ} {F : ℂ → V}
    (hc : ∀ q : ℂ, (∀ p ∈ Q.jd.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good Q.jd q r ∧
        ContinuousOn (tw Q.jd q F) (ball q r))
    (hf : ∀ z : ℂ, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → S.f (F z) = S.pt a z)
    (hlim : Tendsto (fun t : ℝ => powb (-(1 / S.h : ℝ) : ℝ) (t * I) • F (t * I)) atTop (𝓝 S.v))
    (hreg : ∀ z : ℂ, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → S.Reg (S.pt a z)) :
    ∃ Y₀, 0 < Y₀ ∧ ∀ Y, Y₀ < Y → ∀ x : ℝ, x ∉ Q.jd.P → S.Lab a Y x (Q.jd.J x) := by
  obtain ⟨R₀, hR₀, hrad⟩ := S.exists_radius ‖a‖
  set R := max R₀ Q.jd.M with hR
  have hR0 : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hoffM : ∀ z : ℂ, R < ‖z‖ → ∀ p ∈ Q.jd.P, z ≠ (p : ℂ) := by
    rintro z hz p hp rfl
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [Q.jd.hP p hp, le_max_right R₀ Q.jd.M]
  -- `F` agrees with the asymptotic lift on convex regions
  have hagree : ∀ C : Set ℂ, Convex ℝ C → (∀ z ∈ C, R < ‖z‖ ∧ z ∈ slit) →
      (∀ z ∈ C, ContinuousAt F z) → ∀ z₀ ∈ C, F z₀ = S.Lam (a, z₀) → ∀ z ∈ C, F z = S.Lam (a, z) := by
    intro C hC h1 h2 z₀ hz₀ h3
    have hz0 : ∀ z ∈ C, z ≠ 0 := fun z hz h0 => by
      have := (h1 z hz).1; rw [h0, norm_zero] at this; linarith
    have hr' : ∀ z ∈ C, R₀ < ‖z‖ := fun z hz => (le_max_left _ _).trans_lt (h1 z hz).1
    refine S.lift_unique hC.isPreconnected (e' := fun z => S.Lam (a, z))
      (fun z hz => (h2 z hz).continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
      (fun z hz => ?_) hz₀ h3
    · refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (g := S.Lam) (f := fun z : ℂ => (a, z))
        (S.Lam_continuousAt (h1 z hz).2 (hrad a z le_rfl (hr' z hz)).1) (by fun_prop)
    · rw [hf z (hoffM z (h1 z hz).1)]
      exact S.reg_pt (hz0 z hz) (hrad a z le_rfl (hr' z hz)).2
    · rw [hf z (hoffM z (h1 z hz).1), S.f_Lam (hz0 z hz) (hrad a z le_rfl (hr' z hz)).1]
  have habs : ∀ z : ℂ, |z.im| ≤ ‖z‖ ∧ |z.re| ≤ ‖z‖ := fun z => ⟨abs_im_le_norm z, abs_re_le_norm z⟩
  have hup : ∀ z : ℂ, R < z.im → F z = S.Lam (a, z) := by
    have hev := S.eq_Lam (a := a) (F := F) (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact hf _ (off_axis (by simp [ht.ne']))) hlim
    obtain ⟨t, h1, h2⟩ := (hev.and (eventually_gt_atTop R)).exists
    have hgt : ∀ z : ℂ, z ∈ {z : ℂ | R < z.im} → R < z.im := fun z hz => hz
    refine fun z hz => hagree {z | R < z.im} (convex_halfSpace_im_gt R) (fun z hz => ⟨?_, Or.inl ?_⟩)
      (fun z hz => cont_off hc ?_) (t * I) (by simpa using h2) h1 z hz
    · exact (hgt z hz).trans_le ((le_abs_self _).trans (habs z).1)
    · exact (hR0.trans (hgt z hz)).ne'
    · exact (hR0.trans (hgt z hz)).ne'
  have hleft : ∀ z : ℂ, z.re < -R → F z = S.Lam (a, z) := by
    have hlt : ∀ z : ℂ, z ∈ {z : ℂ | z.re < -R} → z.re < -R := fun z hz => hz
    refine fun z hz => hagree {z | z.re < -R} (convex_halfSpace_re_lt (-R))
      (fun z hz => ⟨?_, Or.inr ?_⟩) (fun z hz => ?_) (-(R + 1 : ℝ) + (R + 1 : ℝ) * I) ?_ ?_ z hz
    · have := (neg_le_abs _).trans (habs z).2; linarith [hlt z hz]
    · linarith [hlt z hz]
    · have hz' := hlt z hz
      obtain ⟨r, hr, hg, h⟩ := hc z (hoffM z (by
        have := (neg_le_abs _).trans (habs z).2; linarith))
      have h1 := h.continuousAt (ball_mem_nhds z hr)
      have h2 : tw Q.jd z F = F := by
        funext w
        have hJ : Q.jd.J z.re = 1 := Q.jd.left _ (by linarith [le_max_right R₀ Q.jd.M])
        unfold tw; rw [hJ]; split_ifs <;> rfl
      rwa [h2] at h1
    · simp
    · exact hup _ (by simp)
  have hdown : ∀ z : ℂ, z.im < -R → F z = S.Lam (a, z) := by
    have hlt : ∀ z : ℂ, z ∈ {z : ℂ | z.im < -R} → z.im < -R := fun z hz => hz
    refine fun z hz => hagree {z | z.im < -R} (convex_halfSpace_im_lt (-R))
      (fun z hz => ⟨?_, Or.inl ?_⟩) (fun z hz => cont_off hc ?_)
      (-(R + 1 : ℝ) - (R + 1 : ℝ) * I) ?_ ?_ z hz
    · have := (neg_le_abs _).trans (habs z).1; linarith [hlt z hz]
    · linarith [hlt z hz]
    · linarith [hlt z hz]
    · simp
    · exact hleft _ (by simp)
  refine ⟨R, hR0, fun Y hY x hx => ?_⟩
  have hY0 : 0 < Y := hR0.trans hY
  -- the lift along the vertical line
  have hline : ∀ z ∈ {z : ℂ | z.re = x}, ∀ p ∈ Q.jd.P, z ≠ (p : ℂ) := by
    rintro z hz p hp rfl
    exact hx (by rw [← show ((p : ℝ) : ℂ).re = x from hz, ofReal_re]; exact hp)
  have hconv : Convex ℝ {z : ℂ | z.re = x} := convex_hyperplane (f := Complex.re)
    (IsLinearMap.mk (fun _ _ => by simp) fun _ _ => by simp) x
  have key := S.tr_lift hconv (φ := fun z : ℂ => S.pt a z) (e := tw Q.jd x F)
    (fun u w s t _ _ hst => by
      have := pt_affine (S := S) (a, u) (a, w) s t ‹_› ‹_› hst
      simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hst, one_smul] at this
      exact this)
    (by unfold pt; fun_prop) (fun z hz => hreg z (hline z hz))
    (fun z hz => by
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hi : z.im = 0
      · have hz' : z = (x : ℂ) := by apply Complex.ext <;> simp [hi, show z.re = x from hz]
        rw [hz'] at hz ⊢
        obtain ⟨r, hr, -, h⟩ := hc x (hline _ hz)
        exact h.continuousAt (ball_mem_nhds _ hr)
      · exact tw_cont hc x hi)
    (fun z hz => by rw [f_tw hQ]; exact hf z (hline z hz))
    (u := x + Y * I) (v := x - Y * I) (by simp) (by simp)
  rw [tw_up _ (by simp [hY0.le]), hup _ (by simpa using hY),
    tw_down _ (by simp) (by simpa using hY0), ofReal_re, hdown _ (by simpa using hY)] at key
  rw [Lab, key, LinearIsometryEquiv.apply_symm_apply]

end Inv

end CaseFree
