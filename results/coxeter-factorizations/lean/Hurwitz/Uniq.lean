import Hurwitz.Zero

/-! A line is determined by its roots and its labels. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

/-- A holomorphic function off a finite set which is locally bounded and small at infinity
vanishes. -/
lemma zero_of_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {P : Set ℂ} (hP : P.Finite) {H : ℂ → E} (hd : ∀ z ∉ P, DifferentiableAt ℂ H z)
    (hb : ∀ K, ∃ B, ∀ z ∉ P, ‖z‖ ≤ K → ‖H z‖ ≤ B)
    (h0 : ∀ ε, 0 < ε → ∃ K, ∀ z ∉ P, K < ‖z‖ → ‖H z‖ ≤ ε) : ∀ z ∉ P, H z = 0 := by
  classical
  let Et : ℂ → E := fun z => if z ∈ P then limUnder (𝓝[≠] z) H else H z
  have hEt : ∀ z ∉ P, Et z = H z := fun z hz => by simp only [Et, hz, ite_false]
  have hEd : Differentiable ℂ Et := by
    intro z
    by_cases hz : z ∈ P
    · have h1 : ((P \ {z})ᶜ : Set ℂ) ∈ 𝓝 z :=
        (hP.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
      have hoff : ∀ w ∈ ball z r \ {z}, w ∉ P := fun w hw hwP => hsub hw.1 ⟨hwP, hw.2⟩
      obtain ⟨B, hB⟩ := hb (‖z‖ + r)
      have h2 := differentiableOn_update_limUnder_of_bddAbove (f := H) (ball_mem_nhds z hr)
        (fun w hw => (hd w (hoff w hw)).differentiableWithinAt) ⟨B, by
          rintro _ ⟨w, hw, rfl⟩
          refine hB w (hoff w hw) ?_
          have h3 := hw.1; rw [mem_ball, dist_eq_norm] at h3
          have := norm_le_norm_add_norm_sub' w z; linarith⟩
      refine (h2.differentiableAt (ball_mem_nhds _ hr)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds z hr] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [Function.update_self]; simp only [Et, hz, ite_true]
      · rw [Function.update_of_ne hwz, hEt w (hoff w ⟨hw, hwz⟩)]
    · refine (hd z hz).congr_of_eventuallyEq ?_
      filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hz] with w hw using hEt w hw
  have hlim : Tendsto Et (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := h0 (ε / 2) (by positivity)
    obtain ⟨K', hK'⟩ := hP.isBounded.exists_norm_le
    have h1 : ∀ᶠ z : ℂ in cocompact ℂ, max K K' < ‖z‖ :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop _
    filter_upwards [h1] with z hz
    have hzP : z ∉ P := fun h => absurd (hK' z h) (not_le.2 ((le_max_right _ _).trans_lt hz))
    rw [hEt z hzP, dist_zero_right]
    linarith [hK z hzP ((le_max_left _ _).trans_lt hz)]
  intro z hz
  rw [← hEt z hz]
  exact hEd.apply_eq_of_tendsto_cocompact z hlim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

namespace Inv

lemma near_sub (a a' : Fin S.n → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖S.near (a, z) - S.near (a', z)‖ ≤ (‖z‖ ^ (-(1 / S.h : ℝ))) ^ 2 * ‖a - a'‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hs : (0 : ℝ) ≤ 1 / S.h := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h2 : (S.near (a, z) - S.near (a', z)) i =
      powb (-(1 / S.h : ℝ) : ℝ) z ^ S.d i * (a - a') i := by simp [near]; ring
  rw [h2, norm_mul, norm_pow, norm_powb _ hz0]
  have h3 : ‖z‖ ^ (-(1 / S.h : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)
  exact mul_le_mul (pow_le_pow_of_le_one (by positivity) h3 (S.two_le i)) (norm_le_pi_norm _ i)
    (norm_nonneg _) (by positivity)

/-- Two asymptotic lifts approach each other. -/
lemma Lam_sub (a a' : Fin S.n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ z : ℂ, K < ‖z‖ → ‖S.Lam (a, z) - S.Lam (a', z)‖ ≤ ε := by
  obtain ⟨C, η, hC, hη, -, hlip⟩ := S.exists_lip
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hs : (0 : ℝ) < 1 / S.h := by positivity
  have h1 : Tendsto (fun t : ℝ => t ^ (-(1 / S.h : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs
  have h2 : ∀ B : ℝ, Tendsto (fun t : ℝ => (t ^ (-(1 / S.h : ℝ))) ^ 2 * B) atTop (𝓝 0) := fun B => by
    simpa using (h1.pow 2).mul_const B
  have h3 : Tendsto (fun t : ℝ => t ^ (-(1 / S.h : ℝ)) * (C * ‖a - a'‖)) atTop (𝓝 0) := by
    simpa using h1.mul_const (C * ‖a - a'‖)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (((h2 ‖a‖).eventually (Iio_mem_nhds hη)).and
    (((h2 ‖a'‖).eventually (Iio_mem_nhds hη)).and (h3.eventually (Iio_mem_nhds hε))))
  refine ⟨max K 1, fun z hz => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hK ‖z‖ ((le_max_left _ _).trans hz.le)
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz.le
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hb : S.near (0, z) = S.b := by funext i; simp [near]
  have hball : ∀ x : Fin S.n → ℂ, (‖z‖ ^ (-(1 / S.h : ℝ))) ^ 2 * ‖x‖ < η →
      S.near (x, z) ∈ ball S.b η := fun x hx => by
    rw [mem_ball, dist_eq_norm, ← hb]
    have := near_sub (S := S) x 0 hz1
    rw [sub_zero] at this; exact this.trans_lt hx
  have h4 := (hlip _ (hball a k1) _ (hball a' k2)).trans
    (mul_le_mul_of_nonneg_left (near_sub (S := S) a a' hz1) hC)
  rw [Lam, Lam]
  simp only
  rw [← smul_sub, norm_smul, norm_powb _ hz0]
  have hzp : 0 < ‖z‖ := by linarith
  have h5 : ‖z‖ ^ (1 / S.h : ℝ) * ‖z‖ ^ (-(1 / S.h : ℝ)) = 1 := by
    rw [← Real.rpow_add hzp]; simp
  calc _ ≤ ‖z‖ ^ (1 / S.h : ℝ) * (C * ((‖z‖ ^ (-(1 / S.h : ℝ))) ^ 2 * ‖a - a'‖)) := by gcongr
    _ = (‖z‖ ^ (1 / S.h : ℝ) * ‖z‖ ^ (-(1 / S.h : ℝ))) *
        (‖z‖ ^ (-(1 / S.h : ℝ)) * (C * ‖a - a'‖)) := by ring
    _ ≤ ε := by rw [h5, one_mul]; exact k3.le

/-- The lift at `z` obtained by going vertically from height `y`. -/
noncomputable def Vt (S : Inv V) (a : Fin S.n → ℂ) (y : ℝ) (z : ℂ) : V :=
  S.tr (S.Lam (a, P z.re y)) (S.pt a z)

section

variable {ρ R : ℝ} {a : Fin S.n → ℂ}

lemma norm_of_height {y : ℝ} (hy : R < y ∨ y < -R) (x : ℝ) : R < ‖P x y‖ := by
  rcases hy with h | h
  · exact lt_norm_of_im (z := P x y) h
  · exact lt_norm_of_im' (z := P x y) h

/-- The vertical lift is holomorphic. -/
lemma Vt_diff (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) {y : ℝ} (hy : R < y ∨ y < -R) {C : Set ℂ}
    (ho : IsOpen C) (hc : Convex ℝ C) (hC : S.Clear a C) {z : ℂ} (hz : z ∈ C)
    (hz' : P z.re y ∈ C) : DifferentiableAt ℂ (S.Vt a y) z ∧
      ∀ᶠ w in 𝓝 z, S.f (S.Vt a y w) = S.pt a w := by
  have hcont : Continuous fun w : ℂ => S.pt a w := by unfold pt; fun_prop
  have hdiff : Differentiable ℂ fun w : ℂ => S.pt a w := by unfold pt; fun_prop
  have hf0 : S.f (S.Lam (a, P z.re y)) = S.pt a (P z.re y) := hv.f ha (norm_of_height hy _)
  obtain ⟨L, hL, hL0, hLf⟩ := S.lift_exists ho hc hcont.continuousOn hC hz' hf0
  have hLtr : ∀ u ∈ C, ∀ w ∈ C, S.tr (L u) (S.pt a w) = L w := fun u hu w hw =>
    S.tr_lift hc (φ := fun w : ℂ => S.pt a w) (fun u w s t h1 h2 hst => by
      have := pt_affine (S := S) (a, u) (a, w) s t h1 h2 hst
      simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hst, one_smul] at this
      exact this) hcont.continuousOn hC hL hLf hu hw
  have hPc : Continuous fun w : ℂ => P w.re y := by
    simp only [P_add]; fun_prop
  -- the asymptotic lift near the starting height
  have htop : ∀ x x' : ℝ, S.tr (S.Lam (a, P x y)) (S.pt a (P x' y)) = S.Lam (a, P x' y) := by
    intro x x'
    rcases hy with h | h
    · exact hv.tr_up ha ha (z := P x y) (z' := P x' y) h h
    · exact hv.tr_down ha ha (z := P x y) (z' := P x' y) h h
  have hev : ∀ᶠ w in 𝓝 z, S.Vt a y w = L w := by
    filter_upwards [ho.mem_nhds hz, hPc.continuousAt.eventually (ho.mem_nhds hz')] with w h1 h2
    rw [Vt, ← htop z.re w.re, ← hL0, hLtr _ hz' _ h2, hLtr _ h2 _ h1]
  constructor
  · refine (S.lift_diff (hL.continuousAt (ho.mem_nhds hz)) ?_ (hdiff z) (hC z hz)).congr_of_eventuallyEq hev
    filter_upwards [ho.mem_nhds hz] with w hw using hLf w hw
  · filter_upwards [hev, ho.mem_nhds hz] with w h1 h2
    rw [h1, hLf w h2]

/-- Far from the origin the vertical lift is the asymptotic one. -/
lemma Vt_far (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) {Y : ℝ} (hY : R < Y) {z : ℂ} (hz : R < ‖z‖) :
    (0 < z.im → S.Vt a Y z = S.Lam (a, z)) ∧ (z.im < 0 → S.Vt a (-Y) z = S.Lam (a, z)) := by
  have hR := hv.1
  have hn : ∀ w : ℂ, w.re = z.re → |z.im| ≤ |w.im| → R < ‖w‖ := fun w h1 h2 => by
    refine hz.trans_le ?_
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [normSq_apply, normSq_apply, h1]
    have := sq_le_sq.2 h2
    nlinarith
  have hcv : Convex ℝ {w : ℂ | w.re = z.re} := convex_hyperplane (f := Complex.re)
    (IsLinearMap.mk (fun _ _ => by simp) fun _ _ => by simp) z.re
  constructor
  · intro hi
    refine hv.tr (C := {a} ×ˢ ({w : ℂ | w.re = z.re} ∩ {w | min z.im Y ≤ w.im}))
      ((convex_singleton a).prod (hcv.inter (convex_halfSpace_im_ge _))) ?_
      ⟨rfl, rfl, min_le_right z.im Y⟩ ⟨rfl, rfl, min_le_left z.im Y⟩
    rintro ⟨a', w⟩ ⟨h1, h2, h3⟩
    rw [mem_singleton_iff] at h1; subst h1
    have h3' : min z.im Y ≤ w.im := h3
    have hw : 0 < w.im := (lt_min hi (hR.trans hY)).trans_le h3'
    refine ⟨ha, ?_, Or.inl hw.ne'⟩
    rcases min_le_iff.1 h3' with h | h
    · exact hn w h2 (by rw [abs_of_pos hi, abs_of_pos hw]; exact h)
    · exact lt_norm_of_im (hY.trans_le h)
  · intro hi
    refine hv.tr (C := {a} ×ˢ ({w : ℂ | w.re = z.re} ∩ {w | w.im ≤ max z.im (-Y)}))
      ((convex_singleton a).prod (hcv.inter (convex_halfSpace_im_le _))) ?_
      ⟨rfl, rfl, le_max_right z.im (-Y)⟩ ⟨rfl, rfl, le_max_left z.im (-Y)⟩
    rintro ⟨a', w⟩ ⟨h1, h2, h3⟩
    rw [mem_singleton_iff] at h1; subst h1
    have h3' : w.im ≤ max z.im (-Y) := h3
    have hw : w.im < 0 := h3'.trans_lt (max_lt hi (by linarith))
    refine ⟨ha, ?_, Or.inl hw.ne⟩
    rcases le_max_iff.1 h3' with h | h
    · exact hn w h2 (by rw [abs_of_neg hi, abs_of_neg hw]; linarith)
    · exact lt_norm_of_im' (by linarith)

/-- The two vertical lifts on a clear line differ by the label. -/
lemma Vt_lab (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) {Y : ℝ} (hY : R < Y) {z : ℂ}
    (hC : S.Clear a {w | w.re = z.re}) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W)
    (hl : S.Lab a Y z.re g) : S.Vt a (-Y) z = g (S.Vt a Y z) := by
  have hcv : Convex ℝ {w : ℂ | w.re = z.re} := convex_hyperplane (f := Complex.re)
    (IsLinearMap.mk (fun _ _ => by simp) fun _ _ => by simp) z.re
  have hf := hv.f ha (norm_of_height (Or.inl hY) z.re)
  have m : ∀ y, P z.re y ∈ {w : ℂ | w.re = z.re} := fun y => rfl
  rw [lab_iff] at hl
  rw [Vt, hl, E, hC.tr_smul hcv (hC.f_tr hcv hf (m _) (m _)) (m _) (show z ∈ _ from rfl) hg,
    hC.tr_tr hcv hf (m _) (m _) (show z ∈ _ from rfl), Vt]

/-- Every clear line has a label at every admissible height. -/
lemma exists_lab (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) {Y : ℝ} (hY : R < Y) {x : ℝ}
    (hC : S.Clear a {w | w.re = x}) : ∃ g ∈ S.W, S.Lab a Y x g := by
  have hcv : Convex ℝ {w : ℂ | w.re = x} := convex_hyperplane (f := Complex.re)
    (IsLinearMap.mk (fun _ _ => by simp) fun _ _ => by simp) x
  have hf := hv.f ha (norm_of_height (Or.inl hY) x)
  obtain ⟨g, hg, h⟩ := S.orb (S.E a Y x (-Y)) (S.Lam (a, P x (-Y))) (by
    rw [E, hC.f_tr hcv hf rfl rfl, hv.f ha (norm_of_height (Or.inr (by linarith)) x)])
  exact ⟨g, hg, lab_iff.2 h.symm⟩

/-- Labels at large height are labels at every admissible height. -/
lemma Lab.at (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) {Y : ℝ} (hY : R < Y) {x : ℝ}
    (hC : S.Clear a {w | w.re = x}) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W) {Y' : ℝ} (hY' : Y ≤ Y')
    (h : S.Lab a Y' x g) : S.Lab a Y x g := by
  obtain ⟨g', hg', h'⟩ := exists_lab hv ha hY hC
  have hsub : ∀ y y', S.Clear a (Rect x x y y') := fun y y' =>
    hC.mono fun w hw => le_antisymm hw.1.2 hw.1.1
  have h1 := h'.up hv ha hY hY' (hsub _ _) hg'
  rwa [Lab.unique hv ha (hY.trans_le hY') (hsub _ _) hg hg' h h1]

end

/-- The points above all roots with the same real part. -/
def Up {n : ℕ} (e : Fin n → ℂ) : Set ℂ := {z | ∀ i, (e i).re = z.re → (e i).im < z.im}

/-- The points below all roots with the same real part. -/
def Dn {n : ℕ} (e : Fin n → ℂ) : Set ℂ := {z | ∀ i, (e i).re = z.re → z.im < (e i).im}

lemma strip_up {n : ℕ} {e : Fin n → ℂ} {R Y : ℝ} (hei : ∀ i, |(e i).im| ≤ R) (hY : R < Y) :
    ∀ z ∈ Up e, ∃ C, IsOpen C ∧ Convex ℝ C ∧ (∀ i, e i ∉ C) ∧ z ∈ C ∧ P z.re Y ∈ C ∧
      C ⊆ Up e := by
  have hsmall : ∀ (t : Fin n → ℝ), (∀ i, 0 < t i) → ∃ η, 0 < η ∧ ∀ i, η ≤ t i := fun t ht => by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ i, η ≤ t i := by
      refine (eventually_mem_nhdsWithin).and (Filter.eventually_all.2 fun i => ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht i))] with η h using le_of_lt h
    exact this.exists
  have hstrip : ∀ x η : ℝ, IsOpen {w : ℂ | x - η < w.re ∧ w.re < x + η} ∧
      Convex ℝ {w : ℂ | x - η < w.re ∧ w.re < x + η} := fun x η =>
    ⟨(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const),
      (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)⟩
  intro z hz
  set m := min z.im Y with hm
  obtain ⟨η, hη, h1⟩ := hsmall (fun i => if (e i).re = z.re then m - (e i).im else |(e i).re - z.re|)
    (fun i => by
      split_ifs with h
      · have := hz i h; have := (abs_le.1 (hei i)).2
        rw [sub_pos]; exact lt_min (hz i h) (by linarith)
      · exact abs_pos.2 (sub_ne_zero.2 h))
  have hno : ∀ w : ℂ, z.re - η < w.re → w.re < z.re + η → ∀ i, (e i).re = w.re →
      (e i).im ≤ m - η := fun w h2 h3 i hi => by
    have h4 := h1 i
    split_ifs at h4 with h
    · linarith
    · exfalso; rw [hi] at h4
      have : |w.re - z.re| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  refine ⟨{w : ℂ | z.re - η < w.re ∧ w.re < z.re + η} ∩ {w | m - η < w.im},
    (hstrip _ _).1.inter (isOpen_lt continuous_const continuous_im),
    (hstrip _ _).2.inter (convex_halfSpace_im_gt _), fun i hi => ?_, ⟨⟨by linarith, by linarith⟩, ?_⟩,
    ⟨⟨?_, ?_⟩, ?_⟩, fun w hw i hi => ?_⟩
  · have h5 : m - η < (e i).im := hi.2
    linarith [hno _ hi.1.1 hi.1.2 i rfl]
  · change m - η < z.im; linarith [min_le_left z.im Y]
  · change z.re - η < z.re; linarith
  · change z.re < z.re + η; linarith
  · change m - η < Y; linarith [min_le_right z.im Y]
  · have h5 : m - η < w.im := hw.2
    linarith [hno _ hw.1.1 hw.1.2 i hi]

lemma strip_dn {n : ℕ} {e : Fin n → ℂ} {R Y : ℝ} (hei : ∀ i, |(e i).im| ≤ R) (hY : R < Y) :
    ∀ z ∈ Dn e, ∃ C, IsOpen C ∧ Convex ℝ C ∧ (∀ i, e i ∉ C) ∧ z ∈ C ∧ P z.re (-Y) ∈ C ∧
      C ⊆ Dn e := by
  have hsmall : ∀ (t : Fin n → ℝ), (∀ i, 0 < t i) → ∃ η, 0 < η ∧ ∀ i, η ≤ t i := fun t ht => by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ i, η ≤ t i := by
      refine (eventually_mem_nhdsWithin).and (Filter.eventually_all.2 fun i => ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht i))] with η h using le_of_lt h
    exact this.exists
  have hstrip : ∀ x η : ℝ, IsOpen {w : ℂ | x - η < w.re ∧ w.re < x + η} ∧
      Convex ℝ {w : ℂ | x - η < w.re ∧ w.re < x + η} := fun x η =>
    ⟨(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const),
      (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)⟩
  intro z hz
  set m := max z.im (-Y) with hm
  obtain ⟨η, hη, h1⟩ := hsmall (fun i => if (e i).re = z.re then (e i).im - m else |(e i).re - z.re|)
    (fun i => by
      split_ifs with h
      · have := hz i h; have := (abs_le.1 (hei i)).1
        rw [sub_pos]; exact max_lt (hz i h) (by linarith)
      · exact abs_pos.2 (sub_ne_zero.2 h))
  have hno : ∀ w : ℂ, z.re - η < w.re → w.re < z.re + η → ∀ i, (e i).re = w.re →
      m + η ≤ (e i).im := fun w h2 h3 i hi => by
    have h4 := h1 i
    split_ifs at h4 with h
    · linarith
    · exfalso; rw [hi] at h4
      have : |w.re - z.re| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  refine ⟨{w : ℂ | z.re - η < w.re ∧ w.re < z.re + η} ∩ {w | w.im < m + η},
    (hstrip _ _).1.inter (isOpen_lt continuous_im continuous_const),
    (hstrip _ _).2.inter (convex_halfSpace_im_lt _), fun i hi => ?_, ⟨⟨by linarith, by linarith⟩, ?_⟩,
    ⟨⟨?_, ?_⟩, ?_⟩, fun w hw i hi => ?_⟩
  · have h5 : (e i).im < m + η := hi.2
    linarith [hno _ hi.1.1 hi.1.2 i rfl]
  · change z.im < m + η; linarith [le_max_left z.im (-Y)]
  · change z.re - η < z.re; linarith
  · change z.re < z.re + η; linarith
  · change -Y < m + η; linarith [le_max_right z.im (-Y)]
  · have h5 : w.im < m + η := hw.2
    linarith [hno _ hw.1.1 hw.1.2 i hi]

/-- **A line is determined by its roots and its labels.** -/
theorem uniq {a a' : Fin S.n → ℂ} {e : Fin S.n → ℂ} (he : Function.Injective fun i => (e i).re)
    (hr : ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = e i) (hr' : ∀ z, ¬ S.Reg (S.pt a' z) ↔ ∃ i, z = e i)
    (hl : ∀ x : ℝ, (∀ i, (e i).re ≠ x) → ∃ g ∈ S.W, ∃ Y₀, ∀ Y, Y₀ < Y →
      S.Lab a Y x g ∧ S.Lab a' Y x g) : a = a' := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨R, hv⟩ : ∃ R, S.Valid (max ‖a‖ ‖a'‖) R := S.exists_radius _
  have ha : ‖a‖ ≤ max ‖a‖ ‖a'‖ := le_max_left _ _
  have ha' : ‖a'‖ ≤ max ‖a‖ ‖a'‖ := le_max_right _ _
  set Y := R + 1 with hYdef
  have hY : R < Y := by linarith
  have hR := hv.1
  have heR : ∀ i, ‖e i‖ ≤ R := fun i => by
    by_contra h
    exact (hr (e i)).2 ⟨i, rfl⟩ (hv.reg ha (not_le.1 h))
  have hei : ∀ i, |(e i).im| ≤ R := fun i => (abs_im_le_norm _).trans (heR i)
  have hclear : ∀ C : Set ℂ, (∀ i, e i ∉ C) → S.Clear a C ∧ S.Clear a' C := fun C hC => by
    constructor <;> intro z hz <;> by_contra h
    · obtain ⟨i, rfl⟩ := (hr z).1 h; exact hC i hz
    · obtain ⟨i, rfl⟩ := (hr' z).1 h; exact hC i hz
  -- the regions above and below the roots
  have hcover : ∀ z, z ∉ range e → z ∈ Up e ∨ z ∈ Dn e := by
    intro z hz
    by_cases h : ∃ i, (e i).re = z.re
    · obtain ⟨i, hi⟩ := h
      have hu : ∀ j, (e j).re = z.re → j = i := fun j hj => he (hj.trans hi.symm)
      rcases lt_trichotomy (e i).im z.im with h | h | h
      · exact Or.inl fun j hj => by rw [hu j hj]; exact h
      · exact (hz ⟨i, Complex.ext hi h⟩).elim
      · exact Or.inr fun j hj => by rw [hu j hj]; exact h
    · push Not at h
      exact Or.inl fun i hi => (h i hi).elim
  have hUpC := strip_up hei hY
  have hDnC := strip_dn hei hY
  -- the function
  classical
  let Hu : ℂ → Fin S.n → ℂ := fun z => S.f (S.Vt a Y z - S.Vt a' Y z)
  let Hd : ℂ → Fin S.n → ℂ := fun z => S.f (S.Vt a (-Y) z - S.Vt a' (-Y) z)
  let H : ℂ → Fin S.n → ℂ := fun z => if z ∈ Up e then Hu z else Hd z
  have hHu : ∀ z ∈ Up e, H z = Hu z := fun z hz => by simp only [H, hz, ite_true]
  have hHd : ∀ z ∈ Dn e, H z = Hd z := by
    intro z hz
    by_cases h : z ∈ Up e
    · rw [hHu z h]
      have hx : ∀ i, (e i).re ≠ z.re := fun i hi => absurd (h i hi) (hz i hi).not_gt
      obtain ⟨g, hg, Y₀, h1⟩ := hl z.re hx
      obtain ⟨h2, h3⟩ := h1 (max Y Y₀ + 1) (by linarith [le_max_right Y Y₀])
      have hle : Y ≤ max Y Y₀ + 1 := by linarith [le_max_left Y Y₀]
      obtain ⟨c1, c2⟩ := hclear {w | w.re = z.re} hx
      change S.f _ = S.f _
      rw [Vt_lab hv ha hY c1 hg (h2.at hv ha hY c1 hg hle),
        Vt_lab hv ha' hY c2 hg (h3.at hv ha' hY c2 hg hle), ← map_sub, S.inv g hg]
    · simp only [H, h, ite_false]
  have hfd : ∀ x, DifferentiableAt ℂ S.f x := fun x => S.smooth.differentiable (by simp) x
  have hup : ∀ z ∈ Up e, DifferentiableAt ℂ H z ∧ S.f (S.Vt a Y z) = S.pt a z ∧
      S.f (S.Vt a' Y z) = S.pt a' z := by
    intro z hz
    obtain ⟨C, ho, hc, hC, h1, h2, h3⟩ := hUpC z hz
    obtain ⟨d1, f1⟩ := Vt_diff hv ha (Or.inl hY) ho hc (hclear C hC).1 h1 h2
    obtain ⟨d2, f2⟩ := Vt_diff hv ha' (Or.inl hY) ho hc (hclear C hC).2 h1 h2
    refine ⟨((hfd _).comp z (d1.sub d2)).congr_of_eventuallyEq ?_, f1.self_of_nhds, f2.self_of_nhds⟩
    filter_upwards [ho.mem_nhds h1] with w hw using hHu w (h3 hw)
  have hdn : ∀ z ∈ Dn e, DifferentiableAt ℂ H z ∧ S.f (S.Vt a (-Y) z) = S.pt a z ∧
      S.f (S.Vt a' (-Y) z) = S.pt a' z := by
    intro z hz
    obtain ⟨C, ho, hc, hC, h1, h2, h3⟩ := hDnC z hz
    have hY' : R < -Y ∨ -Y < -R := Or.inr (by linarith)
    obtain ⟨d1, f1⟩ := Vt_diff hv ha hY' ho hc (hclear C hC).1 h1 h2
    obtain ⟨d2, f2⟩ := Vt_diff hv ha' hY' ho hc (hclear C hC).2 h1 h2
    refine ⟨((hfd _).comp z (d1.sub d2)).congr_of_eventuallyEq ?_, f1.self_of_nhds, f2.self_of_nhds⟩
    filter_upwards [ho.mem_nhds h1] with w hw using hHd w (h3 hw)
  have hHd' : ∀ z ∉ range e, DifferentiableAt ℂ H z := fun z hz =>
    (hcover z hz).elim (fun h => (hup z h).1) fun h => (hdn z h).1
  obtain ⟨m, hm, hbd⟩ := S.exists_bdd
  have hH0 : ∀ z ∉ range e, H z = 0 := by
    refine zero_of_small (finite_range e) hHd' (fun K => ?_) fun ε hε => ?_
    · -- local bounds
      set B := (1 + (‖a‖ + K * ‖S.b‖) / m) + (1 + (‖a'‖ + K * ‖S.b‖) / m) with hB
      obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : V) B).exists_bound_of_continuousOn
        S.f_cont.continuousOn
      refine ⟨B', fun z hz hzK => ?_⟩
      have key : ∀ x y : V, S.f x = S.pt a z → S.f y = S.pt a' z → ‖S.f (x - y)‖ ≤ B' := by
        intro x y hx hy
        refine hB' _ (mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans ?_))
        have h1 := hbd x; have h2 := hbd y
        rw [hx] at h1; rw [hy] at h2
        have h3 : ∀ a : Fin S.n → ℂ, ‖S.pt a z‖ ≤ ‖a‖ + K * ‖S.b‖ := fun a => by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul]; gcongr
        refine add_le_add (h1.trans ?_) (h2.trans ?_)
        · gcongr; exact h3 a
        · gcongr; exact h3 a'
      rcases hcover z hz with h | h
      · rw [hHu z h]; exact key _ _ (hup z h).2.1 (hup z h).2.2
      · rw [hHd z h]; exact key _ _ (hdn z h).2.1 (hdn z h).2.2
    · -- decay
      have h1 : ∀ᶠ x in 𝓝 (0 : V), ‖S.f x‖ < ε := by
        have := (S.f_cont.norm).tendsto 0
        rw [S.f_zero, norm_zero] at this
        exact this.eventually (Iio_mem_nhds hε)
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
      obtain ⟨K, hK⟩ := Lam_sub (S := S) a a' (half_pos hδ)
      have h3 : ∀ z : ℂ, max K R < ‖z‖ → z.im ≠ 0 → ‖H z‖ ≤ ε := by
        intro z hz hi
        have hzR := (le_max_right _ _).trans_lt hz
        have h4 : ‖S.f (S.Lam (a, z) - S.Lam (a', z))‖ ≤ ε := by
          refine (h2 ?_).le
          rw [dist_zero_right]
          exact (hK z ((le_max_left _ _).trans_lt hz)).trans_lt (half_lt_self hδ)
        have h5 : ∀ i, (e i).re = z.re → |(e i).im| < |z.im| := fun i hi => by
          have h6 := (heR i).trans_lt hzR
          rw [Complex.norm_def, Complex.norm_def, Real.sqrt_lt_sqrt_iff (normSq_nonneg _),
            normSq_apply, normSq_apply, hi] at h6
          exact sq_lt_sq.1 (by nlinarith)
        rcases lt_or_gt_of_ne hi with h | h
        · rw [hHd z fun i hi => by
            have := h5 i hi; rw [abs_of_neg h] at this; linarith [neg_abs_le (e i).im]]
          change ‖S.f _‖ ≤ ε
          rw [(Vt_far hv ha hY hzR).2 h, (Vt_far hv ha' hY hzR).2 h]; exact h4
        · rw [hHu z fun i hi => by
            have := h5 i hi; rw [abs_of_pos h] at this; linarith [le_abs_self (e i).im]]
          change ‖S.f _‖ ≤ ε
          rw [(Vt_far hv ha hY hzR).1 h, (Vt_far hv ha' hY hzR).1 h]; exact h4
      refine ⟨max K R, fun z hz hzK => ?_⟩
      by_contra hcon
      have h4 := (hHd' z hz).continuousAt.norm.eventually_const_lt (not_le.1 hcon)
      have h5 : ∀ᶠ w : ℂ in 𝓝 z, max K R < ‖w‖ := continuous_norm.continuousAt.eventually_const_lt hzK
      have h6 : Tendsto (fun t : ℝ => z + t * I) (𝓝[≠] 0) (𝓝 z) := by
        have : Continuous fun t : ℝ => z + t * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h7 : ∀ᶠ t : ℝ in 𝓝[≠] 0, z.im + t ≠ 0 := by
        by_cases hz : z.im = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hz] using ht
        · have : ∀ᶠ t : ℝ in 𝓝 0, z.im + t ≠ 0 := by
            refine (continuous_const.add continuous_id).continuousAt.eventually_ne ?_
            simpa using hz
          exact this.filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := ((h6.eventually (h4.and h5)).and h7).exists
      exact absurd (h3 _ ht1.2 (by simpa using ht2)) (not_le.2 ht1.1)
  -- conclusion at a point above all roots
  have hz : P 0 Y ∈ Up e := fun i _ => by
    change (e i).im < Y; linarith [(abs_le.1 (hei i)).2]
  have hz' : P 0 Y ∉ range e := by
    rintro ⟨i, hi⟩; exact lt_irrefl _ (hi ▸ hz i (by rw [hi]))
  have h1 := hH0 _ hz'
  rw [hHu _ hz] at h1
  have h2 : S.Vt a Y (P 0 Y) - S.Vt a' Y (P 0 Y) = 0 := by
    by_contra h; exact S.f_ne_zero h h1
  have h3 := (hup _ hz).2.1
  rw [sub_eq_zero.1 h2, (hup _ hz).2.2] at h3
  exact (add_right_cancel h3).symm

end Inv

end CaseFree
