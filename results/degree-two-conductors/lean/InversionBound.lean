import LocalFormula

namespace KPR
open Filter Topology
noncomputable section

/-- Bounds on the two Fourier sums and the residue in the approximate
inversion formula. The compact estimate excludes the residue singularity;
the bound on the difference after subtraction does not. -/
structure InversionBound (h : ℝ) (f : Pair) (C : Phase) (P : Pair) : Prop where
  unit : ∀ i b, ‖C i b‖ = 1
  per : ∀ i z, f i (z+h) = f i z
  growth : ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ), 0 < z.im →
      ‖f i z‖ ≤ A * z.im ^ ((-9:ℝ)/8)
  polar : ∀ B : ℝ, 1 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ),
      0 < z.im → 1 / B ≤ |z.re| → ‖z‖ ≤ 2*B → ‖P i z‖ ≤ A
  rem : ∀ B : ℝ, 1 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ),
      0 < z.im → ‖z‖ ≤ B →
        ‖f i z - invertLead C f i z - P i z‖ ≤
          A * (1 + (-1/z).im ^ ((-1:ℝ)/8))

variable {h : ℝ} {f : Pair} {C : Phase} {P : Pair}

private theorem safeHeight {B y : ℝ} {z : ℂ} (hb : 1 ≤ B)
    (hy : 0 < y) (hu : y < 1) (hz : Safe B y z) :
    0 < z.im ∧ ‖z‖ ≤ 2*B ∧ y / (B * (2*B)^2) ≤ (-1/z).im := by
  have bp : 0 < B := by linarith
  have yz := hz.2.2.1
  have ip := lt_of_lt_of_le (div_pos hy bp) yz
  have zn : ‖z‖ ≤ 2 * B := by
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_pos ip]
    linarith [hz.2.1, hz.2.2.2, mul_lt_mul_of_pos_left hu bp]
  refine ⟨ip, zn, ?_⟩
  have hne : z ≠ 0 := by intro e; simp [e] at ip
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg,
    Complex.normSq_eq_norm_sq, show y / (B * (2*B)^2) = y / B / (2*B)^2 by ring]
  exact div_le_div₀ ip.le yz (by positivity) (pow_le_pow_left₀ (norm_nonneg z) zn 2)

def compactCost (B M L N : ℝ) : ℝ :=
  let D := B * (2*B)^2
  max (N*(1+1/D^((-1:ℝ)/8))+L) (M/D^((-9:ℝ)/8))

theorem unnormalized_step {B M L N : ℝ} (hb : 1 ≤ B)
    (hm : 0 < M) (hl : 0 < L) (hn : 0 < N)
    (major : ∀ (i : Bool) (z : ℂ), 0 < z.im → ‖f i z‖ ≤ M * z.im ^ ((-9:ℝ)/8))
    (pol : ∀ (i : Bool) (z : ℂ), 0 < z.im → 1/B ≤ |z.re| → ‖z‖ ≤ 2*B → ‖P i z‖ ≤ L)
    (err : ∀ (i : Bool) (z : ℂ), 0 < z.im → ‖z‖ ≤ 2*B →
      ‖f i z - invertLead C f i z - P i z‖ ≤ N * (1 + (-1/z).im ^ ((-1:ℝ)/8))) :
    0 < compactCost B M L N ∧
    ∀ (y : ℝ), 0 < y → y < 1 → ∀ (i : Bool) (z : ℂ), Safe B y z →
      ‖f i z - invertLead C f i z‖ ≤ compactCost B M L N * y ^ ((-1:ℝ)/8) ∧
      ‖f (!i) (-1 / z)‖ ≤ compactCost B M L N * y ^ ((-9:ℝ)/8) := by
  let D := B * (2*B)^2
  have dp : 0 < D := by unfold D; positivity
  let a := D ^ ((-1:ℝ)/8)
  let b := D ^ ((-9:ℝ)/8)
  have ha : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  unfold compactCost
  refine ⟨lt_max_of_lt_right (by positivity), ?_⟩
  intro y hy hu i z hz
  obtain ⟨hp,hz',lo⟩ := safeHeight hb hy hu hz
  have usd : 0 < y/D := div_pos hy dp
  have hi := lt_of_lt_of_le usd lo
  have freq (p : ℝ) (np : p ≤ 0) : (-1/z).im ^ p ≤ y^p / D^p := by
    rw [← Real.div_rpow hy.le dp.le]
    exact Real.rpow_le_rpow_of_nonpos usd lo np
  constructor
  · have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hu.le
        (by norm_num : (-1:ℝ)/8 ≤ 0)
    refine (norm_le_norm_sub_add _ (P i z)).trans ?_
    refine (add_le_add (err i z hp hz') (pol i z hp hz.1 hz')).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have lim := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add h1 (freq _ (by norm_num : (-1:ℝ)/8 ≤ 0))) hn.le)
      (mul_le_mul_of_nonneg_left h1 hl.le)
    apply le_trans (by simpa only [mul_one] using lim)
    unfold D
    exact le_of_eq (by ring)
  · refine (major _ _ hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (freq _ (by norm_num : (-9:ℝ)/8 ≤ 0)) hm.le).trans ?_
    rw [show M * (y ^ ((-9:ℝ)/8) / D ^ ((-9:ℝ)/8)) = M/b * y ^ ((-9:ℝ)/8) by unfold b; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


theorem InversionBound.compact (d : InversionBound h f C P) : CompactEstimate h f C := by
  refine ⟨d.unit,d.per,?_⟩
  intro B hb
  obtain ⟨M,hm,major⟩ := d.growth
  obtain ⟨L,hl,pol⟩ := d.polar B hb
  obtain ⟨N,hn,err⟩ := d.rem (2*B) (by linarith)
  obtain ⟨pos,est⟩ := unnormalized_step hb hm hl hn major pol err
  exact ⟨_, 1, pos, one_pos, est⟩

theorem cusp_offset_limits (hp : 0 < h) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {w : ℕ → ℂ} {t : ℝ} (win : Window (cuspCenter h ∘ j) w t) :
    Tendsto w atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < (w n).im) ∧
    Tendsto (fun n => (-1 / w n).im) atTop (𝓝 1) := by
  have pos := fun n => cuspCenter_pos h (j n)
  have sm : Tendsto (fun n => (cuspCenter h (j n)).im) atTop (𝓝 0) :=
    (cuspCenter_small hp).comp hj
  have dir := (cuspCenter_dir hp).comp hj
  have off := win.limit sm
  obtain ⟨_,im,_⟩ := cusp_multiplier_of_offset (z := cuspCenter h ∘ j) pos sm dir off
  have shifted := cusp_shift (z := cuspCenter h ∘ j) pos sm dir off
  have cz : Tendsto (fun n => cuspCenter h (j n)) atTop (𝓝 0) := by
    have rt : Tendsto (fun n => (Real.sqrt (cuspCenter h (j n)).im : ℂ)) atTop (𝓝 0) := by
      simpa using sm.sqrt.ofReal
    have hq := rt.div dir one_ne_zero
    rw [zero_div] at hq
    refine hq.congr' (Eventually.of_forall fun n => ?_)
    have hne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos n)).ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  refine ⟨?_,im,?_⟩
  · have hm := (off.mul sm.ofReal).add cz
    simp only [Complex.ofReal_zero, mul_zero, add_zero] at hm
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    have hne := Complex.ofReal_ne_zero.mpr (pos n).ne'
    simp [hne]
  · have hi := ((Complex.continuous_im.tendsto _).comp shifted).add_const 1
    simpa [Function.comp_def, cuspCenter_inversion] using hi

theorem InversionBound.cuspRem (d : InversionBound h f C P) (hp : 0 < h)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {t : ℝ} {w : ℕ → ℂ} (win : Window (cuspCenter h ∘ j) w t) :
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) *
      (f false (w n) - invertLead C f false (w n) - P false (w n))) atTop (𝓝 0) := by
  obtain ⟨small,im,high⟩ := cusp_offset_limits hp hj win
  obtain ⟨A,ha,est⟩ := d.rem 1 le_rfl
  have hi : Tendsto (fun n => (w n).im) atTop (𝓝 0) :=
    (Complex.continuous_im.tendsto _).comp small
  have big : ∀ᶠ n in atTop, 1/2 ≤ (-1 / w n).im :=
    high.eventually_const_le (by norm_num)
  have tiny : ∀ᶠ n in atTop, ‖w n‖ ≤ 1 :=
    small.norm.eventually_le_const (by norm_num)
  have hbound := hi.sqrt.mul_const (A * (1 + ((1:ℝ)/2) ^ ((-1:ℝ)/8)))
  simp only [Real.sqrt_zero, zero_mul] at hbound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [im, big, tiny] with n hn hl hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (est false (w n) hn hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num))) ha.le)

/-- Separate the pole condition from the nonpolar estimates. -/
def PolarLimit (h : ℝ) (P : Pair) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (t : ℝ) (w : ℕ → ℂ),
    Window (cuspCenter h ∘ j) w t →
    Tendsto (fun n => normalize P false (w n) -
      normalize P false (cuspCenter h (j n))) atTop (𝓝 0)

structure FourierLine (f : Pair) : Prop where
  hol : AnalyticOnNhd ℂ (fun u => f true (Complex.I + u)) (Metric.ball 0 1)
  nonconst : ∃ u ∈ Metric.ball (0 : ℂ) 1, f true (Complex.I + u) ≠ f true Complex.I
  cont : ∀ t : ℝ, ContinuousAt (fun u => f true (Complex.I + u)) (t : ℂ)

theorem InversionBound.localFormula (d : InversionBound h f C P) (hp : 0 < h)
    (lineData : FourierLine f) (pole : PolarLimit h P) :
    LocalFormula h f C (fun n => normalize P false (cuspCenter h n)) := by
  refine ⟨d.compact, lineData.hol, lineData.nonconst, lineData.cont, ?_⟩
  intro j hj t w win
  have e := (d.cuspRem hp hj win).add (pole j hj t w win)
  rw [add_zero] at e
  apply e.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [normalize]
  ring

theorem noPolarLimit (h : ℝ) : PolarLimit h (fun _ _ => 0) := by
  intro j hj t w win
  simp [normalize]

#print axioms InversionBound.localFormula

#print axioms InversionBound.compact
#print axioms InversionBound.cuspRem
end
end KPR
