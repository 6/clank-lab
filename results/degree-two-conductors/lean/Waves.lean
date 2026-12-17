import InversionBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

namespace KPR
noncomputable section
open Filter Topology Complex

def waves (a : ℕ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * exp (I * b * ((n : ℂ) + 1) * z)

def WavesSummable (a : ℕ → ℂ) (b : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → Summable (fun n => ‖a n‖ * Real.exp (-b * (n+1:ℝ) * y))

variable {a : ℕ → ℂ} {b : ℝ}

theorem norm_wave (c : ℂ) (β : ℝ) (n : ℕ) (z : ℂ) :
    ‖c * exp (I * β * ((n : ℂ) + 1) * z)‖ =
      ‖c‖ * Real.exp (-β * (n+1:ℝ) * z.im) := by
  rw [norm_mul, norm_exp]
  simp [mul_re, mul_im]

theorem waves_analytic (hb : 0 < b) (s : WavesSummable a b) :
    AnalyticOnNhd ℂ (waves a b) {z : ℂ | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  have op : IsOpen {w : ℂ | z.im/2 < w.im} := isOpen_lt continuous_const continuous_im
  have der : DifferentiableOn ℂ (waves a b) {w : ℂ | z.im/2 < w.im} := by
    refine differentiableOn_tsum_of_summable_norm
      (F := fun n w => a n * exp (I * b * ((n : ℂ) + 1) * w))
      (s _ (half_pos hz)) (fun n => ?_) op ?_
    · fun_prop
    intro n w hw
    rw [norm_wave]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hw)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  exact der.analyticOnNhd op z (half_lt_self hz)

theorem waves_per {h : ℝ} (hh : b*h = 2*Real.pi) (z : ℂ) :
    waves a b (z+h) = waves a b z := by
  apply tsum_congr
  intro n
  have he : I * b * ((n : ℂ)+1) * h = ((n+1:ℕ) : ℂ) * (2 * Real.pi * I) := by
    have e := congrArg ofReal hh
    push_cast at e ⊢
    rw [← e]
    ring
  rw [mul_add, he, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]

theorem scaled_limit (hb : 0 < b) (s : WavesSummable a b) (k : ℕ)
    (hz : ∀ n : ℕ, n + 1 < k → a n = 0) :
    Tendsto (fun y : ℝ => exp (b * (k : ℂ) * y) * waves a b (I * y))
      atTop (𝓝 (∑' n : ℕ, if n+1 = k then a n else 0)) := by
  let F (y : ℝ) (n : ℕ) := a n * (Real.exp ((b*k - b*(n+1:ℝ))*y) : ℂ)
  have e (y : ℝ) : exp (b * (k : ℂ) * y) * waves a b (I * y) = ∑' n, F y n := by
    rw [waves, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [F]
    rw [ofReal_exp, mul_left_comm, ← exp_add]
    push_cast
    congr 2
    linear_combination b * ((n:ℂ)+1) * y * I_sq
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence ((s 1 zero_lt_one).mul_left
    (Real.exp (b*k))) ?_ ?_
  · intro n
    rcases lt_trichotomy (n+1) k with lt|eq|gt
    · simp [F, hz _ lt, lt.ne]
    · subst k
      simp [F]
    · have hk : (k:ℝ) < n+1 := by exact_mod_cast gt
      have neg : b*k - b*(n+1:ℝ) < 0 := sub_neg.mpr (by gcongr)
      have l := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg neg)
      simpa [F, Function.comp_def, gt.ne'] using
        ((continuous_ofReal.tendsto _).comp l).const_mul (a n)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy n
  dsimp [F]
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases low : n + 1 < k
  · simp [hz n low]
  have hn : (k : ℝ) ≤ n+1 := by exact_mod_cast le_of_not_gt low
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have neg : b*k - b*(n+1:ℝ) ≤ 0 := sub_nonpos.mpr (by gcongr)
  linarith [mul_le_mul_of_nonpos_left hy neg]

theorem waves_nonconstant (hb : 0 < b) (s : WavesSummable a b)
    (nz : ∃ n, a n ≠ 0) :
    ∃ u ∈ Metric.ball (0 : ℂ) 1, waves a b (I+u) ≠ waves a b I := by
  by_contra! bad
  have cv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt imLm.isLinear 0
  have eq := (waves_analytic hb s).eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => waves a b I) analyticOnNhd_const cv.isPreconnected
    (show I ∈ {z : ℂ | 0 < z.im} by simp) (by
      filter_upwards [Metric.ball_mem_nhds I zero_lt_one] with z hz
      simpa using bad (z-I) (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  have van : waves a b I = 0 := by
    have e := scaled_limit hb s 0 (by simp)
    simp at e
    exact tendsto_nhds_unique (tendsto_const_nhds (x := waves a b I)) (e.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact eq (show I * (y:ℂ) ∈ {z : ℂ | 0 < z.im} by simpa)))
  have vanish (m : ℕ) : a m = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have e := scaled_limit hb s (m+1) (fun n hn => ih n (Nat.lt_of_succ_lt_succ hn))
      rw [tsum_eq_single m (by intro n hn; simp [hn])] at e
      simp only [↓reduceIte] at e
      exact tendsto_nhds_unique (e.congr' (f₂ := fun _ => 0) (by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
        rw [eq (show I * (y:ℂ) ∈ {z : ℂ | 0 < z.im} by simpa), van, mul_zero]))
        tendsto_const_nhds
  exact nz.elim fun n hn => hn (vanish n)

theorem waves_line {c : Bool → ℕ → ℂ} (hb : 0 < b) (s : WavesSummable (c true) b)
    (nz : ∃ n, c true n ≠ 0) : FourierLine (fun i => waves (c i) b) := by
  have hol := waves_analytic hb s
  refine ⟨?_, waves_nonconstant hb s nz, ?_⟩
  · intro u hu
    have im : -(1:ℝ) < u.im := (abs_lt.mp
      (lt_of_le_of_lt (abs_im_le_norm u) (by simpa [Metric.mem_ball] using hu))).1
    have pos : I + u ∈ {z : ℂ | 0 < z.im} := by simp; linarith
    exact (hol _ pos).comp (f := fun z => I+z) (analyticAt_const.add analyticAt_id)
  intro t
  exact (hol (I+t) (by simp)).continuousAt.comp (f := fun z => I+z)
    (continuousAt_const.add continuousAt_id)

theorem Data.valid.nonzero {h : ℝ} {d : Data} (hd : d.valid h) : ∃ n, d.a n ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,⟨s,hs,ne⟩,series,_⟩ := hd
  by_contra! bad
  exact ne ((series s hs).unique (by simp [bad]))

#print axioms waves_line
#print axioms Data.valid.nonzero
end
end KPR
