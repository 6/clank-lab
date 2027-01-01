import NBody.Tides
import NBody.Change

/-!
# Work on the corrected binding energy

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

/-- The distance `ℓ = v ^ (-2/α)` at which the potential has size `v²`. -/
def len (v : ℝ) : ℝ := v ^ (-(2/α))

lemma len_pos {v : ℝ} (hv : 0 < v) : 0 < len v := Real.rpow_pos_of_pos hv _

lemma len_rpow {v : ℝ} (hv : 0 < v) : len v ^ (-α) = v^2 := by
  rw [len, ← Real.rpow_mul hv.le, neg_mul_neg, div_mul_cancel₀ _ α_pos.ne', Real.rpow_ofNat]

lemma mul_len_rpow {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) : (c*len v) ^ (-α) = c ^ (-α) * v^2 := by
  rw [Real.mul_rpow hc (len_pos hv).le, len_rpow hv]

variable {ι : Type*} [Fintype ι]

def work (w : ι → ℝ) (y u : ι → Space) : ℝ := ∑ i, w i * (‖u i‖ * ‖y i‖ ^ (-(α+3)))

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def externalForce (x : Space) (y : ι → Space) : Space :=
  ∑ i, w i • m.perturbation x (y i)

def bias (x : Space) (y : ι → Space) : ℝ :=
  ∑ i, w i * m.correction x (y i)

def transfer (x : Space) (y u : ι → Space) : ℝ :=
  ∑ i, w i * ⟪m.residual x (y i),u i⟫

lemma corrected_deriv {x v : ℝ → Space} {y : ℝ → ι → Space} {u : ι → Space} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (u i) t)
    (hn : x t ≠ 0) (hn' : ∀ i, y t i ≠ 0) (hxy : ∀ i, ‖x t‖ ≤ ‖y t i‖/2) :
    HasDerivAt (fun s => m.energy (x s) (v s) + m.bias w (x s) (y s))
      (m.transfer w (x t) (y t) u) t := by
  have he := m.energy_deriv hx hv hn
  have hb := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (m.correction_deriv hx (hy i) (hn' i) (hxy i)).const_mul (w i))
  convert he.add hb using 1
  · rfl
  simp only [externalForce, transfer, sum_inner, real_inner_smul_left, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bias_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} {D : ℝ} (hd : 0 < D)
    (hxy : ‖x‖ ≤ D/2) (hy : ∀ i, D ≤ ‖y i‖) :
    |m.bias w x y| ≤ (∑ i, w i) * (m.total * (320 * D ^ (-(α+2)) * ‖x‖^2)) := by
  unfold bias
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hy i
  have h := m.correction_bound (norm_pos_iff.mp (hd.trans_le hi)) (hxy.trans (by gcongr))
  rw [abs_mul, abs_of_nonneg (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have ha := α_pos
  refine h.trans (mul_le_mul_of_nonneg_left ?_ m.total_pos.le)
  have := Real.rpow_le_rpow_of_nonpos hd hi (by linarith : -(α+2) ≤ 0)
  gcongr

lemma transfer_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} (u : ι → Space)
    {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i, ‖x‖ ≤ ‖y i‖/2) :
    |m.transfer w x y u| ≤ (2304*m.total*r^2) * work w y u := by
  unfold work transfer
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]
  have he : |⟪m.residual x (y i),u i⟫| ≤ ‖m.residual x (y i)‖ * ‖u i‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (m.residual x (y i)) (u i)
  calc
    _ ≤ w i * ((m.total * (2304 * ‖y i‖ ^ (-(α+3)) * ‖x‖^2)) * ‖u i‖) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
        (m.residual_bound (hy i) (hxy i)) (norm_nonneg _))) (hw i)
    _ ≤ w i * ((m.total * (2304 * ‖y i‖ ^ (-(α+3)) * r^2)) * ‖u i‖) := by
      have := m.total_pos
      have := hw i
      gcongr
    _ = _ := by ring

lemma radius_of_binding {x v : Space} {E : ℝ} (hE : 0 < E)
    (h : m.energy x v ≤ -E) : ‖x‖ ≤ (m.a*m.b/E) ^ (1/α) := by
  have ha := α_pos
  have hab : 0 < m.a*m.b := mul_pos m.ha m.hb
  have he := (le_add_of_nonneg_left (mul_nonneg (half_pos m.μ_pos).le (sq_nonneg ‖v‖))).trans h
  rcases eq_or_ne x 0 with rfl | hn
  · rw [norm_zero]; positivity
  have hp := norm_pos_iff.mpr hn
  rw [newton, mul_neg, neg_le_neg_iff, Real.rpow_neg hp.le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at he
  rw [one_div, Real.le_rpow_inv_iff_of_pos hp.le (by positivity) ha]
  exact (le_div_iff₀' hE).mpr he

end PairMass

variable {ι : Type*} [Fintype ι]

lemma continuous_work {w : ι → ℝ} {y u : ℝ → ι → Space} {s : Set ℝ}
    (hy : ∀ i, ContinuousOn (fun t => y t i) s)
    (hu : ∀ i, ContinuousOn (fun t => u t i) s)
    (hn : ∀ t ∈ s, ∀ i, y t i ≠ 0) : ContinuousOn (fun t => work w (y t) (u t)) s := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul ((hu i).norm.mul ((hy i).norm.rpow_const
    (fun t ht => Or.inl (norm_ne_zero_iff.mpr (hn t ht i)))))

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def hardRadius : ℝ := (2*(m.a*m.b)) ^ (1/α)

lemma hardRadius_pos : 0 < m.hardRadius :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (mul_pos m.ha m.hb)) _

lemma hard_bound {v : ℝ} (hv : 0 < v) {x z : Space}
    (h : m.energy x z ≤ -(v^2/2)) : ‖x‖ ≤ m.hardRadius*len v := by
  refine (m.radius_of_binding (by positivity) h).trans_eq ?_
  have hab : 0 < m.a*m.b := mul_pos m.ha m.hb
  rw [hardRadius, len, show -(2/α) = (-2)*(1/α) by ring, Real.rpow_mul hv.le,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [Real.rpow_neg hv.le, Real.rpow_ofNat]
  field_simp

lemma hard_bias (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2)) ≤ 1/8)
    {x : Space} {y : ι → Space} (hx : ‖x‖ ≤ m.hardRadius*len v)
    (hy : ∀ i, A*len v ≤ ‖y i‖) : |m.bias w x y| ≤ v^2/8 := by
  have hl := len_pos hv
  have hh : ‖x‖ ≤ A*len v/2 := hx.trans (by rw [mul_div_right_comm A]; gcongr)
  refine (m.bias_bound w hw (by positivity) hh hy).trans ?_
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have ht := m.total_pos
  calc
    _ ≤ (∑ i, w i) * (m.total * (320 * (A*len v) ^ (-(α+2)) * (m.hardRadius*len v)^2)) := by
      gcongr
    _ = ((∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2))) *
        (len v ^ (-(α+2)) * len v^2) := by
      rw [Real.mul_rpow ha.le hl.le]; ring
    _ = ((∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2))) * v^2 := by
      rw [← len_rpow hv, ← rpow_shift hl α 2, Nat.cast_ofNat]
    _ ≤ (1/8)*v^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

/-- All external masses enter the work integral linearly. This includes
the case where one of them is itself part of a second close pair. -/
theorem crossing_work (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2)) ≤ 1/8)
    {a b : ℝ} (hab : a ≤ b) {x z : ℝ → Space} {y u : ℝ → ι → Space}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t) t)
    (hz : ∀ t ∈ Icc a b,
      HasDerivAt z (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => y s i) (u t i) t)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, x t ≠ 0) (hd : ∀ t ∈ Icc a b, ∀ i, A*len v ≤ ‖y t i‖)
    (he : ∀ t ∈ Icc a b, m.energy (x t) (z t) ≤ -(v^2/2))
    (he₁ : m.energy (x a) (z a) = -(v^2/2)) (he₂ : m.energy (x b) (z b) = -(v^2)) :
    v^2/len v^2 ≤ (9216 * m.total * m.hardRadius^2) * ∫ t in a..b, work w (y t) (u t) := by
  have hl := len_pos hv
  let F (t : ℝ) := m.energy (x t) (z t) + m.bias w (x t) (y t)
  have hr t ht := m.hard_bound hv (he t ht)
  have hb t ht := m.hard_bias w hw hv ha h₁ h₂ (hr t ht) (hd t ht)
  have low : v^2/4 ≤ ‖F b - F a‖ := by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (neg_le_abs _)
    unfold F
    rw [he₁,he₂]
    linarith [(abs_le.mp (hb a (left_mem_Icc.mpr hab))).1,
      (abs_le.mp (hb b (right_mem_Icc.mpr hab))).2]
  have hny : ∀ t ∈ Icc a b, ∀ i, y t i ≠ 0 :=
    fun t ht i => norm_pos_iff.mp (lt_of_lt_of_le (mul_pos ha (len_pos hv)) (hd t ht i))
  have hc := continuous_work (w := w)
    (fun i t ht => (hy t ht i).continuousAt.continuousWithinAt) hu hny
  have high : ‖F b - F a‖ ≤ ∫ t in a..b,
      (2304*m.total*(m.hardRadius*len v)^2)*work w (y t) (u t) := by
    apply change_le_integral hab (continuousOn_const.mul hc)
    intro t ht
    have hh : ∀ i, ‖x t‖ ≤ ‖y t i‖/2 := by
      intro i
      refine (hr t ht).trans (le_trans ?_ (div_le_div_of_nonneg_right (hd t ht i) (by norm_num)))
      rw [mul_div_right_comm A]
      gcongr
    refine ⟨_,m.corrected_deriv w (hx t ht) (hz t ht) (hy t ht) (hn t ht) (hny t ht) hh,?_⟩
    rw [Real.norm_eq_abs]
    exact m.transfer_bound w hw (u t) (hr t ht) (hny t ht) hh
  rw [intervalIntegral.integral_const_mul] at high
  have h := low.trans high
  have hl := len_pos hv
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

end PairMass
/-- The two size requirements in the crossing bound hold simultaneously
above a fixed threshold for each choice of masses. -/
theorem PairMass.eventually_large (m : PairMass) (w : ι → ℝ) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ m.hardRadius ≤ A/2 ∧
      (∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2)) ≤ 1/8 := by
  have hlim : Tendsto (fun A : ℝ => (∑ i, w i) * (m.total * (320 * A ^ (-(α+2)) * m.hardRadius^2)))
      atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show 0 < α+2 by linarith [α_pos])
    simpa using ((h.const_mul 320).mul_const (m.hardRadius^2)).const_mul m.total
      |>.const_mul (∑ i, w i)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*m.hardRadius),
    hlim.eventually_le_const (show (0:ℝ) < 1/8 by norm_num)] with A hA hB hC
  exact ⟨hA,by linarith,hC⟩


end NBody
