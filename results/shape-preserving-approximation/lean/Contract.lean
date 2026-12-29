import SeedSpace
import WavePrimitive

/- Contract the argument of a nonnegative jet to widen its zero interval.
   A positive perturbation away from that interval supplies a uniform margin. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KLPS

lemma bump_one (b : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : |x| ≤ b.rIn) : b x = 1 :=
  b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)

lemma bump_zero (b : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : b.rOut ≤ |x|) : b x = 0 :=
  b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)

lemma bump_flat (b : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : b.rOut < |x|) (j : ℕ) :
    iteratedDeriv j (b : Fn) x = 0 := by
  have h : (b : Fn) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact bump_zero b (le_of_lt hy)
  rw [h.iteratedDeriv_eq, iteratedDeriv_const]
  simp

variable {q : ℕ} {t : ℝ}

lemma Space.smooth_coord (a : Space q) (k : ℕ) :
    ContDiffOn ℝ ∞ (extI (a.val k)) I := by
  have jets (j : ℕ) : EqOn (D j (extI (a.val k))) (extI (a.val (k+j))) I := by
    induction j with
    | zero => intro x _; simp [D]
    | succ j ih =>
      intro x hx
      rw [D, iteratedDerivWithin_succ, ← Nat.add_assoc]
      exact ((a.step (k+j) x hx).congr ih (ih hx)).derivWithin (uniqueI _ hx)
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := ⊤) uniqueI).mpr
  exact ⟨fun j _ => (extI_cont _).continuousOn.congr (jets j),
    fun j _ x hx => ((a.step (k+j) _ hx).congr (jets j) (jets j hx)).differentiableWithinAt⟩

def marginBump : ContDiffBump (0 : ℝ) := ⟨3/64, 1/16, by norm_num, by norm_num⟩
def margin : Fn := fun x => 1 - marginBump x

lemma margin_global : Global margin := contDiff_const.sub marginBump.contDiff

def outer (ht : t < 1) : ContDiffBump (0 : ℝ) :=
  ⟨1, 1+(1-t)/2, by norm_num, by linarith⟩

def contract (a : Space q) (t : ℝ) : Fn :=
  if h : 1/2 < t ∧ t < 1 then fun x =>
    outer h.2 x * (extI (a.val q) (t*x) + (1-t) * margin x)
  else 0

lemma contracted_interior {x : ℝ} (ht : 1/2 < t ∧ t < 1)
    (hx : |x| ≤ (outer ht.2).rOut) : I ∈ 𝓝 (t*x) := by
  have h : |t*x| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith [ht.1] : 0 < t)]
    refine (mul_le_mul_of_nonneg_left hx (by linarith [ht.1] : 0 ≤ t)).trans_lt ?_
    change t * (1+(1-t)/2) < 1
    nlinarith [ht.2]
  exact Icc_mem_nhds (abs_lt.mp h).1 (abs_lt.mp h).2

lemma contract_global (a : Space q) (t : ℝ) : Global (contract a t) := by
  rw [contract]
  split
  next ht =>
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : |x| ≤ (outer ht.2).rOut
    · have h := (a.smooth_coord q).contDiffAt (contracted_interior ht hx)
      exact (outer ht.2).contDiff.contDiffAt.mul
        ((h.comp x (contDiffAt_const.mul contDiffAt_id)).add
          (contDiffAt_const.mul margin_global.contDiffAt))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    rw [bump_zero _ (le_of_lt hy), zero_mul]
  exact contDiff_const

lemma contract_on (a : Space q) (ht : 1/2 < t ∧ t < 1) {x : ℝ} (hx : x ∈ I) :
    contract a t x = extI (a.val q) (t*x) + (1-t) * margin x := by
  rw [contract, dite_eq_left ht, bump_one (outer ht.2) (abs_le.mpr hx), one_mul]

lemma contract_jet (a : Space q) (ht : 1/2 < t ∧ t < 1) (j : ℕ) :
    EqOn (iteratedDeriv j (contract a t)) (fun x =>
      t^j * extI (a.val (q+j)) (t*x) + (1-t)*iteratedDeriv j margin x) I := by
  induction j with
  | zero =>
    intro x hx
    simpa using contract_on a ht hx
  | succ j ih =>
    intro x hx
    have hi := contracted_interior ht ((abs_le.mpr hx).trans (outer ht.2).rIn_lt_rOut.le)
    have h := (a.step (q+j) _ (mem_of_mem_nhds hi)).hasDerivAt hi
    have hd := ((h.comp x ((hasDerivAt_id' x).const_mul t)).const_mul (t^j)).add
      ((margin_global.step j x).const_mul (1-t))
    have hd' := hd.hasDerivWithinAt.congr ih (ih hx)
    rw [← ((contract_global a t).step j x).hasDerivWithinAt.derivWithin (uniqueI _ hx), hd'.derivWithin (uniqueI _ hx), pow_succ, ← Nat.add_assoc]
    ring

lemma eventually_contract : ∀ᶠ t in 𝓝[<] (1:ℝ), 1/2 < t ∧ t < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    self_mem_nhdsWithin

lemma contract_tendsto (a : Space q) :
    Tendsto (fun t => plot q (contract a t) (contract_global a t)) (𝓝[<] 1) (𝓝 a.val) := by
  apply plot_tendsto a.property
  intro j ε hε
  let F : ℝ × ℝ → ℝ := fun p =>
    p.1^j * extI (a.val (q+j)) (p.1*p.2) + (1-p.1)*iteratedDeriv j margin p.2
  have hc : Continuous F :=
    ((continuous_fst.pow j).mul ((extI_cont _).comp (continuous_fst.mul continuous_snd))).add
      ((continuous_const.sub continuous_fst).mul
        ((margin_global.jet j).continuous.comp continuous_snd))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hc.continuousOn (s := I ×ˢ I))) ε hε
  filter_upwards [eventually_contract,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (1:ℝ) hδ)] with t ht hd x hx
  have ht' : t ∈ I := ⟨by linarith [ht.1], ht.2.le⟩
  have e := h (t,x) ⟨ht',hx⟩ (1,x) ⟨⟨ends,le_rfl⟩,hx⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (Metric.mem_ball.mp hd).le)
  rw [contract_jet a ht j hx]
  simpa [F, Real.dist_eq] using e

structure Seed (g : Fn) where
  smooth : Global g
  nn : ∀ x, 0 ≤ g x
  supp : ∀ x, 2 ≤ |x| → g x = 0
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/128
  gap : ∀ x, |x| ≤ radius + 2*δ → g x = 0
  margin : ∀ x ∈ I, 1/16 ≤ |x| → δ ≤ g x

def contract_seed (a : Space q) (ht : 1/2 < t ∧ t < 1) : Seed (contract a t) where
  smooth := contract_global a t
  nn x := by
    have he (y : ℝ) : 0 ≤ extI (a.val q) y := by
      have h := a.property.2.2.1 (projIcc _ _ ends y)
      rw [extI_apply] at h
      exact h
    rw [contract, dite_eq_left ht]
    exact mul_nonneg (outer ht.2).nonneg ((he _).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr marginBump.le_one))))
  supp x hx := by
    have h : (outer ht.2).rOut ≤ |x| := by
      change 1+(1-t)/2 ≤ |x|
      linarith [ht.1]
    rw [contract, dite_eq_left ht, bump_zero _ h, zero_mul]
  δ := (1-t)/256
  pos := by linarith [ht.2]
  small := by linarith [ht.1]
  gap x hx := by
    unfold radius at hx
    have h : |t*x| ≤ radius := by
      rw [abs_mul, abs_of_pos (by linarith [ht.1] : 0 < t)]
      refine (mul_le_mul_of_nonneg_left hx (by linarith [ht.1] : 0 ≤ t)).trans ?_
      unfold radius
      nlinarith [ht.2]
    have hz := a.property.2.2.2 ⟨t*x, abs_le.mp
      (h.trans (by norm_num [radius] : radius ≤ 1))⟩ h
    change extI (a.val q) (t*x) = 0 at hz
    have hx' : x ∈ I := abs_le.mp (by linarith [ht.1] : |x| ≤ 1)
    have hx'' : |x| ≤ marginBump.rIn := by change |x| ≤ 3/64; linarith [ht.1]
    rw [contract_on a ht hx', hz, margin, bump_one _ hx'']
    ring
  margin x hx hx' := by
    rw [contract_on a ht hx, margin, bump_zero marginBump hx']
    have hi := contracted_interior ht ((abs_le.mpr hx).trans (outer ht.2).rIn_lt_rOut.le)
    have h : 0 ≤ extI (a.val q) (t*x) := a.property.2.2.1 ⟨t*x,mem_of_mem_nhds hi⟩
    linarith [ht.2]

lemma seed_exists {V : Set Tower} (ho : IsOpen V) {a : Space q} (ha : a.val ∈ V) :
    ∃ (g : Fn) (hg : Seed g), plot q g hg.smooth ∈ V := by
  obtain ⟨t,ht,hv⟩ := (eventually_contract.and ((contract_tendsto a).eventually
    (ho.eventually_mem ha))).exists
  exact ⟨_,contract_seed a ht,hv⟩

end KLPS

#print axioms KLPS.seed_exists
