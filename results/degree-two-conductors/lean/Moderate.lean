import Raw

namespace KPR
open Filter Topology
noncomputable section

/-- Nonnegative sequences with an exponential upper bound. -/
def Moderate (u : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ n, u n ≤ D^(n+1)

namespace Moderate
variable {u v : ℕ → ℝ}

theorem const {A : ℝ} (a : 0 ≤ A) : Moderate (fun _ => A) := by
  refine ⟨fun _ => a, max 1 A, le_max_left _ _, fun n => ?_⟩
  exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero n))

theorem mul (hu : Moderate u) (hv : Moderate v) : Moderate (fun n => u n * v n) := by
  obtain ⟨up,D,hd,hu⟩ := hu
  obtain ⟨vp,E,he,hv⟩ := hv
  refine ⟨fun n => mul_nonneg (up n) (vp n), D*E, one_le_mul_of_one_le_of_one_le hd he, ?_⟩
  intro n
  rw [mul_pow]
  exact mul_le_mul (hu n) (hv n) (vp n) (by positivity)

theorem max (hu : Moderate u) (hv : Moderate v) : Moderate (fun n => Max.max (u n) (v n)) := by
  obtain ⟨up,D,hd,hu⟩ := hu
  obtain ⟨_,E,he,hv⟩ := hv
  refine ⟨fun n => (up n).trans (le_max_left _ _), Max.max D E,
    hd.trans (le_max_left _ _), fun n => max_le ?_ ?_⟩
  · exact (hu n).trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
  exact (hv n).trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)

theorem add (hu : Moderate u) (hv : Moderate v) : Moderate (fun n => u n + v n) := by
  have sum := (Moderate.const (show (0:ℝ) ≤ 2 by norm_num)).mul (hu.max hv)
  obtain ⟨_,D,hd,hs⟩ := sum
  refine ⟨fun n => add_nonneg (hu.1 n) (hv.1 n), D, hd, fun n => le_trans ?_ (hs n)⟩
  dsimp only
  linarith [le_max_left (u n) (v n),le_max_right (u n) (v n)]

theorem rpow (hu : Moderate u) {r : ℝ} (hr : 0 ≤ r) :
    Moderate (fun n => u n ^ r) := by
  obtain ⟨up,D,hd,hu⟩ := hu
  refine ⟨fun n => Real.rpow_nonneg (up n) _, D^r, Real.one_le_rpow hd hr, fun n => ?_⟩
  apply (Real.rpow_le_rpow (up n) (hu n) hr).trans
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]

theorem pow (hu : Moderate u) (r : ℕ) : Moderate (fun n => u n ^ r) := by
  simpa using hu.rpow (show 0 ≤ (r:ℝ) by positivity)

theorem divNeg (hu : Moderate u) (hv : Moderate v) {r : ℝ} (hr : r ≤ 0) :
    Moderate (fun n => u n / v n ^ r) := by
  have eq (n : ℕ) : u n / v n ^ r = u n * v n ^ (-r) := by
    rw [Real.rpow_neg (hv.1 n), div_eq_mul_inv]
  simp_rw [eq]
  exact hu.mul (hv.rpow (neg_nonneg.mpr hr))

theorem compact {L N : ℕ → ℝ} {M : ℝ} (hu : Moderate u) (hm : 0 ≤ M)
    (hl : Moderate L) (hn : Moderate N) :
    Moderate (fun n => compactCost (u n) M (L n) (N n)) := by
  have d := hu.mul (((const (show (0:ℝ) ≤ 2 by norm_num)).mul hu).pow 2)
  have one := const (show (0:ℝ) ≤ 1 by norm_num)
  exact ((hn.mul (one.add (one.divNeg d (by norm_num : (-1:ℝ)/8 ≤ 0)))).add hl).max
    ((const hm).divNeg d (by norm_num : (-9:ℝ)/8 ≤ 0))

theorem normalized (hu : Moderate u) (hv : Moderate v) :
    Moderate (fun n => Real.sqrt (u n) * v n +
      2 * u n ^ 3 * Real.sqrt (u n) * v n) := by
  have s : Moderate (fun n => Real.sqrt (u n)) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact hu.rpow (by norm_num)
  exact (s.mul hv).add ((((const (by norm_num : (0:ℝ) ≤ 2)).mul (hu.pow 3)).mul s).mul hv)
end Moderate

structure GrowingEstimate (h : ℝ) (d : Data) (b : ℝ) (a : Bool → ℕ → ℂ)
    (C : Phase) (P : Pair) : Prop extends MellinEstimate h d b a C P where
  scale : ∀ B : ℕ → ℝ, (∀ n, 1 ≤ B n) → Moderate B →
    ∃ L K : ℕ → ℝ, Moderate L ∧ Moderate K ∧ ∀ n,
      0 < L n ∧ 0 < K n ∧
      (∀ (i : Bool) (z : ℂ), 0 < z.im → 1 / B n ≤ |z.re| → ‖z‖ ≤ 2*B n →
        ‖P i z‖ ≤ L n) ∧
      (∀ (i : Bool) (z : ℂ), 0 < z.im → ‖z‖ ≤ 2*B n →
        ‖paired a b i z - invertLead C (paired a b) i z - P i z‖ ≤
          K n * (1 + ‖integrated a b (!i) (-1/z)‖))

variable {h b : ℝ} {d : Data} {a : Bool → ℕ → ℂ} {C : Phase} {P : Pair}

theorem GrowingEstimate.step (m : GrowingEstimate h d b a C P) (hd : d.valid h)
    {B : ℕ → ℝ} (one : ∀ n, 1 ≤ B n) (mb : Moderate B) :
    ∃ E : ℕ → ℝ, Moderate E ∧ ∀ n, ∀ y : ℝ, 0 < y → y < 1 →
      ∀ i z, Safe (B n) y z →
      ‖normalize (paired a b) i z -
        boundaryPhase C i (side z) * normalize (paired a b) (!i) (-1 / z)‖ ≤ E n * toll y := by
  obtain ⟨_, A, ha, bounds⟩ := hd.wave_bounds m.freq.1 m.same
  obtain ⟨L, K, ml, mk, scale⟩ := m.scale B one mb
  have c := mb.compact ha.le ml (mk.mul (Moderate.const (show 0 ≤ 1+A by positivity)))
  refine ⟨_, mb.normalized c, ?_⟩
  intro n y hy hu i z hz
  obtain ⟨pl, pk, pol, tail⟩ := scale n
  have e := integrated_tail ha pk (fun j w hw => (bounds j w hw).2) tail
  obtain ⟨p, est⟩ := unnormalized_step (one n) ha pl (mul_pos pk (by positivity))
    (fun j w hw => (bounds j w hw).1) pol e
  exact boundary_step m.unit (one n) p hy i z hz (est y hy hu i z hz)

def DirectReturns (h : ℝ) : Prop :=
  ∀ (t : ℝ) (χ : Phase), (∀ i b, ‖χ i b‖ = 1) →
    ∃ (j : ℕ → ℕ) (w : ℕ → ℂ) (B : ℕ → ℝ) (k : ℕ → ℕ),
      Tendsto j atTop atTop ∧ (∀ n, 1 ≤ B n) ∧ Moderate B ∧
      Window (cuspPoint h ∘ j) w t ∧
      (∀ᶠ n in atTop, Path h (B n) (cuspPoint h (j n)).im χ false (cuspPoint h (j n))
        false (w n) 1 (k n)) ∧
      (∀ E : ℕ → ℝ, Moderate E →
        Tendsto (fun n => (k n : ℝ) * (E n * toll (cuspPoint h (j n)).im)) atTop (𝓝 0))

theorem GrowingEstimate.contradiction (m : GrowingEstimate h d b a C P)
    (hd : d.valid h) (ret : DirectReturns h) : False := by
  obtain ⟨⟨unit, per, _⟩, ⟨expansion⟩⟩ := m.toMellinEstimate.analytic hd
  apply expansion.obstructs
  intro t
  obtain ⟨j,w,B,k,hj,one,mb,win,paths,cheap⟩ := ret t _ unit
  obtain ⟨E,me,step⟩ := m.step hd one mb
  refine ⟨j,w,hj,win,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (cheap E me)
  have small := (cuspCenter_small hd.1).comp hj
  filter_upwards [paths, small.eventually_lt tendsto_const_nhds zero_lt_one] with n path hn
  have u := (cost unit per (step n _ (cuspCenter_pos h (j n)) hn) path).2
  simpa only [one_mul, cuspPoint, cuspCenter] using u

structure DirectInputs : Prop where
  mellin : ∀ (h : ℝ) (d : Data), d.valid h → ∃ b a C P, GrowingEstimate h d b a C P
  words : ∀ h : ℝ, 0 < h → ∀ n : ℕ,
    0 < h * |(col h n).2| → h * |(col h n).2| < 1 → DirectReturns h

theorem main_of_direct (i : DirectInputs) : Claim := by
  have iff : ∀ q, Occurs q ↔ Allowed q := by
    intro q
    refine ⟨?_, fun hq => KPR_Lemma6 q (Or.symm hq)⟩
    rintro ⟨h,d,hd,rfl⟩
    by_contra bad
    obtain ⟨n, hn, hu⟩ := small_entry hd.1 bad
    obtain ⟨_, _, _, _, m⟩ := i.mellin h d hd
    exact m.contradiction hd (i.words h hd.1 n hn hu)
  exact ⟨iff, (iff _).mpr plus_allowed, fun h => minus_excluded ((iff _).mp h)⟩

#print axioms GrowingEstimate.contradiction
#print axioms main_of_direct
end
end KPR
