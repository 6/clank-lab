import Waves
import Decay
import Drift
import Boundary

namespace KPR
noncomputable section
open Filter Topology

variable {h b : ℝ} {d : Data} {a : Bool → ℕ → ℂ}

theorem Data.valid.weighted (hd : d.valid h) :
    Summable (fun n => ‖d.a n‖ * ((n:ℝ)+1) ^ ((-9:ℝ)/8)) := by
  obtain ⟨_,_,_,_,_,_,_,series,_⟩ := hd
  refine (series (Complex.ofReal (9/8)) (by rw [Complex.ofReal_re]; norm_num)).summable.norm.congr ?_
  intro n
  rw [norm_div, Complex.norm_cpow_real, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity),
    neg_div, Real.rpow_neg (by positivity), div_eq_mul_inv]

def paired (a : Bool → ℕ → ℂ) (b : ℝ) : Pair := fun i => waves (a i) b
def integrated (a : Bool → ℕ → ℂ) (b : ℝ) : Pair :=
  fun i => waves (fun n => a i n / ((b : ℂ) * ((n:ℂ)+1))) b

theorem Data.valid.wave_bounds (hd : d.valid h) (hb : 0 < b)
    (eq : ∀ i n, ‖a i n‖ = ‖d.a n‖) :
    FourierLine (paired a b) ∧ ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ), 0 < z.im →
      ‖paired a b i z‖ ≤ A * z.im ^ ((-9:ℝ)/8) ∧
      ‖integrated a b i z‖ ≤ A * z.im ^ ((-1:ℝ)/8) := by
  obtain ⟨A, ha, sums⟩ := positive_frequency_decay _ (fun _ => norm_nonneg _) b hb hd.weighted
  refine ⟨waves_line hb ?_ ?_, A, ha, ?_⟩
  · intro y hy
    simp_rw [eq]
    exact (sums y hy).1
  · obtain ⟨n, hn⟩ := hd.nonzero
    exact ⟨n, norm_ne_zero_iff.mp (by rw [eq]; exact norm_ne_zero_iff.mpr hn)⟩
  intro i z hz
  obtain ⟨s₁, b₁, s₂, b₂⟩ := sums _ hz
  have den (n : ℕ) : ‖(b : ℂ) * ((n:ℂ)+1)‖ = b*((n:ℝ)+1) := by
    rw [norm_mul, Complex.norm_of_nonneg hb.le, ← Complex.ofReal_natCast,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  constructor
  · unfold paired waves
    apply le_trans (norm_tsum_le_tsum_norm ?_)
    · simp_rw [norm_wave, eq]
      exact b₁
    simp_rw [norm_wave, eq]
    exact s₁
  unfold integrated waves
  apply le_trans (norm_tsum_le_tsum_norm ?_)
  · simp_rw [norm_wave, norm_div, den, eq]
    exact b₂
  simp_rw [norm_wave, norm_div, den, eq]
  exact s₂

/-- Size conditions only on the original residue, with a bound on its derivative
at scale sqrt(y). No bound on its normalized difference assumed. -/
def LocalPole (h : ℝ) (P : Pair) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (t : ℝ) (w : ℕ → ℂ),
    Window (cuspCenter h ∘ j) w t →
    ∃ B M : ℝ, ∀ᶠ n in atTop,
      ‖P false (cuspCenter h (j n))‖ ≤ B * (cuspCenter h (j n)).im ^ ((-3 : ℝ)/4) ∧
      ∀ u ∈ segment ℝ (cuspCenter h (j n)) (w n),
        DifferentiableAt ℂ (P false) u ∧
        ‖deriv (P false) u‖ ≤ M * (cuspCenter h (j n)).im ^ ((-5 : ℝ)/4)

theorem LocalPole.limit {P : Pair} (p : LocalPole h P) (hh : 0 < h) : PolarLimit h P := by
  intro j hj t w win
  obtain ⟨B, M, bounds⟩ := p j hj t w win
  obtain ⟨D, _, near⟩ := win
  refine pole_drift_of_near (z := cuspCenter h ∘ j) (w := w) (D := D) (t := t)
    (fun n => cuspCenter_pos _ _) ((cuspCenter_small hh).comp hj) ?_
    (bounds.mono fun _ hn => hn.1) (bounds.mono fun _ hn => hn.2)
  exact near.mono fun _ hn => pole_near_of_normalized (cuspCenter_pos _ _) hn

theorem integrated_tail {C : Phase} {P : Pair} {A K B : ℝ} (ha : 0 < A) (hk : 0 < K)
    (bounds : ∀ (i : Bool) (z : ℂ), 0 < z.im →
      ‖integrated a b i z‖ ≤ A * z.im ^ ((-1:ℝ)/8))
    (tail : ∀ (i : Bool) (z : ℂ), 0 < z.im → ‖z‖ ≤ B →
      ‖paired a b i z - invertLead C (paired a b) i z - P i z‖ ≤
        K * (1 + ‖integrated a b (!i) (-1/z)‖)) :
    ∀ (i : Bool) (z : ℂ), 0 < z.im → ‖z‖ ≤ B →
      ‖paired a b i z - invertLead C (paired a b) i z - P i z‖ ≤
        K * (1+A) * (1 + (-1/z).im ^ ((-1:ℝ)/8)) := by
    intro i z hz hB
    have sz : 0 < (-1/z).im := by
      have nz : z ≠ 0 := fun e => by simp [e] at hz
      rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hz (Complex.normSq_pos.mpr nz)
    apply (tail i z hz hB).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk.le
    linarith [bounds (!i) _ sz, Real.rpow_pos_of_pos sz ((-1:ℝ)/8)]

structure MellinEstimate (h : ℝ) (d : Data) (b : ℝ) (a : Bool → ℕ → ℂ)
    (C : Phase) (P : Pair) : Prop where
  freq : 0 < b ∧ b * h = 2 * Real.pi
  same : ∀ i n, ‖a i n‖ = ‖d.a n‖
  unit : ∀ i j, ‖C i j‖ = 1
  localPole : LocalPole h P
  polar : ∀ B : ℝ, 1 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ),
    0 < z.im → 1 / B ≤ |z.re| → ‖z‖ ≤ 2*B → ‖P i z‖ ≤ A
  tail : ∀ B : ℝ, 1 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ (i : Bool) (z : ℂ),
    0 < z.im → ‖z‖ ≤ B →
    ‖paired a b i z - invertLead C (paired a b) i z - P i z‖ ≤
      A * (1 + ‖integrated a b (!i) (-1/z)‖)

theorem MellinEstimate.analytic {C : Phase} {P : Pair}
    (m : MellinEstimate h d b a C P) (hd : d.valid h) :
    Transfer h (normalize (paired a b)) (boundaryPhase C) ∧
    Nonempty (Expansion h (normalize (paired a b))) := by
  obtain ⟨lineData, A, ha, bounds⟩ := hd.wave_bounds m.freq.1 m.same
  have inv : InversionBound h (paired a b) C P := by
    refine ⟨m.unit, fun _ z => waves_per m.freq.2 z,
      ⟨A, ha, fun i z hz => (bounds i z hz).1⟩, m.polar, ?_⟩
    intro B hb
    obtain ⟨K, hk, tail⟩ := m.tail B hb
    refine ⟨K*(1+A), by positivity, ?_⟩
    exact integrated_tail ha hk (fun i z hz => (bounds i z hz).2) tail
  exact ⟨inv.compact.transfer, ⟨(inv.localFormula hd.1 lineData
    (m.localPole.limit hd.1)).expansion hd.1⟩⟩

structure BoundsInputs : Prop where
  mellin : ∀ (h : ℝ) (d : Data), d.valid h → ∃ b a C P, MellinEstimate h d b a C P
  words : ∀ (h : ℝ), 0 < h → ∀ n : ℕ,
    0 < h * |(col h n).2| → h * |(col h n).2| < 1 → SparseReturns h

theorem main_of_bounds (i : BoundsInputs) : Claim := by
  refine main_of_sparse ⟨?_, i.words⟩
  intro h d hd
  obtain ⟨b,a,C,P,m⟩ := i.mellin h d hd
  exact ⟨_,_,m.analytic hd⟩

#print axioms MellinEstimate.analytic
#print axioms main_of_bounds
end
end KPR
