import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/- Baire reduction. Density supplies the analytic inputs.
   Lean 4.34.0 with mathlib 5ed2965256430c3649e86755f9576b54eca72435. -/

noncomputable section
open Set
namespace KLPS

abbrev I := Icc (-1 : ℝ) 1
abbrev Fn := ℝ → ℝ
abbrev Poly := Polynomial ℝ
def val (p : Poly) : Fn := fun x => p.eval x
def D (r : ℕ) (f : Fn) := iteratedDerivWithin r f I
def Shape (q : ℕ) (f : Fn) := ∀ x ∈ I, 0 ≤ D q f x
def Smooth (f : Fn) := ∀ j : ℕ, ContDiffOn ℝ j f I
def Near (f : Fn) (p : Poly) (b : ℝ) := ∀ x ∈ I, |f x - val p x| ≤ b
def bounds (n : ℕ) (test : Fn → Prop) (f : Fn) : Set ℝ :=
  {b | ∃ p : Poly, p.natDegree < n ∧ test (val p) ∧ Near f p b}
def con (q n : ℕ) (f : Fn) := sInf (bounds n (Shape q) f)
def free (r n : ℕ) (f : Fn) := sInf (bounds (n - r) (fun _ => True) (D r f))

def Claim (q : ℕ) : Prop :=
  ∃ f : Fn, Smooth f ∧ Shape q f ∧ ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧
    ∀ k : ℕ, ∃ n : ℕ, k + q < n ∧ ∀ r ∈ Finset.Icc 1 k,
      (n : ℝ)^q * free r n f < B r * ((n : ℝ)^r * con q n f)

/-- The error scale e and linear functional L include the same factor c_q.
    signal and leak concern unrestricted polynomials. cost uses positivity. -/
structure Stage (q k n : ℕ) (A : ℕ → ℝ) (f : Fn) where
  e : ℝ
  pos : 0 < e
  proxy : Poly
  deg : proxy.natDegree < n
  L : Poly →ₗ[ℝ] ℝ
  signal : e / 3 ≤ L proxy
  leak : ∀ p : Poly, p.natDegree < n → Near f p e → |L (p - proxy)| ≤ e / 12
  cost : ∀ p : Poly, p.natDegree < n → Shape q (val p) → Near f p e → L p ≤ e / 8
  approx : ∀ r ∈ Finset.Icc 1 k, (n : ℝ)^q * free r n f ≤ A r * ((n : ℝ)^r * e)

variable {X : Type} [TopologicalSpace X]

structure Inputs (q : ℕ) (F : X → Fn) (A : ℕ → ℝ) : Prop where
  smooth : ∀ x, Smooth (F x)
  shape : ∀ x, Shape q (F x)
  coeff : ∀ r, 0 ≤ A r
  con_cont : ∀ n, q < n → Continuous (fun x => con q n (F x))
  free_cont : ∀ r n, 0 < r → r < n → Continuous (fun x => free r n (F x))
  local_stage : ∀ (k : ℕ) (U : Set X), IsOpen U → U.Nonempty →
    ∃ x ∈ U, ∃ n : ℕ, k + q < n ∧ Nonempty (Stage q k n A (F x))

private theorem lower {q k n : ℕ} {A : ℕ → ℝ} {f : Fn}
    (S : Stage q k n A f) (hf : Smooth f) : S.e ≤ con q n f := by
  apply le_csInf
  · obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image (hf 0).continuousOn.abs
    refine ⟨b, 0, ?_, ?_, ?_⟩
    · simpa using (Nat.zero_le _).trans_lt S.deg
    · intro x _
      have vz : val 0 = (fun _ => 0) := by ext z; simp [val]
      rw [vz, D, iteratedDerivWithin_const]
      simp
    · intro x hx
      simpa [val] using (show |f x| ≤ b from hb ⟨x, hx, rfl⟩)
  · rintro b ⟨p, hp, hq, hb⟩
    by_contra! h
    have hnear : Near f p S.e := fun x hx => (hb x hx).trans h.le
    have hleak := (abs_le.mp (S.leak p hp hnear)).1
    rw [map_sub] at hleak
    linarith [S.pos, S.signal, S.cost p hp hq hnear]

variable [BaireSpace X] [Nonempty X]

theorem main_of_inputs {q : ℕ} {F : X → Fn} {A : ℕ → ℝ}
    (H : Inputs q F A) : Claim q := by
  let B : ℕ → ℝ := fun r => A r + 1
  have hB (r) : 0 < B r := add_pos_of_nonneg_of_pos (H.coeff r) zero_lt_one
  let good (n r : ℕ) : Set X :=
    {x | (n : ℝ)^q * free r n (F x) < B r * ((n : ℝ)^r * con q n (F x))}
  let U (k : ℕ) : Set X := ⋃ n : ℕ, ⋃ (_ : k + q < n), ⋂ r ∈ Finset.Icc 1 k, good n r
  have ho (k) : IsOpen (U k) := by
    apply isOpen_iUnion
    intro n
    apply isOpen_iUnion
    intro hn
    apply isOpen_biInter_finset
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    exact isOpen_lt (continuous_const.mul (H.free_cont r n hr₁ (by omega)))
      (continuous_const.mul (continuous_const.mul (H.con_cont n (by omega))))
  have hd (k) : Dense (U k) := by
    apply dense_iff_inter_open.mpr
    intro V hV hne
    obtain ⟨x, hx, n, hn, ⟨S⟩⟩ := H.local_stage k V hV hne
    refine ⟨x, hx, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, ?_⟩⟩⟩
    refine mem_iInter.mpr fun r => mem_iInter.mpr fun hr => ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp := S.pos
    calc
      _ ≤ A r * ((n : ℝ)^r * S.e) := S.approx r hr
      _ < B r * ((n : ℝ)^r * S.e) :=
        mul_lt_mul_of_pos_right (lt_add_one (A r)) (by positivity)
      _ ≤ B r * ((n : ℝ)^r * con q n (F x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (lower S (H.smooth x)) (by positivity)) (hB r).le
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨F x, H.smooth x, H.shape x, B, hB, ?_⟩
  intro k
  obtain ⟨n, h⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
  obtain ⟨hn, hg⟩ := mem_iUnion.mp h
  exact ⟨n, hn, fun r hr => mem_iInter.mp (mem_iInter.mp hg r) hr⟩

/-- Problem 9 in denominator-free form, with one function even across r. -/
def OP9 (q : ℕ) : Prop :=
  ∃ f : Fn, Smooth f ∧ Shape q f ∧ ∀ r : ℕ, q ≤ r → ∀ M N : ℕ,
    ∃ n : ℕ, max r N < n ∧ (M : ℝ) * free r n f < (n : ℝ)^r * con q n f

theorem op9_of_claim {q : ℕ} (hq : 0 < q) (h : Claim q) : OP9 q := by
  obtain ⟨f, hf, hs, B, hB, h⟩ := h
  refine ⟨f, hf, hs, ?_⟩
  intro r hr M N
  obtain ⟨j, hj⟩ := exists_nat_gt (B r * M)
  obtain ⟨n, hn, hn'⟩ := h (max r N + j)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hfree : 0 ≤ free r n f := by
    apply Real.sInf_nonneg
    rintro b ⟨p, _, _, hnear⟩
    exact (abs_nonneg _).trans (hnear 0 (by simp [I]))
  have hscale : B r * M ≤ (n : ℝ)^q :=
    hj.le.trans ((show (j : ℝ) ≤ n by exact_mod_cast (show j ≤ n by omega)).trans
      (le_self_pow₀ hn1 hq.ne'))
  refine ⟨n, by omega, ?_⟩
  apply lt_of_mul_lt_mul_left _ (hB r).le
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hscale hfree).trans_lt
    (hn' r (Finset.mem_Icc.mpr ⟨hq.trans_le hr, by omega⟩))

theorem op9_of_inputs {q : ℕ} {F : X → Fn} {A : ℕ → ℝ}
    (hq : 0 < q) (H : Inputs q F A) : OP9 q :=
  op9_of_claim hq (main_of_inputs H)

#print axioms main_of_inputs
#print axioms op9_of_inputs
end KLPS
