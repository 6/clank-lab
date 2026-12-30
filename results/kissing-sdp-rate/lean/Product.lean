import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Components of the proposed lift. These results do not assert the analytic input,
the existence of a pair density, or the feasibility of an actual hierarchy. -/
open MeasureTheory

namespace ProductWitness

/-- The two cases giving the support-function estimate in the separation argument.
`good` is absolute mass on the allowed set, `bad` on its complement and `tail`
the signed integral over the complement. -/
theorem support_estimate {good bad tail ε budget : ℝ}
    (hg : 0 ≤ good) (ht : tail ≤ bad) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hb : 0 ≤ budget)
    (h : budget ≤ good + bad → 2 * bad ≤ ε * (good + bad)) :
    -budget ≤ ε * good - tail := by
  by_cases q : budget ≤ good + bad
  · have hbad : bad ≤ ε * good := by
      by_cases z : bad ≤ 0
      · exact z.trans (mul_nonneg he hg)
      nlinarith [h q, mul_nonneg (sub_nonneg.mpr he') (le_of_not_ge z)]
    linarith
  · linarith [mul_nonneg he hg]


/-- Simultaneous moment bounds from support estimates on each linear combination.
Apply with S the finite moment image of the weak-star compact box. -/
theorem finite_separation {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hc : Convex ℝ S) (hk : IsCompact S) {h : ℝ} (hh : 0 ≤ h)
    (hs : ∀ a : ι → ℝ, ∃ x ∈ S, -h * (∑ i, |a i|) ≤ ∑ i, a i * x i) :
    ∃ x ∈ S, ∀ i, |x i| ≤ h := by
  classical
  let T := Set.Icc (fun _ : ι => -h) (fun _ => h)
  by_contra hn
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    exact hn ⟨x, hx, fun i => abs_le.mpr ⟨ht.1 i, ht.2 i⟩⟩
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed hc hk
    (convex_Icc _ _) isClosed_Icc hd
  let a : ι → ℝ := fun i => f (Pi.single i 1)
  have repr : ∀ x : ι → ℝ, f x = ∑ i, a i * x i := by
    intro x
    calc
      f x = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have he : (Pi.single i (x i) : ι → ℝ) = x i • (Pi.single i 1 : ι → ℝ) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [he, map_smul, smul_eq_mul, mul_comm]
  let y : ι → ℝ := fun i => if 0 ≤ a i then -h else h
  have hy : y ∈ T := by
    constructor <;> intro i <;> dsimp [y] <;> split <;> linarith
  have ey : f y = -h * (∑ i, |a i|) := by
    rw [repr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [y]
    split
    · rename_i hpos
      rw [abs_of_nonneg hpos, mul_comm]
    · rename_i hneg
      rw [abs_of_neg (lt_of_not_ge hneg)]
      ring
  obtain ⟨x,hx,he⟩ := hs a
  rw [← repr, ← ey] at he
  exact (not_lt_of_ge he) ((hu x hx).trans (huv.trans (hv y hy)))

open scoped RealInnerProductSpace
theorem spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T J : E →L[ℝ] E) {ρ : ℝ} (h : ‖T-J‖ ≤ ρ) (x y : E) :
    |⟪x, T y⟫ - ⟪x, J y⟫| ≤ ρ * ‖x‖ * ‖y‖ := by
  rw [← inner_sub_right, ← sub_apply]
  calc
    _ ≤ ‖x‖ * ‖(T-J) y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (ρ * ‖y‖) := mul_le_mul_of_nonneg_left
      (((T-J).le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- Elementary finite control of the product density at growing levels. -/
theorem product_control {C t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t) (hu : C ≤ 1+t)
    (q : ℕ) (hq : q*t ≤ 1/2) : C^q * (1-q*t) ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast at hq ⊢
    have hq' : (q : ℝ)*t ≤ 1/2 := by linarith
    have hx : C * (1-((q : ℝ)+1)*t) ≤ 1-(q : ℝ)*t := by
      calc
        _ ≤ (1+t) * (1-((q : ℝ)+1)*t) := by
          apply mul_le_mul_of_nonneg_right hu
          linarith
        _ ≤ _ := by nlinarith only [show 0 ≤ ((q : ℝ)+1)*t^2 by positivity]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hc _)).trans (ih hq')

theorem smallness {C L ρ ε h : ℝ} {q : ℕ}
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hr : 0 ≤ ρ) (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hh' : h ≤ 1/2) (hu : C*(1-h) ≤ 1+ε) (hr' : ρ*(1-h) ≤ h)
    (hm : L*h ≤ 1/4) (hq : (q : ℝ)*(ε+h) ≤ 1/4) :
    L*ρ*C^q ≤ 1 := by
  have hu' : C ≤ 1+2*(ε+h) := by
    by_cases hC : C ≤ 1
    · linarith
    nlinarith only [hu, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hC)) (sub_nonneg.mpr hh')]
  have hr'' : ρ ≤ 2*h := by nlinarith only [hr', mul_nonneg hr (sub_nonneg.mpr hh')]
  have hq' := product_control hc (by positivity) hu' q (by linarith)
  have hpow : C^q ≤ 2 := by
    nlinarith only [hq', mul_nonneg (pow_nonneg hc q) (sub_nonneg.mpr hq)]
  have hsmall : L*ρ ≤ 1/2 := by linarith only [mul_le_mul_of_nonneg_left hr'' hl,hm]
  exact (mul_le_mul hsmall hpow (pow_nonneg hc q) (by norm_num)).trans (by norm_num)

/-- Quadratic form after disintegration at any finite anchor.
`pair` is the moment for two new, distinct points. The hypothesis `hpair`
is the spectral lower bound on the specific weighted test function. -/
theorem anchored {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w f : X → ℝ) (L ρ K a pair : ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hsmall : L * ρ * K ≤ 1)
    (hi : Integrable (fun x => w x * (f x)^2) μ)
    (hi' : Integrable (fun x => (w x * f x)^2) μ)
    (hpair : (∫ x, w x * f x ∂μ)^2 - ρ * (∫ x, (w x * f x)^2 ∂μ) ≤ pair) :
    0 ≤ a^2 + 2*a*L*(∫ x, w x * f x ∂μ) +
        L*(∫ x, w x * (f x)^2 ∂μ) + L^2 * pair := by
  have hnorm : (∫ x, (w x * f x)^2 ∂μ) ≤ K * (∫ x, w x * (f x)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hi' (hi.const_mul K)
    intro x
    change (w x * f x)^2 ≤ K * (w x * (f x)^2)
    have hh := mul_le_mul_of_nonneg_right (hw x).2 (mul_nonneg (hw x).1 (sq_nonneg (f x)))
    nlinarith only [hh]
  have hpos : 0 ≤ ∫ x, w x * (f x)^2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hw x).1 (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_left hpair (sq_nonneg L)
  have hn := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg L) hρ)
  have hs := mul_nonneg (mul_nonneg hL (sub_nonneg.mpr hsmall)) hpos
  linarith only [hp, hn, hs, sq_nonneg (a + L * (∫ x, w x * f x ∂μ))]

end ProductWitness
