import Reduction
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! The sign input for the two-root reduction. We work over ℝ for the
intermediate value theorem and count roots over ℂ with multiplicity. -/

namespace HJ.AltSign

open Polynomial ComplexConjugate

noncomputable section

private def inside (p : ℝ[X]) : Multiset ℂ :=
  (p.map Complex.ofRealHom).roots.filter fun z => ‖z‖ < 1

private lemma norm_lt_one (x : ℝ) :
    ‖(x : ℂ)‖ < 1 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  rfl

private lemma cross {p : ℝ[X]} (hl : p.eval (-1) < 0) (hr : 0 < p.eval 1) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x = 0 :=
  intermediate_value_Ioo (neg_le_self zero_le_one) p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p.eval (-1)) (p.eval 1) from ⟨hl, hr⟩)

private lemma nonzero {p : ℝ[X]} (hr : 0 < p.eval 1) : p ≠ 0 := by
  rintro rfl
  simp at hr

/-- Remove exactly one occurrence of an interior real root. -/
private lemma remove {p : ℝ[X]} (hr : 0 < p.eval 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (he : p.eval x = 0) :
    ∃ q : ℝ[X], 0 < q.eval 1 ∧ p.eval (-1) = (-1 - x) * q.eval (-1) ∧
      (inside p).card = 1 + (inside q).card := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from he)
  have hne : p.map Complex.ofRealHom ≠ 0 := map_ne_zero (nonzero hr)
  rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hr
  refine ⟨q, pos_of_mul_pos_right hr (sub_nonneg.mpr hx.2.le), ?_, ?_⟩
  · rw [hq, eval_mul, eval_sub, eval_X, eval_C]
  · unfold inside
    rw [hq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      Complex.ofRealHom_eq_coe] at hne ⊢
    rw [roots_mul hne, roots_X_sub_C, Multiset.filter_add, Multiset.filter_singleton,
      ite_eq_left ((norm_lt_one x).mpr hx), Multiset.card_add, Multiset.card_singleton]

/-- The only root left in the disk is fixed by conjugation. -/
private lemma single {p : ℝ[X]} (hr : 0 < p.eval 1) (hc : (inside p).card = 1) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x = 0 := by
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
  have hmem : z ∈ inside p := by rw [hz]; exact Multiset.mem_singleton.mpr rfl
  obtain ⟨hroot, hnorm⟩ := Multiset.mem_filter.mp hmem
  have hne : p.map Complex.ofRealHom ≠ 0 := map_ne_zero (nonzero hr)
  have he : eval z (p.map Complex.ofRealHom) = 0 := (mem_roots hne).mp hroot
  have hcj : conj z ∈ inside p := by
    refine Multiset.mem_filter.mpr ⟨(mem_roots hne).mpr ?_, by rwa [Complex.norm_conj]⟩
    change eval (conj z) (p.map Complex.ofRealHom) = 0
    have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      ext r
      exact Complex.conj_ofReal r
    rw [eval_map] at he ⊢
    rw [← hcomp, ← hom_eval₂, he, map_zero]
  rw [hz, Multiset.mem_singleton] at hcj
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp hcj
  refine ⟨x, (norm_lt_one x).mp hnorm, ?_⟩
  change eval (Complex.ofRealHom x) (p.map Complex.ofRealHom) = 0 at he
  rwa [eval_map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at he

private lemma left_pos {p : ℝ[X]} (hr : 0 < p.eval 1) (hl : p.eval (-1) ≠ 0)
    (hc : (inside p).card = 2) : 0 < p.eval (-1) := by
  by_contra! hn
  have hneg := lt_of_le_of_ne hn hl
  obtain ⟨x, hx, he⟩ := cross hneg hr
  obtain ⟨q, hq, hleft, hcard⟩ := remove hr hx he
  rw [hleft] at hneg
  have hpos := pos_of_mul_neg_right hneg (sub_nonpos.mpr hx.1.le)
  obtain ⟨y, hy, hf⟩ := single hq (by omega)
  obtain ⟨r, hr', hleft', hcard'⟩ := remove hq hy hf
  rw [hleft'] at hpos
  have hneg' := neg_of_mul_pos_right hpos (sub_nonpos.mpr hy.1.le)
  obtain ⟨z, hz, hg⟩ := cross hneg' hr'
  obtain ⟨s, _, _, hcard''⟩ := remove hr' hz hg
  omega

/-- The sign field of `HJ.Inputs`. Only the constant coefficient and
nonnegativity of the coefficients are needed to get positivity at 1. -/
theorem sign : ∀ n a, binary (n+1) a → a n = 1 → two n a → 0 < alt n a := by
  rintro n a ha _ ⟨hunit, hcount⟩
  let p : ℝ[X] := ∑ i ∈ Finset.range (n+1), C (a i : ℝ) * X^i
  have hp : p.map Complex.ofRealHom = pol n a := by
    simp [p, pol, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  have hr : 0 < p.eval 1 := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply Finset.sum_pos'
    · intro i hi
      rcases ha.2 i (Finset.mem_range.mp hi) with h | h <;> simp [h]
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp [ha.1]⟩
  have hl : p.eval (-1) ≠ 0 := by
    intro he
    apply hunit (Complex.ofRealHom (-1)) (by simp)
    rw [← hp, eval_map_apply, he, map_zero]
  have hc : (inside p).card = 2 := by rwa [inside, hp]
  have he : p.eval (-1) = (alt n a : ℝ) := by
    simp [p, eval_finsetSum, alt, mul_comm]
  have h := left_pos hr hl hc
  rw [he] at h
  exact_mod_cast h

end

end HJ.AltSign
