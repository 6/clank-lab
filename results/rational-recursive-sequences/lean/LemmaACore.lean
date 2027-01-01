import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Order.Minimal

/-!
# Lemma A, algebraic core

We use a denominator-cleared form of generic freeness. Order the monomials in a finite
presentation by generators. Keep a monomial if no nonzero scalar multiple of its image
belongs to the span of the earlier images. The kept images are linearly independent.
Dickson's lemma gives finitely many minimal discarded monomials under divisibility.
The product of their leading coefficients suffices to reduce every monomial, allowing
powers of this product as denominators.

For the contraction assertion, clear both expansions by the same power. Comparing a
coordinate outside the prime gives the required fraction in the base ring.
-/

open Submodule

namespace LemmaACore

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

section Independence

variable {ι W : Type*} [LinearOrder W] (w : ι → W) (v : ι → B)

/-- An index at which a relation can end with a nonzero coefficient. -/
def dependentAt (A : Type*) [CommRing A] [Algebra A B] (i : ι) : Prop :=
  ∃ a : A, a ≠ 0 ∧ a • v i ∈ span A (v '' {j | w j < w i})

/-- A nonzero relation among the retained vectors would have a last term. -/
theorem retained_independent (hw : Function.Injective w) :
    LinearIndependent A (fun i : {i // ¬ dependentAt w v A i} => v i.val) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra h
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image c.support (fun i => w i.val)
    (Finsupp.support_nonempty_iff.mpr h)
  apply i.property
  refine ⟨c i, Finsupp.mem_support_iff.mp hi, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hi] at hc
  rw [eq_neg_of_add_eq_zero_left hc]
  apply neg_mem
  apply sum_mem
  intro j hj
  obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
  apply smul_mem
  apply subset_span
  exact ⟨j.val, lt_of_le_of_ne (hmax j hj') (fun he => hne (Subtype.ext (hw he))), rfl⟩

end Independence

/-- Clearing powers of one fixed denominator is compatible with taking spans. -/
theorem clear_span (s : A) (N : Submodule A B) {S : Set B}
    (h : ∀ x ∈ S, ∃ n : ℕ, s ^ n • x ∈ N) {x : B} (hx : x ∈ span A S) :
    ∃ n : ℕ, s ^ n • x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    refine ⟨n + m, ?_⟩
    rw [smul_add]
    exact N.add_mem (by rw [add_comm, pow_add, mul_smul]; exact N.smul_mem _ hn)
      (by rw [pow_add, mul_smul]; exact N.smul_mem _ hm)
  | smul a x _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, by rw [smul_comm]; exact N.smul_mem _ hn⟩

section Reduction

variable {σ : Type*} (m : MonomialOrder σ) (v : (σ →₀ ℕ) → B)
  (hmul : ∀ i j, v (i + j) = v i * v j)

include hmul in
/-- Multiplication by a monomial translates a reduction to every multiple. -/
theorem translate {i : σ →₀ ℕ} {a : A}
    (ha : a • v i ∈ span A (v '' {j | m.toSyn j < m.toSyn i})) (d : σ →₀ ℕ) :
    a • v (i + d) ∈ span A (v '' {j | m.toSyn j < m.toSyn (i + d)}) := by
  let f := LinearMap.mulRight A (v d)
  have h : f (a • v i) ∈ (span A (v '' {j | m.toSyn j < m.toSyn i})).map f :=
    ⟨_, ha, rfl⟩
  rw [map_span, map_smul] at h
  rw [hmul]
  refine span_mono ?_ h
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  refine ⟨j + d, ?_, hmul j d⟩
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_lt_add_left hj _

variable [Finite σ] [IsDomain A]

include hmul in
/-- Dickson's lemma makes the list of necessary leading coefficients finite. -/
theorem uniform_reduction :
    ∃ s : A, s ≠ 0 ∧ ∀ i, dependentAt m.toSyn v A i →
      s • v i ∈ span A (v '' {j | m.toSyn j < m.toSyn i}) := by
  classical
  let P := dependentAt m.toSyn v A
  let D := {i | Minimal P i}
  have hanti : IsAntichain (· ≤ ·) D := by
    intro i hi j hj hij hle
    exact hij (le_antisymm hle (hj.2 hi.1 hle))
  let _ : Fintype D := (WellQuasiOrderedLE.finite_of_isAntichain hanti).fintype
  have hD : ∀ i : D, dependentAt m.toSyn v A i.val := fun i => i.property.1
  unfold dependentAt at hD
  choose a ha hrel using hD
  refine ⟨∏ i : D, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), ?_⟩
  intro i hi
  obtain ⟨j, hji, hj⟩ := exists_minimal_le_of_wellFoundedLT P i hi
  let k : D := ⟨j, hj⟩
  obtain ⟨d, rfl⟩ := exists_add_of_le hji
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ k)
  rw [hb, mul_comm, mul_smul]
  exact smul_mem _ b (translate m v hmul (hrel k) d)

include hmul in
/-- The independent monomials span after clearing powers of one denominator. -/
theorem clear_monomials :
    ∃ s : A, s ≠ 0 ∧ ∀ i, ∃ n : ℕ, s ^ n • v i ∈
      span A (Set.range fun j : {j // ¬ dependentAt m.toSyn v A j} => v j.val) := by
  classical
  obtain ⟨s, hs, hred⟩ := uniform_reduction (A := A) m v hmul
  refine ⟨s, hs, ?_⟩
  intro i
  induction i using (InvImage.wf m.toSyn wellFounded_lt).induction with
  | h i ih =>
    by_cases hi : dependentAt m.toSyn v A i
    · have h := clear_span (S := v '' {j | m.toSyn j < m.toSyn i}) s
        (span A (Set.range fun j : {j // ¬ dependentAt m.toSyn v A j} => v j.val))
        (fun _ ⟨j, hj, he⟩ => he ▸ ih j hj) (hred i hi)
      obtain ⟨n, hn⟩ := h
      exact ⟨n + 1, by rw [pow_succ, mul_smul]; exact hn⟩
    · exact ⟨0, by rw [pow_zero, one_smul]; exact subset_span ⟨⟨i, hi⟩, rfl⟩⟩

end Reduction

/-- Generic freeness in denominator-cleared form. No Noetherian hypothesis is needed. -/
theorem exists_independent_clear [IsDomain A] [h : Algebra.FiniteType A B] :
    ∃ s : A, s ≠ 0 ∧ ∃ (ι : Type) (u : ι → B), LinearIndependent A u ∧
      ∀ x : B, ∃ n : ℕ, s ^ n • x ∈ span A (Set.range u) := by
  obtain ⟨r, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let v : (Fin r →₀ ℕ) → B := fun i => f (MvPolynomial.monomial i 1)
  have hmul : ∀ i j, v (i + j) = v i * v j := by
    intro i j
    simp only [v, ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  have hspan : span A (Set.range v) = ⊤ := by
    have he := congrArg (Submodule.map f.toLinearMap)
      (MvPolynomial.basisMonomials (Fin r) A).span_eq
    rw [map_span, ← Set.range_comp, MvPolynomial.coe_basisMonomials, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf] at he
    exact he
  let m : MonomialOrder (Fin r) := MonomialOrder.lex
  obtain ⟨s, hs, hmon⟩ := clear_monomials (A := A) m v hmul
  refine ⟨s, hs, _, _, retained_independent m.toSyn v m.toSyn.injective, ?_⟩
  intro x
  apply clear_span s _ (S := Set.range v)
  · rintro _ ⟨i, rfl⟩
    exact hmon i
  · rw [hspan]
    exact mem_top

/-- Comparing coefficients in two expansions with the same denominator suffices.
The coordinate of the denominator outside the prime can be used without division. -/
theorem contract {ι : Type*} (u : ι → B) (hu : LinearIndependent A u)
    {s : A} (hclear : ∀ x : B, ∃ n : ℕ, s ^ n • x ∈ span A (Set.range u))
    (q : Ideal B) [hq : q.IsPrime] (hs : algebraMap A B s ∉ q)
    (a t : A) (b c : B) (hc : c ∉ q) (he : algebraMap A B a * c = algebraMap A B t * b) :
    ∃ a' t' : A, t' ∉ q.comap (algebraMap A B) ∧ a * t' = t * a' := by
  obtain ⟨n, hn⟩ := hclear c
  obtain ⟨m, hm⟩ := hclear b
  have hcn : s ^ (n + m) • c ∈ span A (Set.range u) := by
    rw [add_comm, pow_add, mul_smul]
    exact smul_mem _ _ hn
  have hbm : s ^ (n + m) • b ∈ span A (Set.range u) := by
    rw [pow_add, mul_smul]
    exact smul_mem _ _ hm
  rw [← Finsupp.range_linearCombination] at hcn hbm
  obtain ⟨C, hC⟩ := hcn
  obtain ⟨D, hD⟩ := hbm
  have he' : a • C = t • D := by
    apply hu
    rw [map_smul, map_smul, hC, hD, smul_comm a, smul_comm t]
    exact congrArg (fun z : B => s ^ (n + m) • z) (by simpa only [Algebra.smul_def] using he)
  have hcoord : ∃ i, C i ∉ q.comap (algebraMap A B) := by
    by_contra! hall
    have hnot : s ^ (n + m) • c ∉ q := by
      rw [Algebra.smul_def, map_pow]
      exact hq.mul_notMem (fun h => hs (hq.mem_of_pow_mem _ h)) hc
    apply hnot
    rw [← hC, Finsupp.linearCombination_apply, Finsupp.sum]
    apply q.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact q.mul_mem_right _ (Ideal.mem_comap.mp (hall i))
  obtain ⟨i, hi⟩ := hcoord
  refine ⟨D i, C i, hi, ?_⟩
  simpa only [Finsupp.smul_apply, smul_eq_mul] using congrArg (fun z : ι →₀ A => z i) he'

end LemmaACore

/-- On one principal open of the base, every fraction regular above a prime is
already regular at the contracted prime. The proof of the displayed implication
works even without injectivity or the nonzero condition on the denominator. -/
theorem lemmaA_core {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (hinj : Function.Injective (algebraMap A B)) :
    ∃ s : A, s ≠ 0 ∧ ∀ (q : Ideal B) [q.IsPrime], algebraMap A B s ∉ q →
      ∀ a t : A, t ≠ 0 →
        (∃ b c : B, c ∉ q ∧ algebraMap A B a * c = algebraMap A B t * b) →
        ∃ a' t' : A, t' ∉ q.comap (algebraMap A B) ∧ a * t' = t * a' := by
  have _ := hinj
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  obtain ⟨s, hs, ι, u, hu, hclear⟩ := LemmaACore.exists_independent_clear (A := A) (B := B)
  refine ⟨s, hs, ?_⟩
  rintro q hq hsq a t _ ⟨b, c, hc, he⟩
  exact LemmaACore.contract u hu hclear q hsq a t b c hc he

#print axioms lemmaA_core
