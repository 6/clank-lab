import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finsupp.Fintype
import Geometry
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.AlgebraicClosure

/-!
Here we need only countability, coordinates, roots and the height.
Compare the Lean code for *The Euclidean plane is not five-colorable* (reference 8 in the paper), `PlaneSpectrum/Basic.lean`, lines 9–27 and 53–58
(0364b3e0), for the base ℚ instead of ℚ(H). -/
noncomputable section
open Complex Polynomial Graham.Axes Graham.Germs
open scoped ComplexConjugate
namespace Graham.Height
def base (H : ℝ) := IntermediateField.adjoin ℚ ({(H:ℂ)} : Set ℂ)
def plane (H : ℝ) := (algebraicClosure (base H) ℂ).toSubfield

variable (H : ℝ)
theorem base_countable : Countable (base H) := by
  have : Countable ℚ[X] := Function.Injective.countable (Polynomial.toFinsuppIso ℚ).injective
  apply Set.Countable.to_subtype
  refine (Set.countable_range (fun p : ℚ[X] × ℚ[X] =>
    aeval (H:ℂ) p.1 / aeval (H:ℂ) p.2)).mono ?_
  intro z hz
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (α := (H:ℂ)) z).mp hz
  exact ⟨(p,q),h.symm⟩

theorem mem {z : ℂ} : z ∈ plane H ↔ IsAlgebraic (base H) z := mem_algebraicClosure_iff

theorem countable_plane : Countable (plane H) := by
  let := base_countable H
  apply Set.Countable.to_subtype
  exact (Algebraic.countable (base H) ℂ).mono fun _ h => (mem H).mp h

lemma height : (H:ℂ) ∈ plane H := by
  let a : base H := ⟨H,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  exact (algebraicClosure (base H) ℂ).algebraMap_mem a

lemma real_base (z : base H) : conj (z:ℂ) = z := by
  obtain ⟨z,h⟩ := z
  change conj z = z
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => simp only [Set.mem_singleton_iff] at hx; rw [hx,conj_ofReal]
  | algebraMap x => simp
  | add x y _ _ a b => rw [map_add,a,b]
  | inv x _ a => rw [map_inv₀,a]
  | mul x y _ _ a b => rw [map_mul,a,b]

lemma roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z^n ∈ plane H) : z ∈ plane H :=
  (mem H).mpr (IsAlgebraic.of_pow hn ((mem H).mp hz))

theorem closed : Closed (plane H) where
  i := roots H (n := 2) (by decide) (by rw [I_sq]; exact (plane H).neg_mem (plane H).one_mem)
  star := by
    intro z hz
    let c : ℂ →ₐ[base H] ℂ := { conj with commutes' := real_base H }
    exact (mem H).mpr (((mem H).mp hz).algHom c)
  root := by
    intro x hx
    rcases le_total 0 x with h | h
    · apply roots H (n := 2) (by decide)
      rwa [← ofReal_pow,Real.sq_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos h,ofReal_zero]
      exact (plane H).zero_mem

theorem coordinates (z : ℂ) :
    z ∈ plane H ↔ (z.re:ℂ) ∈ plane H ∧ (z.im:ℂ) ∈ plane H := by
  refine ⟨fun h => ⟨(closed H).real h,(closed H).imag h⟩,fun h => ?_⟩
  simpa using (plane H).add_mem h.1 ((plane H).mul_mem h.2 (closed H).i)

/-- Every positive power map on K is onto, even for transcendental H. -/
theorem unit_root {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : UnitIn (plane H) z) :
    ∃ u, UnitIn (plane H) u ∧ u ^ n = z := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  refine ⟨u,⟨roots H hn (h.symm ▸ hz.1),?_⟩,h⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,h,hz.2,one_pow]

#print axioms countable_plane
#print axioms closed
#print axioms unit_root
end Graham.Height
