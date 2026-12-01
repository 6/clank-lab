import PadicCircuits.CircuitJacobian
import PadicCircuits.GaleLine
import PadicCircuits.GaleFactors

/-! The uniform odd-prime bound for nonsingular phase-one roots of Laurent circuits. -/

noncomputable section
open scoped Classical
namespace LocalFewnomial

open Matrix

/-- The uniform bound for the original n equations with n+2 monomials. -/
theorem uniformOddCircuitBound : UniformOddCircuitBound := by
  intro p _ hp n _ F S hS
  obtain hS0 | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · simp [hS0]
  obtain ⟨hphase₀, hroot₀, hdet₀⟩ := hS x₀ hx₀
  have hnz₀ (j) := (hphase₀ j).1
  obtain ⟨t, hC, hE⟩ := F.exists_commonMinor_pivot hnz₀ hroot₀ hdet₀
  obtain ⟨β, ht, hrel⟩ := exists_circuit_relation F.exponentDiff t hE
  let Y := F.normalizedPoint
  let u (x) := Y x t
  obtain ⟨q, d, hd, hCd, hline⟩ := exists_coefficient_line F.normalizedCoefficient t hC (Y x₀)
  have hy (x) (hx : x ∈ S) (i) : Y x i = q i + d i * u x := by
    apply hline
    funext j
    apply add_left_cancel (a := F.coefficient j 0)
    exact (F.normalized_eq_zero (hS x hx).1 (hS x hx).2.1 j).trans
      (F.normalized_eq_zero hphase₀ hroot₀ j).symm
  have hphas (x) (hx : x ∈ S) (i) : PhaseOne (q i + d i * u x) := by
    rw [← hy x hx i]
    exact F.phaseOne_normalizedPoint (hS x hx).1 i
  have hprod (x) (hx : x ∈ S) : ∏ i, (q i + d i * u x) ^ β i = 1 := by
    simp_rw [← hy x hx]
    exact product_of_circuit_relation _ _ hrel x (fun j => ((hS x hx).1 j).1)
  have hlog : ∑ i, (β i : ℚ_[p]) * d i / (q i + d i * u x₀) ≠ 0 := by
    simp_rw [← hy x₀ hx₀]
    exact circuit_log_ne_zero F.normalizedCoefficient F.exponentDiff t hE β ht hrel (Y x₀) d
      (fun i => (F.phaseOne_normalizedPoint hphase₀ i).1) hd hCd
      (F.det_normalizedJacobian_ne_zero hnz₀ hroot₀ hdet₀)
  have hinj : Set.InjOn u (S : Set (Fin n → ℚ_[p])) := by
    intro x hx y hy' hxy
    apply eq_of_monomial_rows_eq_of_minor hp F.exponentDiff t.succAbove hE (hS x hx).1 (hS y hy').1
    intro i
    exact (hy x hx i).trans ((congrArg (fun z => q i + d i * z) hxy).trans (hy y hy' i).symm)
  have hp' : 2 < p := by
    have h₂ := (Fact.out : p.Prime).two_le
    obtain ⟨a, ha⟩ := hp
    omega
  have hbound := GaleFactors.phase_affine_bound q d β hp' (u x₀) (fun i => (hphas x₀ hx₀ i).1) hlog
    (S.image u) (by rintro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv; exact hphas x hx)
    (by rintro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv; exact hprod x hx)
  rw [Finset.card_image_of_injOn hinj] at hbound
  simpa only [Nat.mul_add, Nat.mul_one] using hbound

end LocalFewnomial
