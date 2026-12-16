import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

namespace Marin.Explicit
noncomputable section
open PowerSeries

abbrev Index := ℤ × ℤ
abbrev Bi := AddMonoidAlgebra ℤ Index
def mono (a b : ℤ) : Bi := AddMonoidAlgebra.single (a,b) 1

variable {F : Type} [Field F] [CharZero F] (m : F)
def freq (x : Index) : F := x.1 - x.2 * m / 3
def exponential (c : F) := rescale c (exp F)

theorem distinct (hm : ∀ r : ℚ, m ≠ r) : Function.Injective (freq m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [freq] at h
  by_cases e : b = d
  · subst d
    exact Prod.ext (Int.cast_injective (sub_left_inj.mp h)) rfl
  exfalso
  apply hm ((a - (c : ℚ)) * 3 / (b - (d : ℚ)))
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_ofNat]
  apply (eq_div_iff (sub_ne_zero.mpr (Int.cast_injective.ne e))).2
  have he : (3 : F) ≠ 0 := by norm_num
  calc
    _ = ((a : F) - c - ((a : F) - b * m / 3 - (c - d * m / 3))) * 3 := by
      field_simp; ring
    _ = _ := by rw [h]; ring

def expMon : Multiplicative Index →* PowerSeries F where
  toFun x := exponential (freq m x.toAdd)
  map_one' := by simp [freq, exponential]
  map_mul' := by
    intro x y
    simp only [exponential, exp_mul_exp_eq_exp_add, freq, show (x * y).toAdd = x.toAdd + y.toAdd from rfl,
      Prod.fst_add, Prod.snd_add, Int.cast_add]
    congr 2
    ring

def substitute : Bi →+* PowerSeries F :=
  (AddMonoidAlgebra.lift ℤ Index (PowerSeries F) (expMon m)).toRingHom

theorem subst_mono (a b : ℤ) :
    substitute m (mono a b) = exponential (a - b*m/3) := by
  unfold substitute mono
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem moments (p : Bi) (h : substitute m p = 0) (n : ℕ) :
    ∑ i ∈ p.support, (p i : F) * freq m i ^ n = 0 := by
  have hh := congrArg (coeff F n) h
  rw [substitute, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_apply, Finsupp.sum] at hh
  change coeff F n (∑ i ∈ p.support, p i • exponential (freq m i)) =
    coeff F n 0 at hh
  have hc : coeff F n (exp F) ≠ 0 := by
    rw [coeff_exp, map_ne_zero_iff _ (algebraMap ℚ F).injective]
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  apply mul_right_cancel₀ hc
  rw [zero_mul, Finset.sum_mul]
  simp only [map_sum, map_zsmul] at hh
  simp only [map_sum, map_zero, map_zsmul, zsmul_eq_mul,
    exponential, coeff_rescale, mul_assoc] at hh ⊢
  exact hh

theorem subst_inj (hm : ∀ r : ℚ, m ≠ r) : Function.Injective (substitute m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  let e := (Fintype.equivFin p.support).symm
  have hz : (fun j => (p (e j) : F)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      ((distinct m hm).comp (Subtype.val_injective.comp e.injective))
    intro i
    simp only [Function.comp_apply]
    rw [Fintype.sum_equiv e (fun j => (p (e j) : F) * freq m (e j) ^ i.val) (fun x : p.support => (p x : F) * freq m x ^ i.val)
      (fun _ => rfl)]
    exact (Finset.sum_attach p.support (fun x => (p x : F) * freq m x ^ i.val)).trans
      (moments m p hp _)
  ext x
  by_cases hx : x ∈ p.support
  · have h := congrFun hz (e.symm ⟨x,hx⟩)
    simpa using h
  · simpa only [Finsupp.mem_support_iff, not_ne_iff] using hx

end
end Marin.Explicit
