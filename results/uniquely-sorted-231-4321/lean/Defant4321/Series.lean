import Defant4321.Challenge
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

namespace Defant4321
namespace Algebra

abbrev S := PowerSeries ℚ
abbrev B := MvPowerSeries Bool ℚ

noncomputable def x : B := MvPowerSeries.X false
noncomputable def u : B := MvPowerSeries.X true
noncomputable def X : S := PowerSeries.X
noncomputable def lift : S →+* B :=
  (PowerSeries.substAlgHom (R := ℚ) (S := ℚ)
    (PowerSeries.HasSubst.X false)).toRingHom

noncomputable def heightOne (f : B) : S :=
  PowerSeries.mk fun n => MvPowerSeries.coeff
    (Finsupp.single false n + Finsupp.single true 1) f

noncomputable def heightValues (v : S) : Bool → MvPowerSeries Unit ℚ
  | false => X
  | true => v

theorem heightValues_hasSubst (v : S) (hv : v.constantCoeff = 0) :
    MvPowerSeries.HasSubst (heightValues v) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro b
  cases b
  · exact PowerSeries.constantCoeff_X
  · exact hv

noncomputable def atHeight (v : S) (hv : v.constantCoeff = 0) : B →+* S :=
  (MvPowerSeries.substAlgHom (R := ℚ) (S := ℚ) (heightValues_hasSubst v hv)).toRingHom

@[simp] theorem atHeight_x (v : S) (hv) : atHeight v hv x = X :=
  MvPowerSeries.substAlgHom_X _ _

@[simp] theorem atHeight_u (v : S) (hv) : atHeight v hv u = v :=
  MvPowerSeries.substAlgHom_X _ _

@[simp] theorem atHeight_lift (v a : S) (hv) : atHeight v hv (lift a) = a := by
  change MvPowerSeries.substAlgHom (heightValues_hasSubst v hv)
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.X false) a) = a
  rw [MvPowerSeries.substAlgHom_apply,
    congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X false)) a,
    PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X false).const
      (heightValues_hasSubst v hv)]
  change PowerSeries.subst (MvPowerSeries.subst (heightValues v) x) a = a
  rw [x, MvPowerSeries.subst_X (heightValues_hasSubst v hv)]
  exact PowerSeries.X_subst a

def Kernel (f prev : B) : Prop :=
  (u - x * (1 + prev)) * f = x * u * (1 + prev) * (u - lift (heightOne f))

theorem extract_at_root {f prev : B} (h : Kernel f prev)
    {v : S} (hc : v.constantCoeff = 0) (hv : v ≠ 0) (root : X * (1 + atHeight v hc prev) = v) : heightOne f = v := by
  have e := congrArg (atHeight v hc) h
  simp only [map_mul, map_sub, map_add, map_one, atHeight_x, atHeight_u, atHeight_lift] at e
  have z : v * v * (v - heightOne f) = 0 := by
    calc
      _ = (X * v * (1 + atHeight v hc prev)) * (v - heightOne f) := by
        calc
          _ = (X * (1 + atHeight v hc prev)) * v * (v - heightOne f) := by rw [root]
          _ = _ := by ring
      _ = 0 := by rw [← e, root, sub_self, zero_mul]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero hv hv))).symm

noncomputable def V : S := X * PowerSeries.invOfUnit (1 - X^2) 1

theorem V_mul : (1 - X^2) * V = X := by
  have eq : PowerSeries.constantCoeff (1 - X^2) = (↑(1 : ℚˣ) : ℚ) := by simp [X]
  rw [V, mul_left_comm, PowerSeries.mul_invOfUnit _ _ eq, mul_one]

theorem V_ne_zero : V ≠ 0 := by
  intro hv
  have hp := V_mul
  rw [hv, mul_zero] at hp
  exact PowerSeries.X_ne_zero hp.symm

@[simp] theorem V_constant : V.constantCoeff = 0 := by simp [V, X]

theorem kernel_two {f : B} (h : Kernel f (x*u)) :
    f = lift V * u * (1+x*u) := by
  have root : X * (1 + atHeight V V_constant (x * u)) = V := by
    simp only [map_mul, atHeight_x, atHeight_u]
    linear_combination -V_mul
  have vz : (1 - x^2) * lift V = x := by
    have hp := congrArg lift V_mul
    simp only [map_sub, map_one, map_pow, map_mul] at hp
    rw [show lift X = x from PowerSeries.substAlgHom_X _] at hp
    exact hp
  have k : u - x * (1 + x*u) ≠ 0 := by
    intro he
    have hz : (0 : S).constantCoeff = 0 := by simp
    have hs := congrArg (atHeight (0 : S) hz) he
    rw [map_sub, map_zero, map_mul, map_add, map_one, map_mul,
      atHeight_x 0 hz, atHeight_u 0 hz, mul_zero, add_zero, mul_one, zero_sub, neg_eq_zero] at hs
    exact PowerSeries.X_ne_zero hs
  apply mul_left_cancel₀ k
  rw [show (u - x * (1 + x*u)) * f = _ from h, extract_at_root h V_constant V_ne_zero root]
  linear_combination -(u^2 * (1+x*u)) * vz

noncomputable def evenSeries : S →+* S :=
  (PowerSeries.substAlgHom (R := ℚ) (S := ℚ) (PowerSeries.HasSubst.X_pow (by decide : 2 ≠ 0))).toRingHom

@[simp] theorem evenSeries_X : evenSeries X = X^2 := PowerSeries.substAlgHom_X _

noncomputable def rootOf (a : S) : S := X * evenSeries a

theorem rootOf_eq {a : S} (ha : X + a = (1 + X*a)^2) :
    X * (1 + V * rootOf a * (1 + X * rootOf a)) = rootOf a := by
  have even_eq := congrArg evenSeries ha
  simp only [map_add, map_mul, map_one, map_pow, evenSeries_X] at even_eq
  have hd : 1-X^2 ≠ 0 := by
    intro hz
    have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)) hz
    norm_num [X] at hc
  apply mul_left_cancel₀ hd
  unfold rootOf
  linear_combination (-X) * even_eq +
    (X * (X * evenSeries a) * (1 + X * (X * evenSeries a))) * V_mul

theorem kernel_three {f g : B} (h₂ : Kernel g (x*u)) (h₃ : Kernel f g)
    {a : S} (ha : X + a = (1 + X*a)^2) :
    heightOne f = rootOf a := by
  have hv := rootOf_eq ha
  have hv₀ : rootOf a ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul, add_zero, mul_one] at hv
    exact PowerSeries.X_ne_zero hv
  have hvc : (rootOf a).constantCoeff = 0 := by simp [rootOf, X]
  apply extract_at_root h₃ hvc hv₀
  simpa [kernel_two h₂] using hv

end Algebra
end Defant4321


namespace Defant4321

open scoped BigOperators
open Defant4321.Algebra

noncomputable def sequenceSeries : S := PowerSeries.mk fun n => (a056010 n : ℚ)

@[simp] theorem coeff_sequenceSeries (n : Nat) :
    PowerSeries.coeff n sequenceSeries = (a056010 n : ℚ) := PowerSeries.coeff_mk _ _

theorem sequence_equation : X + sequenceSeries = (1 + X*sequenceSeries)^2 := by
  have h : sequenceSeries =
      1 - X + X * (2 * sequenceSeries) + X * (X * (sequenceSeries*sequenceSeries)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | (_ | n)
    · simp [X, a056010]
    · norm_num [X, a056010, PowerSeries.coeff_one, PowerSeries.coeff_X]
    · simp only [X, two_mul, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
        PowerSeries.coeff_succ_X_mul, coeff_sequenceSeries]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Fin.sum_univ_eq_sum_range]
      simp only [coeff_sequenceSeries]
      rw [a056010.eq_3]
      push_cast
      simp [two_mul]
  linear_combination h

theorem coeff_rootOf_odd (k : Nat) :
    PowerSeries.coeff (2*k+1) (rootOf sequenceSeries) = (a056010 k : ℚ) := by
  rw [rootOf, X, PowerSeries.coeff_succ_X_mul]
  rw [show evenSeries sequenceSeries = PowerSeries.subst ((PowerSeries.X : S)^2)
    sequenceSeries from congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow
      (by decide : 2 ≠ 0))) _]
  rw [PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0)]
  have hd : 2 ∣ 2*k := by simp
  have he : (2*k) / 2 = k := by omega
  simp [hd, he]

end Defant4321
