import Clean.Defs

namespace Clean
open Module LinearMap
noncomputable section
universe u v
variable (K : Type u) [Field K] (R : Type v) [Ring R] [Algebra K R]

/-- Right multiplication reverses products, then dualization reverses them again. -/
def rightDual : R →ₐ[K] End K (Dual K R) where
  toFun a := (mulRight K a).dualMap
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_assoc]
  commutes' := by intro c; ext; simp [Algebra.algebraMap_eq_smul_one]

theorem rightDual_inj : Function.Injective (rightDual K R) := by
  intro a b e
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have t := LinearMap.congr_fun (LinearMap.congr_fun e f) 1
  change f (1*a) = f (1*b) at t
  rw [one_mul,one_mul] at t
  rw [map_sub,t,sub_self]

theorem embedStep (h : DualClean.{u,max u v} K) : Step.{u,v} K := by
  intro A _ _
  exact ⟨End K (Dual K A),inferInstance,inferInstance,rightDual K A,rightDual_inj K A,
    fun a => h A (mulRight K a)⟩
end
end Clean
