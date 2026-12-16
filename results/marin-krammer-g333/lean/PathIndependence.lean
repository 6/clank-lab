import FrameFlow
import FrameGrid
import FrameJoin
import RegularDisc

/- Every Travel derivation computes the endpoint
   of the same lift, also when the derivation uses arbitrary continuous
   relative homotopies. -/
namespace Marin.Paths
open Rigidity
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 800000
local notation "M₀" => Mat (PowerSeries ℂ)

theorem Travel.endpoint {r : Root} {m : ℂ} {x y : X} {p : Path x y} {M}
    (d : Travel r (residues m) p M) {U : I → M₀} (u : FrameLift r m p U) :
    U 1 = M * U 0 := by
  induction d generalizing U with
  | refl x =>
    obtain ⟨B,hB⟩ := Patch.cover x
    rw [u B 0 1 bot_le le_rfl (fun _ _ => hB),one_mul]
    exact B.recover r m x _
  | @arc x y p L h =>
    have e := lift_unique r m p.continuous u (lift_flow m h (U 0)) (by simp [initial])
    simpa using congrFun e 1
  | join _ _ ih ik =>
    obtain ⟨V,W,v,w,i,j,k⟩ := lift_join u
    rw [← k,ik w,j,ih v,i,mul_assoc]
  | @hom x y p q M d h ih =>
    obtain ⟨V,v,f⟩ := lift_exists r m p.continuous (U 0)
    rw [← lift_homotopic r m h v u f,ih v,f]

theorem independent (r : Root) (m : ℂ) : Independent r m := by
  intro x y p M N d e
  obtain ⟨U,u,i⟩ := lift_exists r m p.continuous (1 : M₀)
  simpa only [i,mul_one] using (d.endpoint u).symm.trans (e.endpoint u)

theorem via_independent {a b : FundamentalGroup UConf fourBase}
    (mark : BMR a b) {m : ℂ} (hm : ∀ z : ℚ, m ≠ z) :
    Function.Injective (fun x => series.mapMatrix (transport (canonical (independent cubic m)) x)) :=
  via_disc mark hm (independent cubic m)

#print axioms Travel.endpoint
#print axioms independent
#print axioms via_independent
end
end Marin.Paths
