import Transport

/- The first jet is independent of the
   connecting path when its change is represented by a pure braid. -/
namespace Marin.Rigidity
open Module Slot Explicit
noncomputable section
variable {F K : Type} [Field F] [Field K]
local notation "cc" => PowerSeries.constantCoeff F
local notation "A" => PowerSeries F

def jetOne (B : Mat A) : Mat F := Matrix.of fun i j => PowerSeries.coeff F 1 (B i j)

lemma jet_prod (B C : Mat A) :
    jetOne (B*C) = jetOne B * (cc).mapMatrix C + (cc).mapMatrix B * jetOne C := by
  ext i j
  change PowerSeries.coeff F 1 ((B*C) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [PowerSeries.coeff_one_mul,mul_comm (PowerSeries.coeff F 1 (C l j))]
  rfl

theorem pure_jet (B C D : Mat A) (b : (cc).mapMatrix B = 1)
    (c : (cc).mapMatrix C = 1) (h : D*C = C*B) : jetOne D = jetOne B := by
  have d : (cc).mapMatrix D = 1 := by
    have e := congrArg (cc).mapMatrix h
    simpa only [map_mul,c,b,mul_one] using e
  have e := congrArg jetOne h
  rw [jet_prod, jet_prod, c,b,d,mul_one,mul_one,one_mul,one_mul,add_comm (jetOne C)] at e
  exact add_right_cancel e

theorem square_of_meridian {M : Braid →* Mat K} {m : F} {f : A →+* K}
    (B C D : Mat A) (b : (cc).mapMatrix B = 1)
    (c : (cc).mapMatrix C = 1) (h : D*C = C*B)
    (s : M (generators 0 * generators 0) = f.mapMatrix D)
    (j : jetOne B = (2:F) • residueS m) : SquareColumn M m f := by
  intro i
  refine ⟨D i (idx v),congrArg (fun N : Mat K => N i (idx v)) s,?_⟩
  change jetOne D i (idx v) = _
  rw [pure_jet B C D b c h,j, Matrix.smul_apply,smul_eq_mul,mul_assoc]
  rfl

#print axioms square_of_meridian
end
end Marin.Rigidity
