import Joint

/- Lift a field representation through a fixed
   coefficient embedding from four open-path matrices with constant I. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat)
noncomputable section
set_option maxHeartbeats 1400000
variable {F K : Type} [Field F] [Field K]
local notation "cc" => PowerSeries.constantCoeff F

def permutation (k : Type) [CommRing k] (i : Fin 4) : Mat k :=
  Matrix.of fun j l => e (Labels.permute i (slot l)) j

lemma perm_col (k : Type) [CommRing k] (i : Fin 4) (a : Slot) :
    Matrix.toLin' (permutation k i) (e a) = e (Labels.permute i a) := by
  rw [e, Matrix.toLin'_apply, Matrix.mulVec_single, show MulOpposite.op (1 : k) = 1 from rfl,
    one_smul]
  change e (Labels.permute i (slot (idx a))) = (e _ : Vec k)
  rw [show slot (idx a) = a from numbering.right_inv a]

lemma perm_square (k : Type) [CommRing k] (i : Fin 4) :
    permutation k i * permutation k i = 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one]
  apply (Pi.basisFun k Ix).ext
  intro j
  have h : Pi.basisFun k Ix j = e (slot j) := by
    rw [Pi.basisFun_apply, e, show idx (slot j) = j from numbering.left_inv j]
  rw [h,LinearMap.comp_apply,perm_col,perm_col,Labels.square]
  rfl

variable {f : PowerSeries F →+* K} {M : Braid →* Mat K}

def PathData (M : Braid →* Mat K) (f : PowerSeries F →+* K) : Prop :=
  ∀ i, ∃ C : Mat (PowerSeries F), (cc).mapMatrix C = 1 ∧
    M (generators i) = f.mapMatrix (C * permutation _ i)

theorem liftRep (hf : Function.Injective f) (path : PathData M f) :
    ∃ R : Rep Braid F, (∀ x, f.mapMatrix (R x) = M x) ∧
      ∀ i a, act cc R (generators i) (e a) = e (Labels.permute i a) := by
  have inj : Function.Injective (f.mapMatrix : Mat (PowerSeries F) → Mat K) :=
    Matrix.map_injective hf
  choose C c h using path
  let P i := C i * permutation (PowerSeries F) i
  have red i : (cc).mapMatrix (P i) = permutation F i := by
    unfold P
    rw [map_mul,c,one_mul]
    ext j l
    exact congrFun (map_e cc (Labels.permute i (slot l))) j
  have un i : IsUnit (P i) := by
    have sq : IsUnit (P i * P i) := by
      apply unitLift (F := F) one_ne_zero
      rw [map_mul, red, perm_square, one_smul]
    exact isUnit_mul_self_iff.mp sq
  have lift (x : Braid) : ∃ A, f.mapMatrix A = M x := by
    refine Quotient.inductionOn x fun w => ?_
    change ∃ A, f.mapMatrix A = M (Braid.ofWord w)
    induction w with
    | nil => exact ⟨1, by rw [map_one]; exact M.map_one.symm⟩
    | cons a w ih =>
      obtain ⟨A,hA⟩ := ih
      have letter : ∃ B, f.mapMatrix B = M (Braid.ofWord [a]) := by
        rcases a with ⟨i,_|_⟩
        · obtain ⟨u,hu⟩ := un i
          refine ⟨↑(u⁻¹), ?_⟩
          apply left_inv_eq_right_inv (a := M (generators i))
          · rw [h, show C i * permutation _ i = u.val from hu.symm,
              ← map_mul, Units.inv_mul, map_one]
          · rw [← map_mul, show generators i * Braid.ofWord [(i,false)] = 1 from
              Braid.ofWord_eq_iff.mpr (.rel (.cancel i true)), map_one]
        · exact ⟨P i, (h i).symm⟩
      obtain ⟨B,hB⟩ := letter
      refine ⟨B*A, ?_⟩
      change f.mapMatrix (B*A) = M (Braid.ofWord [a] * Braid.ofWord w)
      rw [map_mul,hB,hA,map_mul]
  choose r hr using lift
  let R : Rep Braid F := {
    toFun := r
    map_one' := inj (by rw [hr,map_one,map_one])
    map_mul' := fun x y => inj (by rw [hr,map_mul,map_mul,hr,hr]) }
  refine ⟨R,hr,fun i a => ?_⟩
  have he : R (generators i) = P i := inj ((hr _).trans (h i))
  change Matrix.toLin' ((cc).mapMatrix (R (generators i))) (e a) = _
  rw [he,red,perm_col]

#print axioms liftRep
end
end Marin.Rigidity
