import Lattice

/- Orbit bases over the integral ring and after base change. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F]

local notation "cc" => PowerSeries.constantCoeff F
variable {g : Fin 4 → G} {R : Rep G F} {braid : G → Mirror → Prop}

lemma action_iso {k : Type} [CommRing k] (M : G →* Module.End k (Vec k))
    (x : G) : Function.Bijective (M x) := by
  have inv (a b : G) (h : a*b = 1) (z : Vec k) : M a (M b z) = z := by
    rw [← End.mul_apply, ← map_mul, h, map_one, End.one_apply]
  exact ⟨Function.LeftInverse.injective (inv _ _ (inv_mul_cancel x)),
    Function.RightInverse.surjective (inv _ _ (mul_inv_cancel x))⟩

theorem reduced_words (cl : CorranLeeLee221 braid g) (red : Marin22 R braid) :
    (∀ j, act cc R (word g j) (e v) = e j) ∧ act cc R (delta g) (e v) = e v := by
  let M := act cc R
  have xv (i : Fin 3) : M (g i.succ) (e v) = e (X i) :=
    red _ _ (cl _) _ _ (by revert i; decide)
  have ax (i : Fin 3) : M (g 0) (e (X i)) = e (A i) :=
    red _ _ (cl _) _ _ (by revert i; decide)
  have dv : M (D g) (e v) = e Slot.P := by
    rw [D, map_mul, End.mul_apply, show M (g 1) (e v) = e (X 0) from xv 0]
    exact red _ _ (cl _) _ _ rfl
  have dq : M (D g) (e Q) = e v := by
    rw [D, map_mul, End.mul_apply, show M (g 1) (e Q) = e (X 1) from red _ _ (cl _) _ _ rfl]
    exact red _ _ (cl _) _ _ rfl
  change (∀ j, M (word g j) (e v) = e j) ∧ M (delta g) (e v) = e v
  constructor
  · rintro (_|i|i|_|_)
    · rw [word, map_one, End.one_apply]
    · exact xv i
    · rw [word, map_mul, End.mul_apply, xv, ax]
    · exact dv
    · apply (action_iso M (D g)).1
      rw [word, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply, dq]
  · simp only [delta, map_mul, End.mul_apply]
    rw [show M (g 0) (e v) = e v from red _ _ (cl _) _ _ rfl, dv,
        show M (g 0) (e Slot.P) = e Q from red _ _ (cl _) _ _ rfl, dq]

lemma unitBasis {k : Type} [CommRing k] (N : Mat k) (h : IsUnit N) :
    ∃ B : Basis Slot k (Vec k), ∀ j i, B j i = N i (idx j) := by
  obtain ⟨U,rfl⟩ := h
  let l := Matrix.toLin'OfInv U.inv_val U.val_inv
  refine ⟨((Pi.basisFun k Ix).map l).reindex numbering, ?_⟩
  intro j i
  rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
  change (Matrix.toLin' U.val (Pi.single (idx j) 1)) i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single, show MulOpposite.op (1 : k) = 1 from rfl,
      one_smul]
  rfl

lemma unitLift {ι : Type} [Fintype ι] [DecidableEq ι] {c : F} (hc : c ≠ 0)
    (N : Matrix ι ι (PowerSeries F)) (redN : (cc).mapMatrix N = c • 1) : IsUnit N := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det, redN, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (isUnit_iff_ne_zero.mpr hc).pow _

theorem frame (cl : CorranLeeLee221 braid g) (red : Marin22 R braid)
    {c : F} (hc : c ≠ 0) {w : Vec (PowerSeries F)} (cw : cc ∘ w = c • e v)
    {k : Type} [CommRing k] (f : PowerSeries F →+* k) :
    ∃ B : Basis Slot k (Vec k), ∀ j, B j = act f R (word g j) (f ∘ w) := by
  let N : Mat (PowerSeries F) := Matrix.of fun i j => ((R (word g (slot j))).mulVec w) i
  have col {k' : Type} [CommRing k'] (l : PowerSeries F →+* k') (j i : Ix) :
      l.mapMatrix N i j = act l R (word g (slot j)) (l ∘ w) i :=
    l.map_mulVec (R (word g (slot j))) w i
  have redN : (cc).mapMatrix N = c • 1 := by
    ext i j
    rw [col, cw, map_smul, (reduced_words cl red).1]
    simp only [Pi.smul_apply, Matrix.smul_apply, e, Pi.single_apply, Matrix.one_apply,
      show idx (slot j) = j from numbering.left_inv j]
  have un := unitLift hc N redN
  obtain ⟨B,hB⟩ := unitBasis _ (un.map f.mapMatrix)
  refine ⟨B, fun j => ?_⟩
  funext i
  rw [hB, col, show slot (idx j) = j from numbering.right_inv j]

#print axioms frame
end
end Marin.Rigidity
