import Transport
import Example

/- Match the two split bases and realize all
   three transport hypotheses on the algebraic model. -/
namespace Marin.Rigidity
open Module Slot Explicit
noncomputable section
set_option maxHeartbeats 1800000
variable {F K : Type} [Field F] [CharZero F] [Field K]
local notation "cc" => PowerSeries.constantCoeff F

def alphaS (a : Slot) : ℕ :=
  (Finset.univ.filter (fun y : Mirror => conj y (mirror a) = gen 0)).card

theorem alpha_count (a : Slot) : alphaS a = 1 := by
  cases a <;> first | decide +kernel | rename_i i; revert i; decide +kernel

omit [CharZero F] in
/-- Marin v3 p. 14, lines 46–48, with α as on p. 12, lines 56–57. -/
theorem printed_residue (m : F) (a : Slot) :
    Matrix.toLin' (residueS m) (e a) =
      if a = v then m • e v else
        e (Labels.lookup (conj (gen 0) (mirror a))) - (alphaS a : F) • e v := by
  rw [res_col, ← Labels.action, alpha_count, Nat.cast_one, one_smul,
    show Labels.lookup (mirror (Labels.permute 0 a)) = _ from
      Labels.labels.left_inv (Labels.permute 0 a)]

lemma matchBases (A B : Mat K) (L q r : K)
    (hA : Spectrum (Matrix.toLin' A) L q r) (hB : Spectrum (Matrix.toLin' B) L q r) :
    ∃ U : (Mat K)ˣ, A = U.val * B * (U⁻¹).val := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  let u := b.equiv a (Equiv.refl Ix)
  let U : (Mat K)ˣ :=
    ⟨LinearMap.toMatrix' u.toLinearMap,LinearMap.toMatrix' u.symm.toLinearMap,by
      rw [← LinearMap.toMatrix'_comp, show u.toLinearMap.comp u.symm.toLinearMap =
        LinearMap.id from LinearMap.ext fun x => u.apply_symm_apply x, LinearMap.toMatrix'_id],by
      rw [← LinearMap.toMatrix'_comp, show u.symm.toLinearMap.comp u.toLinearMap =
        LinearMap.id from LinearMap.ext fun x => u.symm_apply_apply x, LinearMap.toMatrix'_id]⟩
  have intertwine : A * U.val = U.val * B := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,
      show Matrix.toLin' U.val = u.toLinearMap from Matrix.toLin'_toMatrix' _]
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe, hb, map_smul, u,
      Basis.equiv_apply, Equiv.refl_apply, ha]
  exact ⟨U, by rw [← intertwine, mul_assoc, Units.mul_inv, mul_one]⟩

def modelK (m : F) (f : PowerSeries F →+* K) : Braid →* Mat K :=
  f.mapMatrix.toMonoidHom.comp (modelRep m)

theorem model_transport (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) :
    PathData (modelK m f) f ∧ LocalConjugacy (modelK m f) m f ∧
    SquareColumn (modelK m f) m f := by
  have d := modelData m hm f hf
  refine ⟨?_, matchBases _ _ _ _ _ (localSpectrum hf hm d) (local_split m hm f hf), ?_⟩
  · intro i
    let P := permutation (PowerSeries F) i
    have hP : (cc).mapMatrix P = permutation F i := by
      ext j l
      exact congrFun (map_e cc (Labels.permute i (slot l))) j
    have hR : (cc).mapMatrix (modelRep m (generators i)) = permutation F i := by
      ext j l
      have h := congrFun (modelRed m i (slot l)) j
      rw [act_e,show idx (slot l) = l from numbering.left_inv l] at h
      exact h
    refine ⟨modelRep m (generators i) * P, by rw [map_mul,hP,hR,perm_square], ?_⟩
    rw [mul_assoc,show P * permutation _ i = 1 from perm_square _ i,mul_one]
    rfl
  · intro i
    have jet := (six_of_local presented hf d).2.2.2.2.1
    exact ⟨_,rfl,jet _ v ⟨0,rfl,rfl⟩ i⟩

theorem exists_transport :
    ∃ (m : Coeff) (f : PowerSeries Coeff →+* Frac) (M : Braid →* Mat Frac),
      (∀ r : ℚ, m ≠ r) ∧ Function.Injective f ∧
      PathData M f ∧ LocalConjugacy M m f ∧ SquareColumn M m f := by
  obtain ⟨m,f,hm,hf,_⟩ := exists_six
  exact ⟨m,f,modelK m f,hm,hf,model_transport m (by simpa using hm 1) f hf⟩

theorem modelRep_faithful (m : F) (hm : ∀ r : ℚ, m ≠ r) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) : Function.Injective (modelK m f) :=
  faithful_presented hm hf (modelData m (by simpa using hm 1) f hf)

#print axioms printed_residue
#print axioms exists_transport
#print axioms modelRep_faithful
end
end Marin.Rigidity
