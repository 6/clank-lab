import Scalar

/- Transfer from named, local literature inputs.
   No assumed orbit basis, normalized scalar, or matrix comparison. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]
variable {g : Fin 4 → G} {R : Rep G F} {braid mer : G → Mirror → Prop}

theorem buildOrbit (m : F) (hm : m ≠ 1) (f : PowerSeries F →+* K)
    (hf : Function.Injective f) (rel : Laws g) (cl : CorranLeeLee221 braid g)
    (red : Marin22 R braid) (half : HalfTurn braid mer) (jet : Marin21Proof R mer m)
    (spec : Marin61iv f R braid m) :
    ∃ B : Basis Slot K (Vec K),
      Orbit (f (exponential 1 - exponential (-1))) (f (exponential (-m/3)))
        B (act f R (g 0)) (fun i => act f R (g i.succ)) := by
  obtain ⟨det, w, cw, ev, rangeB⟩ := primitive m hm f hf cl red half jet spec
  have hc : 2*m-2 ≠ 0 := by
    intro e
    apply hm
    linear_combination e/2
  obtain ⟨B,hB⟩ := frame cl red hc cw f
  let M := act f R
  let L := f (exponential m)
  let u := f (exponential (-m/3))
  have bv : B v = f ∘ w := by rw [hB, word, map_one, End.one_apply]
  have genB (j) : B j = M (word g j) (B v) := by rw [bv]; exact hB j
  rw [← bv] at ev rangeB
  obtain ⟨_, lu, nd⟩ := phases m hm f hf
  rw [← map_sub] at nd
  have line := simple nd rangeB
  have sc := normalize f hf cl red (exp0 _) lu (scalar M rel B genB ev line det)
  have le : L = (u^3)⁻¹ := eq_inv_of_mul_eq_one_left lu
  have un : u ≠ 0 := by
    intro bad
    change L * u^3 = 1 at lu
    simp [bad] at lu
  refine ⟨B, un, action_iso M _, fun i => action_iso M _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    have e := congrArg M (rel.braid i)
    simp only [map_mul] at e
    exact LinearMap.congr_fun e z
  · intro i j z
    have e := congrArg M ((rel.pair i).trans (rel.pair j).symm)
    simp only [map_mul] at e
    exact LinearMap.congr_fun e z
  · rw [← le]
    exact ev
  · intro i
    exact (genB (X i)).symm
  · intro i
    rw [hB, hB, word, word, map_mul, End.mul_apply]
  · intro i
    rw [← End.mul_apply, ← map_mul, rel.pair]
    exact (genB Slot.P).symm
  · intro i
    rw [← End.mul_apply, ← map_mul, rel.pair, hB, word, ← End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, End.one_apply, bv]
  · have := LinearMap.congr_fun sc (B v)
    simp only [delta, D, map_mul, End.mul_apply, LinearMap.smul_apply, End.one_apply] at this
    exact this
  · rw [← le]
    exact line
  · intro z
    obtain ⟨a,h⟩ := rangeB z
    refine ⟨a, ?_⟩
    rw [defect_apply] at h
    rw [← h]
    abel

theorem faithful_of_sources (p : Braid ≃ G) (m : F) (hm : ∀ r : ℚ, m ≠ r)
    (f : PowerSeries F →+* K) (hf : Function.Injective f)
    (cp : CorranPicantin21 p g) (cl : CorranLeeLee221 braid g)
    (red : Marin22 R braid) (half : HalfTurn braid mer) (jet : Marin21Proof R mer m)
    (spec : Marin61iv f R braid m) :
    Function.Injective (fun x => f.mapMatrix (R x)) := by
  obtain ⟨B,h⟩ := buildOrbit m (by simpa using hm 1) f hf (laws cp) cl red half jet spec
  let b := B.reindex numbering.symm
  let N (x : Braid) := LinearMap.toMatrix b b (act f R (p x))
  have inj : Function.Injective N := by
    apply faithful_of_orbit m hm f hf B _ _ h
    · unfold N
      rw [cp.1, map_one, LinearMap.toMatrix_one]
    · intro x y
      unfold N
      rw [cp.2.1, map_mul, LinearMap.toMatrix_mul]
    · intro r j
      unfold N b
      rw [cp.2.2, LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply]
      rfl
    · intro i r j
      unfold N b
      rw [cp.2.2, LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply]
      rfl
  intro x y e
  obtain ⟨a,rfl⟩ := p.surjective x
  obtain ⟨b',rfl⟩ := p.surjective y
  exact congrArg p (inj (congrArg (fun A => LinearMap.toMatrix b b (Matrix.toLin' A)) e))

#print axioms buildOrbit
#print axioms faithful_of_sources
end
end Marin.Rigidity
