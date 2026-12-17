import TraceFraction
import ExtendHom
import CenterRep
import Specialise

namespace Width.GenericModel
noncomputable section

abbrev L (n : ℕ) := FractionRing (R n)
abbrev MatL (n : ℕ) := Matrix (Fin n) (Fin n) (L n)
variable {n : ℕ}

def incl (n : ℕ) : genericRing n →+* MatL n :=
  (algebraMap (R n) (L n)).mapMatrix.comp (genericRing n).val.toRingHom

theorem incl_inj (n : ℕ) : Function.Injective (incl n) := by
  intro a b h
  apply Subtype.ext
  apply Matrix.ext; intro i j
  exact IsFractionRing.injective (R n) (L n) (congrArg (fun A : MatL n => A i j) h)

theorem incl_central (a : genericRing n) (ha : a ∈ Set.center (genericRing n)) :
    ∃ b : L n, incl n a = Matrix.scalar (Fin n) b := by
  obtain ⟨p,hp⟩ := mem_gen a.property
  have e : a = value n p := Subtype.ext hp
  obtain ⟨b,hb⟩ := (center_value p).mp (e ▸ ha)
  refine ⟨algebraMap (R n) (L n) b,?_⟩
  ext i j
  change algebraMap (R n) (L n) (a.val i j) = _
  rw [hp,hb]
  by_cases h : i = j <;> simp [scalar,Width.diag,Matrix.scalar_apply,h]

theorem incl_unit (z : genericRing n) (hz : z ∈ Set.center (genericRing n)) (h0 : z ≠ 0) :
    incl n z ∈ Set.center (MatL n) ∧ IsUnit (incl n z) := by
  obtain ⟨b,hb⟩ := incl_central z hz
  have ne := (map_ne_zero_iff (incl n) (incl_inj n)).mpr h0
  rw [hb] at ne ⊢
  have nz : b ≠ 0 := fun h => ne (h ▸ map_zero _)
  exact ⟨Set.algebraMap_mem_center b,(isUnit_iff_ne_zero.mpr nz).map (Matrix.scalar _)⟩

variable {K D : Type} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]

theorem representation (I : Moments.Spenko.Inputs n) (hn : 2 ≤ n)
    (i : genericRing n →+* D) (hi : Function.Injective i)
    (hfrac : ∀ x : D, ∃ a z : genericRing n, z ∈ Set.center (genericRing n) ∧
      z ≠ 0 ∧ i a = i z * x) :
    ∃ (_ : Algebra K (L n)) (φ : D →ₐ[K] MatL n),
      (∀ a, φ (i a) = incl n a) ∧
      ∀ a, (incl n a).trace ∈ Set.range (algebraMap K (L n)) := by
  obtain ⟨φ,hφ⟩ := ExtendHom.extend_hom i hi hfrac (incl n) incl_unit
  obtain ⟨alg,hc,ht⟩ := CenterRep.centerRep (K := K) (by omega) i hi hfrac φ
    (fun a ha => (hφ a).symm ▸ incl_central a ha)
  refine ⟨alg,⟨φ,hc⟩,hφ,fun a => ?_⟩
  obtain ⟨u,z,hz,h0,he⟩ := trace_fraction I hn a
  apply ht u z hz h0
  rw [hφ,hφ]
  change (algebraMap (R n) (L n)).mapMatrix u.val = _
  rw [he, tr_map]
  rfl
end
end Width.GenericModel
