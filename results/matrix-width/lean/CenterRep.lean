import Mathlib.Algebra.Central.Defs
import Mathlib.Data.Matrix.Basic

namespace Width.CenterRep

variable {K L D R : Type*} [Field K] [Field L] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [Ring R]

theorem centerRep {n : ℕ} (hn : 0 < n) (i : R →+* D) (hi : Function.Injective i)
    (hfrac : ∀ x : D, ∃ a z : R, z ∈ Set.center R ∧ z ≠ 0 ∧ i a = i z * x)
    (φ : D →+* Matrix (Fin n) (Fin n) L)
    (hcenter : ∀ a : R, a ∈ Set.center R → ∃ b : L, φ (i a) = Matrix.scalar (Fin n) b) :
    ∃ _ : Algebra K L,
      (∀ c : K, φ (algebraMap K D c) = algebraMap K (Matrix (Fin n) (Fin n) L) c) ∧
      (∀ a z : R, z ∈ Set.center R → z ≠ 0 → ∀ t : L, φ (i a) = t • φ (i z) →
        ∃ c : K, algebraMap K L c = t) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hφ : Function.Injective φ := φ.injective
  -- the image of a central element of `R` is central in `D`
  have hiz : ∀ z ∈ Set.center R, ∀ x : D, x * i z = i z * x := by
    intro z hz x
    obtain ⟨a', z', -, hz'0, hx⟩ := hfrac x
    have hz'ne : i z' ≠ 0 := (map_ne_zero_iff i hi).2 hz'0
    have hx' : x = (i z')⁻¹ * i a' := by
      rw [hx, ← mul_assoc, inv_mul_cancel₀ hz'ne, one_mul]
    have c1 : ∀ r, i r * i z = i z * i r := fun r => by
      rw [← map_mul, ← map_mul, Semigroup.mem_center_iff.1 hz r]
    have c2 : (i z')⁻¹ * i z = i z * (i z')⁻¹ := (Commute.inv_left₀ (c1 z')).eq
    rw [hx', mul_assoc, c1, ← mul_assoc, c2, mul_assoc]
  -- a central nonzero element of `R` goes to a nonzero scalar
  have hnz : ∀ z ∈ Set.center R, z ≠ 0 → ∃ b : L, b ≠ 0 ∧ φ (i z) = Matrix.scalar (Fin n) b := by
    intro z hz hz0
    obtain ⟨b, hb⟩ := hcenter z hz
    refine ⟨b, ?_, hb⟩
    rintro rfl
    apply hz0
    apply hi
    apply hφ
    rw [hb, map_zero, map_zero, map_zero]
  -- every central element of `D` goes to a scalar
  have hscal : ∀ x : D, x ∈ Subalgebra.center K D → ∃ b : L, φ x = Matrix.scalar (Fin n) b := by
    intro x hx
    obtain ⟨a, z, hz, hz0, hax⟩ := hfrac x
    have hxc : ∀ g, g * x = x * g := Subalgebra.mem_center_iff.1 hx
    have ha : a ∈ Set.center R := by
      rw [Semigroup.mem_center_iff]
      intro g
      apply hi
      rw [map_mul, map_mul, hax, ← mul_assoc, hiz z hz (i g), mul_assoc, hxc (i g), ← mul_assoc]
    obtain ⟨b', hb'⟩ := hcenter a ha
    obtain ⟨b, hb0, hb⟩ := hnz z hz hz0
    refine ⟨b⁻¹ * b', ?_⟩
    have h : φ (i a) = φ (i z) * φ x := by rw [hax, map_mul]
    rw [hb, hb'] at h
    calc φ x = Matrix.scalar (Fin n) b⁻¹ * (Matrix.scalar (Fin n) b * φ x) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
      _ = _ := by rw [← h, ← map_mul]
  have hK : ∀ c : K, ∃ b : L, φ (algebraMap K D c) = Matrix.scalar (Fin n) b :=
    fun c => hscal _ (Subalgebra.algebraMap_mem _ c)
  choose g hg using hK
  let f : K →+* L :=
    { toFun := g
      map_one' := Matrix.scalar_inj.1 (by rw [← hg, map_one, map_one, map_one])
      map_mul' := fun x y => Matrix.scalar_inj.1 (by rw [← hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := Matrix.scalar_inj.1 (by rw [← hg, map_zero, map_zero, map_zero])
      map_add' := fun x y => Matrix.scalar_inj.1 (by rw [← hg, map_add, map_add, map_add, hg, hg]) }
  let _ : Algebra K L := f.toAlgebra
  have hf : ∀ c : K, algebraMap K L c = g c := fun _ => rfl
  refine ⟨f.toAlgebra, fun c => ?_, ?_⟩
  · rw [hg, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Pi.algebraMap_def, hf]
  · intro a z hz hz0 t ht
    obtain ⟨b, hb0, hb⟩ := hnz z hz hz0
    have hta : φ (i a) = Matrix.scalar (Fin n) (b * t) := by
      rw [ht, hb, Matrix.smul_eq_diagonal_mul, ← Matrix.scalar_apply, ← map_mul, mul_comm]
    have hac : ∀ y : D, y * i a = i a * y := by
      intro y
      apply hφ
      rw [map_mul, map_mul, hta]
      exact (Matrix.scalar_commute _ (fun r' => Commute.all _ r') _).eq.symm
    have hz'ne : i z ≠ 0 := (map_ne_zero_iff i hi).2 hz0
    have hxc : (i z)⁻¹ * i a ∈ Subalgebra.center K D := by
      rw [Subalgebra.mem_center_iff]
      intro y
      have h1 : Commute y (i z) := (hiz z hz y)
      have h2 : Commute y (i a) := hac y
      exact (Commute.mul_right (Commute.inv_right₀ h1) h2).eq
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hxc)
    refine ⟨c, ?_⟩
    have h : φ (i a) = Matrix.scalar (Fin n) (b * g c) := by
      rw [map_mul, ← hb, ← hg, ← map_mul, hc, mul_inv_cancel_left₀ hz'ne]
    rw [hta, Matrix.scalar_inj] at h
    rw [hf]
    exact (mul_left_cancel₀ hb0 h).symm

#print axioms centerRep

end Width.CenterRep
