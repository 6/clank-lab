import LewisFitting.Occurrence
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.GroupTheory.SchurZassenhaus

/- Elementary tools for the character arguments. -/
namespace Lewis
noncomputable section
open Module Representation
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ X V)

theorem constituent [Nontrivial V] :
    ∃ A : Subrepresentation ρ, A.toRepresentation.IsIrreducible := by
  classical
  have h : ∃ n, ∃ A : Subrepresentation ρ, A.toSubmodule ≠ ⊥ ∧
      finrank ℂ A.toSubmodule = n := ⟨_,⊤,top_ne_bot,rfl⟩
  obtain ⟨A,ne,d⟩ := Nat.find_spec h
  have : Nontrivial A.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr ne
  refine ⟨A,irreducible ?_⟩
  intro B hb
  by_contra no
  let C : Subrepresentation ρ := ⟨B.toSubmodule.map A.toSubmodule.subtype,by
    rintro g _ ⟨w,hw,rfl⟩
    exact ⟨_,B.apply_mem_toSubmodule g hw,rfl⟩⟩
  have nc : C.toSubmodule ≠ ⊥ := fun eq => hb
    (Submodule.map_injective_of_injective A.toSubmodule.subtype_injective
      (eq.trans (Submodule.map_bot _).symm))
  exact (Nat.find_min' h ⟨C,nc,rfl⟩).not_gt
    ((Submodule.finrank_map_le _ _).trans_lt ((Submodule.finrank_lt no).trans_eq d))

theorem schurScalar [ρ.IsIrreducible] (f : End ℂ V)
    (h : ∀ g, f * ρ g = ρ g * f) : ∃ c : ℂ, f = c • 1 := by
  obtain ⟨c,e⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 (⟨f,h⟩ : IntertwiningMap ρ ρ)
  exact ⟨c,congrArg IntertwiningMap.toLinearMap e.symm⟩

theorem eigenvector [Nontrivial V] (comm : ∀ x y : X, x*y = y*x) :
    ∃ (χ : X →* ℂ) (v : V), v ≠ 0 ∧ ∀ x, ρ x v = χ x • v := by
  obtain ⟨A,i⟩ := constituent ρ
  let σ := A.toRepresentation
  have : σ.IsIrreducible := i
  have : Nontrivial A.toSubmodule := nonzeroRep i
  obtain ⟨w,hw⟩ := exists_ne (0 : A.toSubmodule)
  choose c eq using fun g => schurScalar σ (σ g) (fun h => by rw [← map_mul,comm, map_mul])
  have sc (g) : σ g w = c g • w := by rw [eq]; rfl
  refine ⟨⟨⟨c,smul_left_injective ℂ hw (by change c 1 • w = (1 : ℂ) • w; rw [← sc,map_one,one_smul]; rfl)⟩,
    fun g h => smul_left_injective ℂ hw ?_⟩,w.val,fun e => hw (Subtype.ext e),
    fun g => congrArg Subtype.val (sc g)⟩
  change c (g*h) • w = (c g * c h) • w
  rw [← sc,map_mul,End.mul_apply,sc,map_smul,sc,smul_comm,mul_smul]

theorem selfSum [Fintype X] [ρ.IsIrreducible] :
    ∑ g : X, ρ.character g * ρ.character g⁻¹ = (Nat.card X : ℂ) := by
  classical
  have ne : (Nat.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero ne
  have h := ρ.char_orthonormal ρ
  simpa [mul_inv_cancel_left₀ ne, show Nonempty (ρ.Equiv ρ) from ⟨.refl ρ⟩] using congrArg ((Nat.card X : ℂ) * ·) h
end
end Lewis
