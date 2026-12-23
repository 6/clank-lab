import DegreeTwo
import Gadget
import Layers
import TwoColors
import Mathlib.Algebra.Group.Shrink
import Mathlib.Basic.Countable.Small

/-! The two halves of the theorem. -/

namespace IdempotentMonoid

/-- Every finite monoid whose elements are all idempotent is the endomorphism
monoid of a finite simple graph of maximum degree 3. -/
theorem exists_graph {M : Type*} [Monoid M] [Finite M] (idem : ∀ x : M, x * x = x) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.maxDegree = 3 ∧ Nonempty (M ≃* (G →g G)) := by
  -- a copy of `M` in the lowest universe
  let e : Shrink.{0} M ≃* M := Shrink.mulEquiv
  have : Finite (Shrink.{0} M) := Finite.of_equiv M e.symm.toEquiv
  have idem' : ∀ x : Shrink.{0} M, x * x = x := fun x => e.injective (by rw [map_mul, idem])
  obtain ⟨X, K, _, x, _, D, out, inn, ⟨φ⟩⟩ := exists_layered idem'
  obtain ⟨V, _, E, ne, out, inn, deg, ⟨ψ⟩⟩ :=
    D.exists_twoColor (fun c x y z _ h g _ => .inl (out c x y z h g)) inn
  have : Nonempty V := ne x
  obtain ⟨W, fW, G, dG, h, ⟨χ⟩⟩ := ColoredDigraph.exists_graph out inn deg
  exact ⟨W, fW, G, dG, h, ⟨e.symm.trans (φ.trans (ψ.trans χ))⟩⟩

/-- A monoid with more than one element whose elements are all idempotent is not
the endomorphism monoid of a finite simple graph of maximum degree at most 2. -/
theorem no_graph {M : Type*} [Monoid M] [Nontrivial M] (idem : ∀ x : M, x * x = x)
    {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ 2) : IsEmpty (M ≃* (G →g G)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨m, n, ne⟩ := exists_pair_ne M
  have : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    exact ne (e.injective (RelHom.ext fun x => Subsingleton.elim _ _))
  obtain ⟨f, hf⟩ := exists_not_idempotent G h
  exact hf (by rw [← e.apply_symm_apply f, ← map_mul, idem])

end IdempotentMonoid
