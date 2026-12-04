import HomSignedAnchor
import HomWordTrees

/-! Transport the two maps in an anchor pair through independent fixed target numberings. -/
namespace HomConcreteAnchor
open HomTransfer HomHardness HomRelCode HomExplicitSAT HomQueryTables HomAnchorAssembler HomRelDigits
noncomputable section
variable {sig : Signature.{0}} {h m : ℕ} {X A B : Type}

def hostRows (T : Relations sig (Fin h)) : Rows sig h := by
  classical
  exact asRows ⟨h, fun r => (Finset.univ.filter fun u => T r u).toList⟩

theorem hostRows_rel (T : Relations sig (Fin h)) : tableRelations (hostRows T)=T := by
  classical
  unfold hostRows
  rw [asRows_rel]
  funext r u
  apply propext
  simp [source]

def anchorEquiv (S : Relations sig X) (T : Relations sig A) (U : Relations sig B)
    (e : Fin h ≃ A) (f : Fin m ≃ B) {P : Set X} (pin : P → Fin h) :
    AnchorPair S (labelRelations T e) (labelRelations U f) pin ≃ AnchorPair S T U (e ∘ pin) where
  toFun z := ⟨(f ∘ z.val.1 ∘ e.symm, f ∘ z.val.2), by
    refine ⟨?_,f.injective.comp (z.property.2.1.comp e.symm.injective),?_,?_⟩
    · intro r u hu
      have hh : labelRelations T e r (e.symm ∘ u) := by
        simpa [labelRelations,Function.comp_def] using hu
      simpa [labelRelations,Function.comp_def] using z.property.1 r (e.symm ∘ u) hh
    · exact fun r u hu => z.property.2.2.1 r u hu
    · intro x
      simpa [Function.comp_def] using congrArg f (z.property.2.2.2 x)⟩
  invFun z := ⟨(f.symm ∘ z.val.1 ∘ e, f.symm ∘ z.val.2), by
    refine ⟨?_,f.symm.injective.comp (z.property.2.1.comp e.injective),?_,?_⟩
    · intro r u hu
      simpa [labelRelations,Function.comp_def] using z.property.1 r (e ∘ u) hu
    · intro r u hu
      simpa [labelRelations,Function.comp_def] using z.property.2.2.1 r u hu
    · exact fun x => congrArg f.symm (z.property.2.2.2 x)⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> funext x <;> simp [Function.comp_def]
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> funext x <;> simp [Function.comp_def]

theorem pinned_card (T : WeightedHost sig) (g : HomRelCode.Pins sig (Nat.card T.Vertex)) :
    Nat.card (PinnedHom (source g.query.rows) (target (survivorBad T)) (pinValue g.fixAt)) =
    Nat.card (PinnedHom (source g.query.rows) T.relations (vertexLabels T.Vertex ∘ pinValue g.fixAt)) := by
  rw [survivorBad,target_forbiddenRows]
  have he := Nat.card_congr (targetPinEquiv (source g.query.rows) T.relations (vertexLabels T.Vertex)
    (vertexLabels T.Vertex ∘ pinValue g.fixAt))
  simpa [Function.comp_def] using he.symm

end
end HomConcreteAnchor
#print axioms HomConcreteAnchor.hostRows_rel
#print axioms HomConcreteAnchor.anchorEquiv
#print axioms HomConcreteAnchor.pinned_card
