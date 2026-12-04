import HomPruneCodeLaw
set_option linter.unnecessarySimpa false
namespace HomPruneWord
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomPrune HomGraphComposite
open HomGraphEasyAssembly
noncomputable section

def inverseSubset {V W : Type} (e : V ≃ W) (D : Set W) : Set V := {v | e v ∈ D}

def inverseSubsetEquiv {V W : Type} (e : V ≃ W) (D : Set W) : inverseSubset e D ≃ D where
 toFun v := ⟨e v, v.property⟩
 invFun w := ⟨e.symm w, by simpa [inverseSubset] using w.property⟩
 left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v
 right_inv w := by apply Subtype.ext; exact e.apply_symm_apply w

def inverseComplementEquiv {V W : Type} (e : V ≃ W) (D : Set W) :
 ↥((inverseSubset e D)ᶜ) ≃ ↥(Dᶜ) where
 toFun v := ⟨e v, v.property⟩
 invFun w := ⟨e.symm w, by
  change ¬ e (e.symm w.val) ∈ D
  rw [e.apply_symm_apply]
  exact w.property⟩
 left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v
 right_inv w := by apply Subtype.ext; exact e.apply_symm_apply w

theorem sibling_pull {V W : Type} (G : SimpleGraph W) (e : V ≃ W)
 (D : Set W) (parent : W) (hd : SiblingLeaves G D parent) :
 SiblingLeaves (pullGraph G e) (inverseSubset e D) (e.symm parent) where
 parent_outside := by simpa [inverseSubset] using hd.parent_outside
 adj_iff_parent := by
  intro d hd' y
  change G.Adj (e d) (e y) ↔ y = e.symm parent
  rw [hd.adj_iff_parent (e d) hd' (e y)]
  exact e.apply_eq_iff_eq_symm_apply

set_option maxHeartbeats 600000 in
theorem stepMachine (p : ℕ) (hp : p.Prime) : StepMachine p := by
 intro V _ G D parent hd hc c
 let H := pullGraph G c.iso.1
 let E := inverseSubset c.iso.1 D
 let d := Code.canonical (G.induce Dᶜ)
 let e : Fin d.size ≃ ↥(Eᶜ) := d.iso.1.trans (inverseComplementEquiv c.iso.1 D).symm
 have hd' : SiblingLeaves H E (c.iso.1.symm parent) := sibling_pull G c.iso.1 D parent hd
 have hc' : Nat.card E = p := (Nat.card_congr (inverseSubsetEquiv c.iso.1 D)).trans hc
 have hh : ∀ t : Fin 2 → Fin c.size, target c.bad () t ↔ H.Adj (t 0) (t 1) := by
  intro t
  exact (c.iso.2 () t).symm
 have hk : ∀ t : Fin 2 → Fin d.size, target d.bad () t ↔
   (pullGraph (H.induce Eᶜ) e).Adj (t 0) (t 1) := by
  intro t
  change target d.bad () t ↔ G.Adj (c.iso.1 (e (t 0))) (c.iso.1 (e (t 1)))
  have he (i : Fin d.size) : c.iso.1 (e i).val = (d.iso.1 i).val := by
   change c.iso.1 (c.iso.1.symm _) = _
   exact c.iso.1.apply_symm_apply _
  rw [he,he]
  exact (d.iso.2 () t).symm
 exact cleanup_polyTuringLe H E (c.iso.1.symm parent) hp hd' hc' e c.bad d.bad hh hk
end
end HomPruneWord
