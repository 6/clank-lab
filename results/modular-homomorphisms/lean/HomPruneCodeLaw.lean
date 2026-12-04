import HomPruneLaw
import HomPrunedPinCounts
import HomGraphEasyAssembly
namespace HomPruneWord
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomPrune HomGraphComposite
noncomputable section

def rawRowEquiv {h:ℕ} (bad:∀r,List (Row simpleGraphSignature r h))
 (G:SimpleGraph (Fin h))
 (hb:∀t:Fin 2→Fin h,(target bad) () t ↔ G.Adj (t 0) (t 1))
 (g:Pins simpleGraphSignature h) :
 PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt) ≃
 RowColoring (g.query.rows ()) G g.fixAt :=
 (optionPinnedEquiv (source g.query.rows) (target bad) g.fixAt).trans {
 toFun:=fun f=>⟨f.1,fun r hr=>(hb (f.1∘r)).mp (f.2.1 () r hr),f.2.2⟩
 invFun:=fun f=>⟨f.1,by intro r t ht;cases r;exact (hb _).mpr (f.2.1 t ht),f.2.2⟩
 left_inv:=fun f=>Subtype.ext rfl
 right_inv:=fun f=>Subtype.ext rfl }

theorem value_row {h p:ℕ} (bad:∀r,List (Row simpleGraphSignature r h))
 (G:SimpleGraph (Fin h))
 (hb:∀t:Fin 2→Fin h,(target bad) () t ↔ G.Adj (t 0) (t 1))
 (g:Pins simpleGraphSignature h) :
 (pinnedProblem [()] bad p).value g=Nat.card (RowColoring (g.query.rows ()) G g.fixAt)%p := by
 change Nat.card (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt))%p=_
 rw [Nat.card_congr (rawRowEquiv bad G hb g)]


theorem cleanup_value {h k p:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (parent:Fin h) (hp:p.Prime) (hD:SiblingLeaves G D parent) (hd:Nat.card D=p)
 (e:Fin k≃↥(Dᶜ))
 (badH:∀r,List (Row simpleGraphSignature r h))
 (badK:∀r,List (Row simpleGraphSignature r k))
 (hH:∀t:Fin 2→Fin h,(target badH) () t ↔ G.Adj (t 0) (t 1))
 (hK:∀t:Fin 2→Fin k,(target badK) () t ↔ (pullGraph (G.induce Dᶜ) e).Adj (t 0) (t 1))
 (g:Pins simpleGraphSignature h) :
 (pinnedProblem [()] badK p).value
  (cleanupInput (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩)
   (HomPrunePinWord.badPin (hostDrop D) parent) g) =
 (pinnedProblem [()] badH p).value g := by
 rw [value_row badH G hH,value_row badK _ hK]
 exact (cleanup_mod G D parent hp hD hd e g).symm

set_option maxHeartbeats 1000000 in
theorem cleanup_polyTuringLe {h k p:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (parent:Fin h) (hp:p.Prime) (hD:SiblingLeaves G D parent) (hd:Nat.card D=p)
 (e:Fin k≃↥(Dᶜ))
 (badH:∀r,List (Row simpleGraphSignature r h))
 (badK:∀r,List (Row simpleGraphSignature r k))
 (hH:∀t:Fin 2→Fin h,(target badH) () t ↔ G.Adj (t 0) (t 1))
 (hK:∀t:Fin 2→Fin k,(target badK) () t ↔ (pullGraph (G.induce Dᶜ) e).Adj (t 0) (t 1)) :
 PolyTuringLe (pinnedProblem [()] badH p) (pinnedProblem [()] badK p) := by
 let A:CountingProblem:=pinnedProblem [()] badH p
 let B:CountingProblem:=pinnedProblem [()] badK p
 let f:A.Input→B.Input:=cleanupInput (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩)
   (HomPrunePinWord.badPin (hostDrop D) parent)
 have hinj:Function.Injective B.encode:=by
  change Function.Injective (Pins.encode (σ := simpleGraphSignature) [()] : Pins simpleGraphSignature k → _)
  exact prefix_injective (pins_prefix (σ := simpleGraphSignature) [()] (fun r=>by cases r;simp))
 have hv:∀x,B.value (f x)=A.value x:=cleanup_value G D parent hp hD hd e badH badK hH hK
 have hm:PolyWordMap A.encode B.encode f:=polyWordMap _ _ _
 exact polyTuringLe_of_polyWordMap A B hinj f hv hm

end
end HomPruneWord
