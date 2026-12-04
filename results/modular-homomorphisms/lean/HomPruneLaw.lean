import HomPruneCleanupPoly
import HomPruneIsolation
set_option linter.unnecessarySimpa false
namespace HomPruneWord
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomPrune
noncomputable section
attribute [local instance] Classical.propDecidable

def RowColoring {X V:Type} (rs:List (Fin 2→X)) (G:SimpleGraph V) (pins:X→Option V) :=
 {f:X→V // (∀r∈rs,G.Adj (f (r 0)) (f (r 1))) ∧ ∀x v,pins x=some v→f x=v}

def rowGraph {X:Type} (rs:List (Fin 2→X)) : SimpleGraph X where
 Adj x y := x≠y ∧ ∃r∈rs,(r 0=x ∧ r 1=y) ∨ (r 0=y ∧ r 1=x)
 symm := by rintro x y ⟨hne,r,hr,h|h⟩; exact ⟨hne.symm,r,hr,Or.inr h⟩;exact ⟨hne.symm,r,hr,Or.inl h⟩
 loopless := by intro x h;exact h.1 rfl

def NoLoops {X:Type} (rs:List (Fin 2→X)) : Prop := ∀r∈rs,r 0≠r 1

def rowColoringEquiv {X V:Type} (rs:List (Fin 2→X)) (G:SimpleGraph V) (pins:X→Option V)
 (hl:NoLoops rs) : RowColoring rs G pins ≃ PinnedColoring (rowGraph rs) G pins where
 toFun f:=⟨f.1,by rintro x y ⟨hne,r,hr,h|h⟩; rcases h with ⟨rfl,rfl⟩;exact f.2.1 r hr;rcases h with ⟨rfl,rfl⟩;exact (f.2.1 r hr).symm,f.2.2⟩
 invFun f:=⟨f.toFun,(fun r hr=>f.map_adj ⟨hl r hr,r,hr,Or.inl ⟨rfl,rfl⟩⟩),@f.pin_eq⟩
 left_inv f:=Subtype.ext rfl
 right_inv f:=by apply PinnedColoring.ext;rfl

theorem row_empty_of_loop {X V:Type} (rs:List (Fin 2→X)) (G:SimpleGraph V) (pins:X→Option V)
 (hl:¬NoLoops rs) : Nat.card (RowColoring rs G pins)=0 := by
 classical
 obtain ⟨r,hr⟩:=not_forall.mp hl
 obtain ⟨hr,he⟩:=_root_.not_imp.mp hr
 have hh:r 0=r 1:=Classical.not_not.mp he
 apply Nat.card_eq_zero.mpr
 exact Or.inl ⟨fun f=>(f.2.1 r hr).ne (congrArg f.1 hh)⟩

theorem flags_nil_iff {h:ℕ} (bad:Bool→Option (Fin h)→Bool)
 (es:List (Bool×Option (Fin h))) :
 HomPrunePinWord.flags bad es=[] ↔ ∀e∈es,bad e.1 e.2=false := by
 simp only [HomPrunePinWord.flags,List.flatMap_eq_nil_iff,List.mem_reverse]
 constructor
 · intro hh e he
   have ht:=hh e he
   cases hb:bad e.1 e.2 <;> simp_all
 · intro hh e he
   simp [hh e he]

theorem conflicts_nil_iff {X:Type} (drop:X→Bool) (rs:List (Fin 2→X)) :
 (rs.reverse.flatMap (fun r=>if drop (r 0)&&drop (r 1) then [true] else []))=[] ↔
 ∀r∈rs,¬(drop (r 0)=true ∧ drop (r 1)=true) := by
 simp only [List.flatMap_eq_nil_iff,List.mem_reverse]
 constructor
 · intro hh r hr
   have ht:=hh r hr
   cases h0:drop (r 0) <;> cases h1:drop (r 1) <;> simp_all
 · intro hh r hr
   cases h0:drop (r 0) <;> cases h1:drop (r 1) <;> simp_all


def hostDrop {h:ℕ} (D:Set (Fin h)) (v:Fin h) : Bool := by
 classical
 exact decide (v∈D)

theorem sourceDrop_correct {h:ℕ} (D:Set (Fin h)) (g:Pins simpleGraphSignature h)
 (x:Fin g.query.vertices) :
 HomPruneInputWord.sourceDrop (hostDrop D) g x=true ↔ removed g.fixAt D x := by
 classical
 cases hh:g.fixAt x with
 | none=>simp [HomPruneInputWord.sourceDrop,HomPruneInputWord.dropPin,hh,removed]
 | some v=>simp [HomPruneInputWord.sourceDrop,HomPruneInputWord.dropPin,hh,removed,hostDrop]

theorem force_correct {h:ℕ} (D:Set (Fin h)) (g:Pins simpleGraphSignature h)
 (hl:NoLoops (g.query.rows ())) (x:Fin g.query.vertices) :
 force (hostDrop D) g x=true ↔ forced (rowGraph (g.query.rows ())) g.fixAt D x := by
 rw [force,HomPruneForceWord.sweep_true]
 simp only [Bool.false_eq_true,false_or]
 constructor
 · rintro ⟨r,hr,⟨hx,hd⟩|⟨hx,hd⟩⟩
   · exact ⟨r 0,(sourceDrop_correct D g _).mp hd, (hl r hr).symm |> fun hn=>⟨hx ▸ hn,r,hr,Or.inr ⟨rfl,hx⟩⟩⟩
   · exact ⟨r 1,(sourceDrop_correct D g _).mp hd, ⟨hx ▸ hl r hr,r,hr,Or.inl ⟨hx,rfl⟩⟩⟩
 · rintro ⟨y,hy,_,r,hr,⟨h0,h1⟩|⟨h0,h1⟩⟩
   · exact ⟨r,hr,Or.inr ⟨h0,(sourceDrop_correct D g _).mpr (h1 ▸ hy)⟩⟩
   · exact ⟨r,hr,Or.inl ⟨h1,(sourceDrop_correct D g _).mpr (h0 ▸ hy)⟩⟩

theorem badFlags_nil_iff {h:ℕ} (D:Set (Fin h)) (parent:Fin h)
 (g:Pins simpleGraphSignature h) (hl:NoLoops (g.query.rows ())) :
 badFlags (hostDrop D) (HomPrunePinWord.badPin (hostDrop D) parent) g=[] ↔
 preprocessingConsistent (rowGraph (g.query.rows ())) g.fixAt D parent := by
 classical
 rw [badFlags,List.append_eq_nil_iff,flags_nil_iff]
 simp only [entries,List.mem_ofFn]
 rw [HomPruneFilterWord.conflicts,conflicts_nil_iff]
 constructor
 · rintro ⟨hp,he⟩
   constructor
   · rintro x y hx hy ⟨_,r,hr,⟨h0,h1⟩|⟨h0,h1⟩⟩
     · exact he r hr ⟨(sourceDrop_correct D g _).mpr (h0 ▸ hx),
         (sourceDrop_correct D g _).mpr (h1 ▸ hy)⟩
     · exact he r hr ⟨(sourceDrop_correct D g _).mpr (h0 ▸ hy),
         (sourceDrop_correct D g _).mpr (h1 ▸ hx)⟩
   · intro x hx hf v hv
     by_contra hne
     have hb:= (HomPrunePinWord.badPin_true (hostDrop D) parent (force (hostDrop D) g x) (g.fixAt x)).mpr
       ⟨(force_correct D g hl x).mpr hf,v,hv,
        by simpa [hostDrop] using (show v∉D from fun hd=>hx ⟨v,hd,hv⟩),hne⟩
     have hh:=hp (force (hostDrop D) g x,g.fixAt x) ⟨x,rfl⟩
     simp [hb] at hh
 · intro hc
   constructor
   · rintro e ⟨x,rfl⟩
     apply Bool.eq_false_iff.mpr
     intro hb
     obtain ⟨hf,v,hv,hd,hne⟩:=(HomPrunePinWord.badPin_true _ _ _ _).mp hb
     exact hne (hc.2 x (by
       rintro ⟨w,hw,hp⟩
       have he:w=v:=Option.some.inj (hp.symm.trans hv)
       subst w
       simpa [hostDrop,hw] using hd) ((force_correct D g hl x).mp hf) v hv)
   · intro r hr ⟨h0,h1⟩
     exact hc.1 (r 0) (r 1) ((sourceDrop_correct D g _).mp h0)
       ((sourceDrop_correct D g _).mp h1) ⟨hl r hr,r,hr,Or.inl ⟨rfl,rfl⟩⟩


theorem kept_graph {h:ℕ} (D:Set (Fin h)) (g:Pins simpleGraphSignature h) :
 rowGraph (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ())) =
 HomPruneIsolation.keepGraph (rowGraph (g.query.rows ())) {x | ¬removed g.fixAt D x} := by
 classical
 apply SimpleGraph.ext
 funext x y
 apply propext
 have hm:∀r:Fin 2→Fin g.query.vertices,
     r∈HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ()) ↔
     r∈g.query.rows () ∧ HomPruneInputWord.sourceDrop (hostDrop D) g (r 0)=false ∧
       HomPruneInputWord.sourceDrop (hostDrop D) g (r 1)=false := by
   intro r
   cases h0:HomPruneInputWord.sourceDrop (hostDrop D) g (r 0) <;>
    cases h1:HomPruneInputWord.sourceDrop (hostDrop D) g (r 1) <;>
     simp [HomPruneFilterWord.kept,h0,h1]
 simp only [rowGraph,HomPruneIsolation.keepGraph,hm,Set.mem_setOf_eq]
 constructor
 · rintro ⟨hne,r,⟨hr,h0,h1⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · exact ⟨⟨hne,r,hr,Or.inl ⟨rfl,rfl⟩⟩,
       fun hx=>by simpa [(sourceDrop_correct D g _).mpr hx] using h0,
       fun hy=>by simpa [(sourceDrop_correct D g _).mpr hy] using h1⟩
   · exact ⟨⟨hne,r,hr,Or.inr ⟨rfl,rfl⟩⟩,
       fun hx=>by simpa [(sourceDrop_correct D g _).mpr hx] using h1,
       fun hy=>by simpa [(sourceDrop_correct D g _).mpr hy] using h0⟩
 · rintro ⟨⟨hne,r,hr,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,hx,hy⟩
   · exact ⟨hne,r,⟨hr,Bool.eq_false_iff.mpr (fun ht=>hx ((sourceDrop_correct D g _).mp ht)),
       Bool.eq_false_iff.mpr (fun ht=>hy ((sourceDrop_correct D g _).mp ht))⟩,Or.inl ⟨rfl,rfl⟩⟩
   · exact ⟨hne,r,⟨hr,Bool.eq_false_iff.mpr (fun ht=>hy ((sourceDrop_correct D g _).mp ht)),
       Bool.eq_false_iff.mpr (fun ht=>hx ((sourceDrop_correct D g _).mp ht))⟩,Or.inr ⟨rfl,rfl⟩⟩

/-- The retained rows preserve exactly the graph on unremoved vertices;
removed vertices remain only as isolated, parent-pinned placeholders. -/
theorem semantic_cleanup_mod {h p:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (parent:Fin h) (hp:p.Prime) (hD:SiblingLeaves G D parent) (hd:Nat.card D=p)
 (g:Pins simpleGraphSignature h) (hl:NoLoops (g.query.rows ()))
 (hc:badFlags (hostDrop D) (HomPrunePinWord.badPin (hostDrop D) parent) g=[]) :
 Nat.card (RowColoring (g.query.rows ()) G g.fixAt) ≡
 Nat.card (RowColoring
  (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ()))
  (G.induce Dᶜ)
  (HomPruneIsolation.fillPins {x | ¬removed g.fixAt D x}
   (restrictPins (prePins (rowGraph (g.query.rows ())) g.fixAt D parent) (prePins_outside hD))
    ⟨parent,hD.parent_outside⟩)) [MOD p] := by
 classical
 have hkl:NoLoops (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ())) := by
   intro r hr
   exact hl r (List.mem_filter.mp hr).1
 rw [Nat.card_congr (rowColoringEquiv _ _ _ hl),
     Nat.card_congr (rowColoringEquiv _ _ _ hkl),kept_graph,
     HomPruneIsolation.count_eq]
 exact arbitrary_pins_delete hp hD hd ((badFlags_nil_iff D parent g hl).mp hc)


def recode {h k:ℕ} (D:Set (Fin h)) (e:Fin k≃↥(Dᶜ)) (parent:↥(Dᶜ)) (v:Fin h) : Fin k := by
 classical
 exact if hv:v∈D then e.symm parent else e.symm ⟨v,hv⟩

def rewrite {h k:ℕ} (D:Set (Fin h)) (e:Fin k≃↥(Dᶜ)) (parent:↥(Dᶜ)) :
 Bool→Option (Fin h)→Option (Fin k) :=
 HomPrunePinWord.newPin (hostDrop D) (recode D e parent) (e.symm parent)

theorem restrictPins_map {X V:Type} {D:Set V} (pins:X→Option V)
 (outside:∀x v,pins x=some v→v∉D) (x:X) :
 Option.map Subtype.val (restrictPins pins outside x)=pins x := by
 unfold restrictPins
 split <;> simp_all

theorem fill_restrict_map {X V:Type} {D:Set V} (P:Set X)
 (pins:P→Option V) (outside:∀x v,pins x=some v→v∉D) (parent:↥(Dᶜ)) (x:X) :
 Option.map Subtype.val (HomPruneIsolation.fillPins P (restrictPins pins outside) parent x)=
 (if hx:x∈P then pins ⟨x,hx⟩ else some parent.val) := by
 classical
 by_cases hx:x∈P
 · simpa only [HomPruneIsolation.fillPins,dif_pos hx] using restrictPins_map pins outside ⟨x,hx⟩
 · simp only [HomPruneIsolation.fillPins,dif_neg hx]
   rfl

theorem rewrite_correct {h k:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (e:Fin k≃↥(Dᶜ)) (parent:Fin h) (hD:SiblingLeaves G D parent)
 (g:Pins simpleGraphSignature h) (hl:NoLoops (g.query.rows ())) (x:Fin g.query.vertices) :
 Option.map e (rewrite D e ⟨parent,hD.parent_outside⟩ (force (hostDrop D) g x) (g.fixAt x)) =
 HomPruneIsolation.fillPins {x | ¬removed g.fixAt D x}
  (restrictPins (prePins (rowGraph (g.query.rows ())) g.fixAt D parent) (prePins_outside hD))
  ⟨parent,hD.parent_outside⟩ x := by
 classical
 apply Option.map_injective Subtype.val_injective
 rw [fill_restrict_map]
 have hf:=force_correct D g hl x
 cases hp:g.fixAt x with
 | none=>
   have hn:¬removed g.fixAt D x:=by simp [removed,hp]
   cases hh:force (hostDrop D) g x <;>
    simp [rewrite,HomPrunePinWord.newPin,hn,prePins,hp,←hf,hh]
 | some v=>
   by_cases hv:v∈D
   · have hx:removed g.fixAt D x:=⟨v,hv,hp⟩
     simp [rewrite,HomPrunePinWord.newPin,hostDrop,hv,hx,hp]
   · have hn:¬removed g.fixAt D x:=by simpa [removed,hp] using hv
     cases hh:force (hostDrop D) g x <;>
      simp [rewrite,HomPrunePinWord.newPin,hostDrop,hv,recode,hn,prePins,hp,←hf,hh]

def pullGraph {A B:Type} (G:SimpleGraph B) (e:A≃B) : SimpleGraph A where
 Adj a b:=G.Adj (e a) (e b)
 symm:=by intro a b h; exact h.symm
 loopless:=fun _=>G.loopless _

def rowTargetEquiv {X A B:Type} (rs:List (Fin 2→X)) (G:SimpleGraph B)
 (e:A≃B) (pins:X→Option A) :
 RowColoring rs (pullGraph G e) pins ≃ RowColoring rs G (fun x=>(pins x).map e) where
 toFun f:=⟨fun x=>e (f.1 x),f.2.1,by
   intro x v hv
   obtain ⟨a,ha,rfl⟩:=Option.map_eq_some_iff.mp hv
   exact congrArg e (f.2.2 x a ha)⟩
 invFun f:=⟨fun x=>e.symm (f.1 x),by
   intro r hr
   simpa [pullGraph] using f.2.1 r hr,by
   intro x v hv
   have hh:=f.2.2 x (e v) (by simp [hv])
   simpa using congrArg e.symm hh⟩
 left_inv f:=Subtype.ext (by funext x;exact e.symm_apply_apply _)
 right_inv f:=Subtype.ext (by funext x;exact e.apply_symm_apply _)

theorem physical_clean_mod {h k p:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (parent:Fin h) (hp:p.Prime) (hD:SiblingLeaves G D parent) (hd:Nat.card D=p)
 (e:Fin k≃↥(Dᶜ)) (g:Pins simpleGraphSignature h) (hl:NoLoops (g.query.rows ()))
 (hc:badFlags (hostDrop D) (HomPrunePinWord.badPin (hostDrop D) parent) g=[]) :
 Nat.card (RowColoring (g.query.rows ()) G g.fixAt) ≡
 Nat.card (RowColoring
  ((cleaned (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩) g).query.rows ())
  (pullGraph (G.induce Dᶜ) e)
  (cleaned (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩) g).fixAt) [MOD p] := by
 rw [Nat.card_congr (rowTargetEquiv _ _ e _)]
 have hh:=semantic_cleanup_mod G D parent hp hD hd g hl hc
 have he: (fun x=>Option.map e
    ((cleaned (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩) g).fixAt x)) =
  HomPruneIsolation.fillPins {x | ¬removed g.fixAt D x}
   (restrictPins (prePins (rowGraph (g.query.rows ())) g.fixAt D parent) (prePins_outside hD))
    ⟨parent,hD.parent_outside⟩ := by
  funext x
  exact rewrite_correct G D e parent hD g hl x
 rw [he]
 exact hh


theorem zeroInput_card {k:ℕ} (G:SimpleGraph (Fin k)) :
 Nat.card (RowColoring ((zeroInput k).query.rows ()) G (zeroInput k).fixAt)=0 := by
 apply row_empty_of_loop
 intro hl
 exact hl (fun _=>(0:Fin 1)) (List.mem_singleton_self _) rfl

theorem kept_loop {h:ℕ} (D:Set (Fin h)) (parent:Fin h)
 (g:Pins simpleGraphSignature h)
 (hc:badFlags (hostDrop D) (HomPrunePinWord.badPin (hostDrop D) parent) g=[])
 (hl:¬NoLoops (g.query.rows ())) :
 ¬NoLoops (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ())) := by
 classical
 obtain ⟨r,hr⟩:=not_forall.mp hl
 obtain ⟨hr,he⟩:=_root_.not_imp.mp hr
 have he:r 0=r 1:=Classical.not_not.mp he
 have hh:=(List.append_eq_nil_iff.mp hc).2
 have hn:=(conflicts_nil_iff (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ())).mp hh
 have hd:HomPruneInputWord.sourceDrop (hostDrop D) g (r 0)=false := by
   apply Bool.eq_false_iff.mpr
   intro ht
   exact hn r hr ⟨ht,he ▸ ht⟩
 have hm:r∈HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop (hostDrop D) g) (g.query.rows ()) := by
   simp [HomPruneFilterWord.kept,hr,←he,hd]
 exact fun hkl=>hkl r hm he

/-- Exact all-row law for the physical parser's typed cleanup map, including
repeated rows, either orientation, loops, arbitrary pins and empty inputs. -/
theorem cleanup_mod {h k p:ℕ} (G:SimpleGraph (Fin h)) (D:Set (Fin h))
 (parent:Fin h) (hp:p.Prime) (hD:SiblingLeaves G D parent) (hd:Nat.card D=p)
 (e:Fin k≃↥(Dᶜ)) (g:Pins simpleGraphSignature h) :
 Nat.card (RowColoring (g.query.rows ()) G g.fixAt) ≡
 Nat.card (RowColoring
  ((cleanupInput (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩)
    (HomPrunePinWord.badPin (hostDrop D) parent) g).query.rows ())
  (pullGraph (G.induce Dᶜ) e)
  (cleanupInput (hostDrop D) (rewrite D e ⟨parent,hD.parent_outside⟩)
    (HomPrunePinWord.badPin (hostDrop D) parent) g).fixAt) [MOD p] := by
 classical
 by_cases hc:badFlags (hostDrop D) (HomPrunePinWord.badPin (hostDrop D) parent) g=[]
 · simp only [cleanupInput]
   rw [if_pos hc]
   by_cases hl:NoLoops (g.query.rows ())
   · exact physical_clean_mod G D parent hp hD hd e g hl hc
   · rw [row_empty_of_loop _ _ _ hl]
     dsimp only [cleaned]
     rw [row_empty_of_loop _ _ _ (kept_loop D parent g hc hl)]
 · simp only [cleanupInput]
   rw [if_neg hc,zeroInput_card]
   by_cases hl:NoLoops (g.query.rows ())
   · rw [Nat.card_congr (rowColoringEquiv _ _ _ hl),
       inconsistent_zero hD (fun hh=>hc ((badFlags_nil_iff D parent g hl).mpr hh))]
   · rw [row_empty_of_loop _ _ _ hl]

end
end HomPruneWord
