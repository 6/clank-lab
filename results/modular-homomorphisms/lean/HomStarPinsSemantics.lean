import HomEasyEvaluate
import HomParityControls
import HomRelCode
import HomBISBridge

namespace HomStarPinsSemantics
open HomTransfer HomRelCode HomExplicitSAT
open HomPhysicalSweep

def LoopFreeRows (rs : List (Fin 2 → Fin n)) : Prop := ∀ r ∈ rs, r 0 ≠ r 1

theorem pin_iff (pins : Fin n → Option (Fin h)) (f : Fin n → Fin h) :
    (∀ x : pinDomain pins, f x.1 = pinValue pins x) ↔
      ∀ x z, pins x = some z → f x = z := by
  constructor
  · intro hf x z hz
    have hx : x ∈ pinDomain pins := by simp [pinDomain,hz]
    simpa [pinValue,hz] using hf ⟨x,hx⟩
  · intro hf ⟨x,hx⟩
    cases hz : pins x with
    | none => simp [pinDomain,hz] at hx
    | some z => simpa [pinValue,hz] using hf x z hz

theorem preserves_iff (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs)
    (H : SimpleGraph (Fin h)) (f : Fin n → Fin h) :
    Preserves (source (fun _ : simpleGraphSignature.Symbol => rs))
      (simpleGraphRelations H) f ↔
      ∀ u v, (Undirected.graph rs).Adj u v → H.Adj (f u) (f v) := by
  constructor
  · intro hf u v huv
    obtain ⟨_,r,hr,hh|hh⟩ := huv
    · obtain ⟨rfl,rfl⟩ := hh
      exact hf () r hr
    · obtain ⟨rfl,rfl⟩ := hh
      exact (hf () r hr).symm
  · intro hf r t ht
    change (Fin 2 → Fin n) at t
    exact hf (t 0) (t 1) ⟨hl t ht,t,ht,Or.inl ⟨rfl,rfl⟩⟩

def relationalEquiv (g : Pins simpleGraphSignature h)
    (hl : LoopFreeRows (g.query.rows ())) (H : SimpleGraph (Fin h)) :
    PinnedHom (source g.query.rows) (simpleGraphRelations H) (pinValue g.fixAt) ≃
      HomPrune.PinnedColoring (Undirected.graph (g.query.rows ())) H g.fixAt where
  toFun f := ⟨f.1,fun {_} {_} hh => (preserves_iff _ hl H f.1).mp f.2.1 _ _ hh,
    (pin_iff _ _).mp f.2.2⟩
  invFun f := ⟨f.toFun,(preserves_iff _ hl H f.toFun).mpr (fun _ _ hh => f.map_adj hh),
    (pin_iff _ _).mpr f.pin_eq⟩
  left_inv f := rfl
  right_inv f := by cases f; rfl

theorem loop_zero (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (hl : ¬ LoopFreeRows (g.query.rows ())) :
    Nat.card (PinnedHom (source g.query.rows) (simpleGraphRelations H) (pinValue g.fixAt)) = 0 := by
  classical
  haveI : IsEmpty (PinnedHom (source g.query.rows) (simpleGraphRelations H) (pinValue g.fixAt)) := ⟨by
    intro f
    obtain ⟨r,hr,he⟩ : ∃ r : Fin 2 → Fin g.query.vertices, r ∈ g.query.rows () ∧ r 0 = r 1 := by
      simpa [LoopFreeRows] using hl
    have ha := f.2.1 () r hr
    simp [simpleGraphRelations,Function.comp_def,he] at ha⟩
  simp

def transportedPins {H : SimpleGraph (Fin h)} (g : Pins simpleGraphSignature h) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) :
    Fin g.query.vertices → Option (HomEasyEvaluate.Host leaf) :=
  fun v => (g.fixAt v).map e

def transportEquiv (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (leaf : Fin k → ℕ) (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) :
    HomPrune.PinnedColoring (Undirected.graph (g.query.rows ())) H g.fixAt ≃
      HomPrune.PinnedColoring (Undirected.graph (g.query.rows ())) (HomStarForest.graph (fun i => Fin (leaf i)))
        (transportedPins g leaf e) where
  toFun f := ⟨e ∘ f.toFun,fun {_} {_} ha => e.map_adj_iff.mpr (f.map_adj ha),by
    intro v z hz
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact congrArg e (f.pin_eq v w hw)⟩
  invFun f := ⟨e.symm ∘ f.toFun,fun {_} {_} ha => e.symm.map_adj_iff.mpr (f.map_adj ha),by
    intro v z hz
    have hh := f.pin_eq v (e z) (by simp [transportedPins,hz])
    simpa [Function.comp_def] using congrArg e.symm hh⟩
  left_inv f := by
    apply HomPrune.PinnedColoring.ext
    funext v
    exact e.symm_apply_apply (f.toFun v)
  right_inv f := by
    apply HomPrune.PinnedColoring.ext
    funext v
    exact e.apply_symm_apply (f.toFun v)

noncomputable def rowBits (rs : List (Fin 2 → Fin n)) : Fin n → Fin n → Bool :=
  by
    classical
    exact fun u v => decide ((Undirected.graph rs).Adj u v)

/-- This evaluates the complete standard pinned relational input, including row loops.
The loopless branch is the least-root product, with both orientations in each
fixed target-star component and the actual arbitrary pin predicates. -/
noncomputable def value {H : SimpleGraph (Fin h)} (g : Pins simpleGraphSignature h) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) : ℕ := by
  classical
  exact if LoopFreeRows (g.query.rows ()) then
    HomEasyEvaluate.evaluate leaf (rowBits (g.query.rows ()))
      (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e)) else 0

theorem value_correct (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (leaf : Fin k → ℕ) (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) :
    value g leaf e = Nat.card (PinnedHom (source g.query.rows)
      (simpleGraphRelations H) (pinValue g.fixAt)) := by
  classical
  unfold value
  split_ifs with hl
  · rw [HomEasyEvaluate.evaluate_correct leaf (Undirected.graph (g.query.rows ())) _
      (by intro i j; simp [rowBits])]
    exact (Nat.card_congr ((relationalEquiv g hl H).trans
      ((transportEquiv g H leaf e).trans
      (HomEasyEvaluate.pinnedMapsEquiv leaf _ _)))).symm
  · exact (loop_zero g H hl).symm

local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
theorem pinned_value (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (leaf : Fin k → ℕ) (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i)))
    (bad : ∀ r, List (Row simpleGraphSignature r h))
    (hb : target bad = simpleGraphRelations H) (p : ℕ) :
    (pinnedProblem (σ := simpleGraphSignature) (m := h) [()] bad p).value g =
      value g leaf e % p := by
  change Nat.card (PinnedHom _ (target bad) _) % p = _
  rw [hb,value_correct g H leaf e]

end HomStarPinsSemantics
