import Tree
import TableProofs

namespace PegProduct

structure Embedding (G : Board V) (H : Board W) where
  site : V → W
  injective : Function.Injective site
  edge : ∀ {a b}, G.adj a b → H.adj (site a) (site b)

/-- Two states agree with local states on one embedded window and with one exterior. -/
structure Window (G : Board V) (H : Board W) (localIn localOut : V → Prop)
    (globalIn globalOut : W → Prop) : Prop where
  liftReach : ∃ (e : Embedding G H) (outside : W → Prop),
    framed e.site outside localIn = globalIn ∧ framed e.site outside localOut = globalOut

theorem Window.reach {G : Board V} {H : Board W} {s t : V → Prop} {u v : W → Prop}
    (window : Window G H s t u v) (path : Reach G s t) : Reach H u v := by
  rcases window.liftReach with ⟨e, outside, start, finish⟩
  have result := path.frame e.site e.injective e.edge outside
  rwa [start, finish] at result

theorem Reach.iterate {G : Board V} (state : Nat → V → Prop) (k : Nat)
    (step : ∀ i, i < k → Reach G (state i) (state (i+1))) :
    Reach G (state 0) (state k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (ih (fun i hi => step i (by omega))).trans (step k (by omega))

abbrev starProduct (m n : Nat) := product (star m) (star n)

structure PumpPlan (m n : Nat) (x y : Sites (m+2) n) (hole : MacroSite) (row : Macro) where
  stage : Nat → Sites (m+2) n → Prop
  reducedStart : Sites (m+2) n → Prop
  smallerHole : Sites m n
  smallerLast : Sites m n
  smallerEdge : (starProduct m n).adj smallerHole smallerLast
  setup : Window (starProduct 3 1) (starProduct (m+2) n)
    (asState (occupiedExcept hole)) (asState (result (occupiedExcept hole) row.setup))
    (oneHole x) (stage 0)
  column :
    let a := result (occupiedExcept hole) row.setup
    let f := result (useHub a) row.forward
    let b := result (useHub f) row.backward
    ∀ i, i < n-1 →
      if i % 2 = 0 then
        Window (starProduct 3 1) (starProduct (m+2) n)
          (asState (useHub a)) (asState f) (stage i) (stage (i+1))
      else
        Window (starProduct 3 1) (starProduct (m+2) n)
          (asState (useHub f)) (asState b) (stage i) (stage (i+1))
  finish :
    let a := result (occupiedExcept hole) row.setup
    let f := result (useHub a) row.forward
    Window (starProduct 3 1) (starProduct (m+2) n)
      (asState (readyForFinish a f (decide ((n-1) % 2 = 1)))) (asState (emptyNewRungs hole))
      (stage (n-1)) reducedStart
  reduce : Window (starProduct m n) (starProduct (m+2) n)
    (oneHole smallerHole) (singleton smallerLast) reducedStart (singleton y)

def PumpGeometry : Prop :=
  ∀ m n, 2 ≤ m → 2 ≤ n → ∀ x y, (starProduct (m+2) n).adj x y →
    ∃ hole : MacroSite, hole.1.val < 2 ∧
      Nonempty (PumpPlan m n x y hole (macroRow hole (decide ((n-1) % 2 = 1))))

theorem pump_of_geometry (geometry : PumpGeometry) (m n : Nat)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (smaller : Tile m n) : Tile (m+2) n := by
  apply thick_tile (m+2) n (by omega) hn
  intro x y edge
  obtain ⟨hole, small, ⟨plan⟩⟩ := geometry m n hm hn x y edge
  have proof := allMacroProofs hole small (decide ((n-1) % 2 = 1))
  obtain ⟨_, trace, _, _⟩ := smaller _ _ plan.smallerEdge
  have bulk : Reach (starProduct (m+2) n) (plan.stage 0) (plan.stage (n-1)) := by
    apply Reach.iterate
    intro i hi
    have column := plan.column i hi
    by_cases even : i % 2 = 0
    · exact (show Window _ _ _ _ _ _ by simpa [even] using column).reach proof.forward
    · exact (show Window _ _ _ _ _ _ by simpa [even] using column).reach proof.backward
  exact (plan.setup.reach proof.setup).trans
    (bulk.trans ((plan.finish.reach proof.finish).trans (plan.reduce.reach trace.reach)))

def SpanningGeometry : Prop := ∀ (g h : Nat), 2 ≤ g → 2 ≤ h →
  ∀ (G : Board (Fin g)) (H : Board (Fin h)), Good G → Good H →
  ∀ x, ∃ (root : TileEmbedding (product G H)) (v : Sites root.m root.n),
    root.site v = x ∧ TileTree (product G H) root full

theorem assembly_of_geometry (geometry : SpanningGeometry) (tiles : AllTiles) : Claim := by
  intro g h hg hh G H goodG goodH x
  obtain ⟨root, v, rfl, tree⟩ := geometry g h hg hh G H goodG goodH x
  exact tree.solves tiles v

end PegProduct
