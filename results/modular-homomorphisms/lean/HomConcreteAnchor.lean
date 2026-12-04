import HomAnchorWordMap
import HomCommonInput
import HomFiniteDispatch
import HomOracleCompose

/-! Every selected anchor identification is an ordinary oracle problem on the original pin word. -/
namespace HomConcreteAnchor
open HomTransfer HomHardness HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomDenseNumbering HomQueryTables HomAnchorTables HomAnchorAssembler
variable {sig : Signature.{0}} {h m n : ℕ}

theorem explicit_spec (v : Fin n → Option (Fin h)) :
    PinTableSpec (explicitPins v) (pinValue v) := by
  intro x a
  change (x,a) ∈ explicitPins v ↔ _
  rw [explicitPins_iff]
  constructor
  · intro hx
    refine ⟨⟨x,by simp [HomExplicitSAT.pinDomain,hx]⟩,rfl,?_⟩
    simp [pinValue,hx]
  · rintro ⟨⟨y,hy⟩,rfl,rfl⟩
    exact (Option.some_get hy).symm

theorem asRows_rel (x : Input sig) : tableRelations (asRows x)=source x.rows := by
  funext r v
  apply propext
  change (∃ w ∈ (x.rows r).map Vector.ofFn, w.get=v) ↔ v ∈ x.rows r
  constructor
  · rintro ⟨_,hw,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have he : (Vector.ofFn u).get=u := by funext i; simp [Vector.get]
    exact he.symm ▸ hu
  · intro hv
    exact ⟨Vector.ofFn v,List.mem_map.mpr ⟨v,hv,rfl⟩,by funext i; simp [Vector.get]⟩

noncomputable def leaf (symbols : List sig.Symbol) (T : Rows sig h) (F : Finset (Finset (Fin h)))
    (bad : ∀ r,List (Row sig r m)) (q : ℕ) : CountingProblem :=
  ⟨HomRelCode.Pins sig h,HomRelCode.Pins.encode symbols,fun g =>
    homCount (anchorQuotient (source g.query.rows) (tableRelations T) (pinValue g.fixAt) F)
      (target bad) % q⟩

theorem leaf_value (symbols : List sig.Symbol) (T : Rows sig h) (F : Finset (Finset (Fin h)))
    (bad : ∀ r,List (Row sig r m)) (q : ℕ) (g : HomRelCode.Pins sig h) :
    (plainProblem symbols bad q).value (physicalQuery T F g)=(leaf symbols T F bad q).value g := by
  change Nat.card _ % q = homCount _ _ % q
  have he := Nat.card_congr (HomAnchorDense.homEquiv (asRows g.query) T (target bad)
    (explicitPins g.fixAt) (pinValue g.fixAt) (explicit_spec g.fixAt) F)
  rw [asRows_rel] at he
  exact congrArg (· % q) he

theorem leaf_reduce [Fintype sig.Symbol] (symbols : List sig.Symbol) (hs : ∀ r,r ∈ symbols)
    (T : Rows sig h) (F : Finset (Finset (Fin h))) (bad : ∀ r,List (Row sig r m)) (q : ℕ) :
    PolyTuringLe (leaf symbols T F bad q) (plainProblem symbols bad q) :=
  polyTuringLe_of_polyWordMap _ _ (prefix_injective (input_prefix symbols hs)) (physicalQuery T F)
    (leaf_value symbols T F bad q) (anchor_poly T F symbols)

end HomConcreteAnchor
#print axioms HomConcreteAnchor.leaf_value
#print axioms HomConcreteAnchor.leaf_reduce
