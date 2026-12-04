
import HomPrune

namespace HomPrune

variable {X V : Type*} {S : SimpleGraph X} {G : SimpleGraph V}
  {pins : X → Option V} {D : Set V} {parent : V}

def removed (pins : X → Option V) (D : Set V) (x : X) : Prop :=
  ∃ d ∈ D, pins x = some d

def forced (S : SimpleGraph X) (pins : X → Option V) (D : Set V) (x : X) : Prop :=
  ∃ y, removed pins D y ∧ S.Adj x y

def preprocessingConsistent (S : SimpleGraph X) (pins : X → Option V) (D : Set V)
    (parent : V) : Prop :=
  (∀ x y, removed pins D x → removed pins D y → ¬ S.Adj x y) ∧
  (∀ x, ¬ removed pins D x → forced S pins D x →
    ∀ v, pins x = some v → v = parent)

noncomputable def prePins (S : SimpleGraph X) (pins : X → Option V)
    (D : Set V) (parent : V) (x : {x // ¬ removed pins D x}) : Option V := by
  classical
  exact if forced S pins D x then some parent else pins x

theorem original_consistent (hD : SiblingLeaves G D parent)
    (f : PinnedColoring S G pins) : preprocessingConsistent S pins D parent := by
  constructor
  · intro x y hx hy hxy
    obtain ⟨d, hd, hpin⟩ := hx
    obtain ⟨e, he, hpin'⟩ := hy
    have hadj : G.Adj d e := by simpa [f.pin_eq x d hpin, f.pin_eq y e hpin'] using f.map_adj hxy
    have heq := (hD.adj_iff_parent d hd e).mp hadj
    exact hD.parent_outside (heq ▸ he)
  · intro x hx hforce v hpin
    obtain ⟨y, ⟨d, hd, hpind⟩, hxy⟩ := hforce
    have hadj : G.Adj d v := by
      simpa [f.pin_eq x v hpin, f.pin_eq y d hpind] using (f.map_adj hxy).symm
    exact (hD.adj_iff_parent d hd v).mp hadj

theorem prePins_outside (hD : SiblingLeaves G D parent)
    (x : {x // ¬ removed pins D x}) (v : V)
    (hv : prePins S pins D parent x = some v) : v ∉ D := by
  classical
  by_cases hf : forced S pins D x
  · have h : v = parent := by simpa [prePins, hf] using hv.symm
    exact h ▸ hD.parent_outside
  · have h : pins x = some v := by simpa [prePins, hf] using hv
    exact fun hd => x.property ⟨v, hd, h⟩

noncomputable def restrictPre (hD : SiblingLeaves G D parent)
    (f : PinnedColoring S G pins) :
    PinnedColoring (S.induce {x | ¬ removed pins D x}) G (prePins S pins D parent) where
  toFun x := f.toFun x
  map_adj h := f.map_adj h
  pin_eq x v hv := by
    classical
    by_cases hf : forced S pins D x
    · have he : parent = v := by simpa [prePins, hf] using hv
      obtain ⟨y, ⟨d, hd, hy⟩, hxy⟩ := hf
      have hG : G.Adj d (f.toFun x) := by
        simpa [f.pin_eq y d hy] using (f.map_adj hxy).symm
      exact ((hD.adj_iff_parent d hd _).mp hG).trans he
    · exact f.pin_eq x v (by simpa [prePins, hf] using hv)

noncomputable def deletedValue (pins : X → Option V) (D : Set V) (x : X)
    (hx : removed pins D x) : V := Classical.choose hx

theorem deletedValue_spec (x : X) (hx : removed pins D x) :
    deletedValue pins D x hx ∈ D ∧ pins x = some (deletedValue pins D x hx) :=
  Classical.choose_spec hx

noncomputable def restorePre (hD : SiblingLeaves G D parent)
    (hc : preprocessingConsistent S pins D parent)
    (f : PinnedColoring (S.induce {x | ¬ removed pins D x}) G
      (prePins S pins D parent)) : PinnedColoring S G pins := by
  classical
  let g (x : X) : V :=
    if hx : removed pins D x then deletedValue pins D x hx else f.toFun ⟨x,hx⟩
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : removed pins D x
    · by_cases hy : removed pins D y
      · exact False.elim (hc.1 x y hx hy hxy)
      · have hf : forced S pins D y := ⟨x, hx, hxy.symm⟩
        have hp : f.toFun ⟨y,hy⟩ = parent :=
          f.pin_eq ⟨y,hy⟩ parent (by simp [prePins, hf])
        simp only [g, dif_pos hx, dif_neg hy, hp]
        exact (hD.adj_iff_parent _ (deletedValue_spec x hx).1 _).mpr rfl
    · by_cases hy : removed pins D y
      · have hf : forced S pins D x := ⟨y, hy, hxy⟩
        have hp : f.toFun ⟨x,hx⟩ = parent :=
          f.pin_eq ⟨x,hx⟩ parent (by simp [prePins, hf])
        simp only [g, dif_neg hx, dif_pos hy, hp]
        exact ((hD.adj_iff_parent _ (deletedValue_spec y hy).1 _).mpr rfl).symm
      · simpa [g, hx, hy] using f.map_adj (show (S.induce {x | ¬ removed pins D x}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
  · intro x v hv
    by_cases hx : removed pins D x
    · have he : deletedValue pins D x hx = v := Option.some.inj ((deletedValue_spec x hx).2.symm.trans hv)
      simp [g, hx, he]
    · by_cases hf : forced S pins D x
      · have hp : f.toFun ⟨x,hx⟩ = parent :=
          f.pin_eq ⟨x,hx⟩ parent (by simp [prePins, hf])
        simpa [g, hx, hp] using (hc.2 x hx hf v hv).symm
      · simpa [g, hx] using f.pin_eq ⟨x,hx⟩ v (by simpa [prePins, hf] using hv)

noncomputable def preprocessingEquiv (hD : SiblingLeaves G D parent)
    (hc : preprocessingConsistent S pins D parent) :
    PinnedColoring S G pins ≃
      PinnedColoring (S.induce {x | ¬ removed pins D x}) G
        (prePins S pins D parent) where
  toFun := restrictPre hD
  invFun := restorePre hD hc
  left_inv f := by
    classical
    apply PinnedColoring.ext
    funext x
    by_cases hx : removed pins D x
    · simpa [restorePre, hx] using (f.pin_eq x _ (deletedValue_spec x hx).2).symm
    · simp [restorePre, restrictPre, hx]
  right_inv f := by
    classical
    apply PinnedColoring.ext
    funext x
    have hx : ¬ removed pins D x.val := x.property
    simp [restorePre, restrictPre, hx]

theorem arbitrary_pins_delete [Finite X] [Finite V] {p : ℕ} (hp : p.Prime)
    (hD : SiblingLeaves G D parent) (hcard : Nat.card D = p)
    (hc : preprocessingConsistent S pins D parent) :
    Nat.card (PinnedColoring S G pins) ≡
      Nat.card (PinnedColoring
        ((S.induce {x | ¬ removed pins D x}))
        (G.induce Dᶜ)
        (restrictPins (prePins S pins D parent) (prePins_outside hD))) [MOD p] := by
  rw [Nat.card_congr (preprocessingEquiv hD hc)]
  exact card_modEq_delete_sibling_leaves hp hD hcard (prePins_outside hD)

theorem inconsistent_zero [Finite X] [Finite V] (hD : SiblingLeaves G D parent)
    (hc : ¬ preprocessingConsistent S pins D parent) :
    Nat.card (PinnedColoring S G pins) = 0 := by
  letI : IsEmpty (PinnedColoring S G pins) := ⟨fun f => hc (original_consistent hD f)⟩
  simp [Nat.card]

end HomPrune

#print axioms HomPrune.arbitrary_pins_delete

#print axioms HomPrune.inconsistent_zero
