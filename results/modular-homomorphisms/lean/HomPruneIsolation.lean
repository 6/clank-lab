import HomPruneArbitrary

namespace HomPruneIsolation
variable {X V : Type*}

def keepGraph (S:SimpleGraph X) (P:Set X) : SimpleGraph X where
  Adj x y := S.Adj x y ∧ x∈P ∧ y∈P
  symm := by rintro x y ⟨h,hx,hy⟩; exact ⟨h.symm,hy,hx⟩
  loopless := by intro x h; exact S.loopless x h.1

noncomputable def fillPins (P:Set X) (pins:P→Option V) (parent:V) (x:X) : Option V := by
  classical
  exact if hx:x∈P then pins ⟨x,hx⟩ else some parent

noncomputable def restrict (S:SimpleGraph X) (G:SimpleGraph V) (P:Set X)
    (pins:P→Option V) (parent:V)
    (f:HomPrune.PinnedColoring (keepGraph S P) G (fillPins P pins parent)) :
    HomPrune.PinnedColoring (S.induce P) G pins where
  toFun x := f.toFun x
  map_adj h := f.map_adj ⟨h,Subtype.property _,Subtype.property _⟩
  pin_eq x v hv := f.pin_eq x v (by simpa [fillPins,x.property] using hv)

noncomputable def extend (S:SimpleGraph X) (G:SimpleGraph V) (P:Set X)
    (pins:P→Option V) (parent:V)
    (f:HomPrune.PinnedColoring (S.induce P) G pins) :
    HomPrune.PinnedColoring (keepGraph S P) G (fillPins P pins parent) := by
  classical
  refine ⟨(fun x=>if hx:x∈P then f.toFun ⟨x,hx⟩ else parent),?_,?_⟩
  · intro x y h
    simpa [h.2.1,h.2.2] using f.map_adj (show (S.induce P).Adj ⟨x,h.2.1⟩ ⟨y,h.2.2⟩ from h.1)
  · intro x v hv
    by_cases hx:x∈P
    · exact (dif_pos hx).trans (f.pin_eq ⟨x,hx⟩ v (by simpa [fillPins,hx] using hv))
    · have hv':parent=v := by simpa [fillPins,hx] using hv
      simpa [hx] using hv'

noncomputable def coloringEquiv (S:SimpleGraph X) (G:SimpleGraph V) (P:Set X)
    (pins:P→Option V) (parent:V) :
    HomPrune.PinnedColoring (keepGraph S P) G (fillPins P pins parent) ≃
      HomPrune.PinnedColoring (S.induce P) G pins where
  toFun := restrict S G P pins parent
  invFun := extend S G P pins parent
  left_inv f := by
    classical
    apply HomPrune.PinnedColoring.ext
    funext x
    by_cases hx:x∈P
    · simp [extend,restrict,hx]
    · have hp:=f.pin_eq x parent (by simp [fillPins,hx])
      simpa [extend,hx] using hp.symm
  right_inv f := by
    classical
    apply HomPrune.PinnedColoring.ext
    funext x
    simp [restrict,extend,x.property]

theorem count_eq (S:SimpleGraph X) (G:SimpleGraph V) (P:Set X)
    (pins:P→Option V) (parent:V) :
    Nat.card (HomPrune.PinnedColoring (keepGraph S P) G (fillPins P pins parent)) =
      Nat.card (HomPrune.PinnedColoring (S.induce P) G pins) :=
  Nat.card_congr (coloringEquiv S G P pins parent)
end HomPruneIsolation
