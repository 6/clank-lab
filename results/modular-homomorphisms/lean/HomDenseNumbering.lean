import HomGuessList

open HomTransfer HomRelDigits HomDigits HomQueryTables Relation
open scoped BigOperators

namespace HomDenseNumbering
universe u
variable {n : ℕ}

theorem representatives_nodup (edges : List (Edge n)) : (representatives edges).Nodup := by
  exact (List.nodup_ofFn_ofInjective Function.injective_id).filter _

/-- Dense class labels are positions in the list of actual least representatives. -/
def denseEquiv (edges : List (Edge n)) : Fin (representatives edges).length ≃ Representative edges where
  toFun i := ⟨(representatives edges).get i,List.get_mem _ i⟩
  invFun x := ⟨(representatives edges).idxOf x.val,List.idxOf_lt_length_iff.mpr x.property⟩
  left_inv i := Fin.ext (List.get_idxOf (representatives_nodup edges) i)
  right_inv x := Subtype.ext (List.idxOf_get (List.idxOf_lt_length_iff.mpr x.property))

def number (edges : List (Edge n)) (x : Fin n) : Fin (representatives edges).length :=
  (denseEquiv edges).symm (repMap edges x)

@[simp] theorem denseEquiv_number (edges : List (Edge n)) (x : Fin n) :
    denseEquiv edges (number edges x)=repMap edges x := (denseEquiv edges).apply_symm_apply _

theorem number_eq_iff (edges : List (Edge n)) (x y : Fin n) :
    number edges x=number edges y ↔ EqvGen (edgeRel edges) x y := by
  rw [← repMap_eq_iff edges x y]
  exact (denseEquiv edges).symm.injective.eq_iff

theorem number_surjective (edges : List (Edge n)) : Function.Surjective (number edges) :=
  (denseEquiv edges).symm.surjective.comp (repMap_surjective edges)

/-- Every dense vertex is one real class; isolated source vertices are included. -/
theorem no_phantom_classes (edges : List (Edge n)) (i : Fin (representatives edges).length) :
    ∃ x : Fin n,number edges x=i := number_surjective edges i

theorem number_least (edges : List (Edge n)) (x y : Fin n)
    (he : EqvGen (edgeRel edges) x y) : (denseEquiv edges (number edges x)).val ≤ y := by
  rw [denseEquiv_number]
  exact labelTable_least edges x y he

@[simp] theorem zero_classes (edges : List (Edge 0)) : (representatives edges).length=0 := by
  exact Nat.eq_zero_of_le_zero (representatives_length edges)

variable {σ : Signature.{u}} {A : Type}

/-- Ordered rows are mapped coordinatewise; row coordinates are preserved and duplicate rows are removed harmlessly. -/
def denseRows (edges : List (Edge n)) (rows : Rows σ n) : Rows σ (representatives edges).length :=
  fun r => (quotientRows edges rows r).map (Vector.map (denseEquiv edges).symm)

theorem denseRows_length (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol) :
    (denseRows edges rows r).length ≤ (rows r).length := by
  simpa [denseRows] using quotientRows_length edges rows r

theorem denseRows_refine (edges : List (Edge n)) (rows : Rows σ n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Fin (representatives edges).length) :
    tableRelations (denseRows edges rows) r row ↔
      quotientTableRelations edges rows r (denseEquiv edges ∘ row) := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨w,hw,by funext j; simp [Vector.get,Function.comp_def]⟩
  · rintro ⟨v,hv,he⟩
    refine ⟨v.map (denseEquiv edges).symm,List.mem_map_of_mem hv,?_⟩
    funext j
    have hj := congrArg (denseEquiv edges).symm (congrFun he j)
    simpa [Vector.get,Function.comp_def] using hj

/-- Pin words use the same class numbering; repeated pins keep their semantics. -/
def densePins [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    Option (Pins (representatives edges).length A) :=
  (quotientPins edges pins).map fun out => out.map fun p => ((denseEquiv edges).symm p.1,p.2)

@[simp] theorem densePins_none [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    densePins edges pins=none ↔ quotientPins edges pins=none := by
  exact Option.map_eq_none_iff

theorem densePins_refine [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : List (Representative edges × A)) (_hout : quotientPins edges pins=some out)
    (x : Fin (representatives edges).length) (a : A) :
    pinRel (out.map (fun p => ((denseEquiv edges).symm p.1,p.2))) x a ↔
      typedPinRel out (denseEquiv edges x) a := by
  constructor
  · rintro hh
    obtain ⟨⟨y,c⟩,hy,he⟩ := List.mem_map.mp hh
    have hx := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    change c=a at hc
    change (denseEquiv edges).symm y=x at hx
    have hyx : y=denseEquiv edges x := by rw [← hx]; simp
    simpa only [← hyx,← hc] using hy
  · intro hh
    exact List.mem_map.mpr ⟨(denseEquiv edges x,a),hh,by simp⟩


/-- Literal ordered output: no row sorting and no duplicate elimination. -/
def orderedRows (edges : List (Edge n)) (rows : Rows σ n) :
    Rows σ (representatives edges).length :=
  fun r => (rows r).map (Vector.map (number edges))

@[simp] theorem orderedRows_length (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol) :
    (orderedRows edges rows r).length=(rows r).length := by simp [orderedRows]

theorem orderedRows_iff (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives edges).length) :
    tableRelations (orderedRows edges rows) r row ↔
      ∃ source,tableRelations rows r source ∧ number edges ∘ source=row := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨w.get,⟨w,hw,rfl⟩,by funext j; simp [Vector.get,Function.comp_def]⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v.map (number edges),List.mem_map_of_mem hv,by
      funext j; simp [Vector.get,Function.comp_def]⟩

theorem orderedRows_refine (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives edges).length) :
    tableRelations (orderedRows edges rows) r row ↔
      quotientTableRelations edges rows r (denseEquiv edges ∘ row) := by
  rw [orderedRows_iff,quotientTableRelations_iff]
  constructor
  · rintro ⟨source,hs,rfl⟩
    exact ⟨source,hs,by funext j; simp [Function.comp_def]⟩
  · rintro ⟨source,hs,he⟩
    refine ⟨source,hs,?_⟩
    funext j
    apply (denseEquiv edges).injective
    simpa [Function.comp_def] using congrFun he j

theorem densePins_some [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : Pins (representatives edges).length A) (h : densePins edges pins=some out) :
    PinConsistent (pinRel out) ∧ out.length ≤ pins.length ∧
      ∀ x a,pinRel out x a ↔ ∃ y,pinRel pins y a ∧ number edges y=x := by
  unfold densePins at h
  cases hq : quotientPins edges pins with
  | none => simp [hq] at h
  | some old =>
    rw [hq] at h
    change some (old.map (fun p => ((denseEquiv edges).symm p.1,p.2)))=some out at h
    injection h with he
    subst out
    have hh := quotientPins_some edges pins old hq
    refine ⟨?_,by simpa using hh.2.1,?_⟩
    · intro x a c ha hc
      exact hh.1 (denseEquiv edges x) a c
        ((densePins_refine edges pins old hq x a).mp ha)
        ((densePins_refine edges pins old hq x c).mp hc)
    · intro x a
      rw [densePins_refine edges pins old hq,hh.2.2]
      constructor
      · rintro ⟨y,hy,he⟩
        refine ⟨y,hy,?_⟩
        apply (denseEquiv edges).injective
        simpa using he
      · rintro ⟨y,hy,he⟩
        exact ⟨y,hy,by rw [←he]; simp⟩

/-- One option word entry per surviving dense class; all choices are list lookups. -/
def pinWord [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    Option (List (Option A)) :=
  (densePins edges pins).map fun out => List.ofFn fun x => lookupPin x out

theorem pinWord_length [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : List (Option A)) (h : pinWord edges pins=some out) :
    out.length=(representatives edges).length := by
  unfold pinWord at h
  cases hd : densePins edges pins with
  | none => simp [hd] at h
  | some v => simpa [hd] using (congrArg (Option.map List.length) h).symm

theorem pinWord_entry [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : Pins (representatives edges).length A) (h : densePins edges pins=some out)
    (x : Fin (representatives edges).length) (a : A) :
    lookupPin x out=some a ↔ ∃ y,pinRel pins y a ∧ number edges y=x := by
  rw [←(densePins_some edges pins out h).2.2 x a]
  constructor
  · intro ha
    exact lookupPin_some x out a ha
  · intro ha
    obtain ⟨c,hc⟩ := (lookupPin_exists x out).mpr ⟨a,ha⟩
    have he := lookupPin_agrees out (densePins_some edges pins out h).1 x c a hc ha
    simpa [he] using hc


variable {b h : ℕ}

/-- Semantic bridge only. The emitted dense labels use number, not this equivalence. -/
noncomputable def digitDenseEquiv [LinearOrder A] (guess : Fin b → DifferenceGuess A n) :
    Fin (representatives (digitEdges guess)).length ≃ QueryVertices guess :=
  (denseEquiv (digitEdges guess)).trans (digitQueryEquiv guess).symm

theorem digitDenseRows [LinearOrder A] (rows : Rows σ n)
    (guess : Fin b → DifferenceGuess A n) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives (digitEdges guess)).length) :
    tableRelations (orderedRows (digitEdges guess) (digitInputRows rows)) r row ↔
      queryRelations (tableRelations rows) guess r (digitDenseEquiv guess ∘ row) := by
  rw [orderedRows_refine]
  simpa [digitDenseEquiv,Function.comp_def] using
    digitQuery_rows rows guess r (digitDenseEquiv guess ∘ row)

theorem digitDensePins [LinearOrder A] (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n)
    (out : Pins (representatives (digitEdges guess)).length A)
    (hout : densePins (digitEdges guess) (digitInputPins pins guess)=some out)
    (x : Fin (representatives (digitEdges guess)).length) (a : A) :
    pinRel out x a ↔ queryPins pin guess (digitDenseEquiv guess x) a := by
  unfold densePins at hout
  cases hq : quotientPins (digitEdges guess) (digitInputPins pins guess) with
  | none => simp [hq] at hout
  | some old =>
    rw [hq] at hout
    change some (old.map (fun p => ((denseEquiv (digitEdges guess)).symm p.1,p.2)))=some out at hout
    injection hout with he
    subst out
    rw [densePins_refine _ _ _ hq]
    convert digitQuery_pins pins pin hs guess old hq (digitDenseEquiv guess x) a using 1
    simp [digitDenseEquiv]

theorem digitDenseConflict [LinearOrder A] (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n) :
    densePins (digitEdges guess) (digitInputPins pins guess)=none ↔
      ¬PinConsistent (queryPins pin guess) := by
  rw [densePins_none]
  exact digitQuery_none pins pin hs guess

noncomputable def anchorDenseEquiv (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    Fin (representatives (anchorEdges pins F)).length ≃
      Quotient (EqvGen.setoid (anchorIdentifications pin F)) :=
  (denseEquiv (anchorEdges pins F)).trans (anchorQueryEquiv pins pin hs F).symm

theorem anchorDenseRows (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives (anchorEdges pins F)).length) :
    tableRelations (orderedRows (anchorEdges pins F) (anchorInputRows S T)) r row ↔
      anchorQuotient (tableRelations S) (tableRelations T) pin F r
        (anchorDenseEquiv pins pin hs F ∘ row) := by
  rw [orderedRows_refine]
  simpa [anchorDenseEquiv,Function.comp_def] using
    anchorQuery_rows S T pins pin hs F r (anchorDenseEquiv pins pin hs F ∘ row)


@[simp] theorem pinWord_none [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A) :
    pinWord edges pins=none ↔ densePins edges pins=none := Option.map_eq_none_iff

theorem pinWord_get [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (out : Pins (representatives edges).length A) (hd : densePins edges pins=some out)
    (x : Fin (representatives edges).length) (a : A) :
    (List.ofFn (fun z => lookupPin z out)).get ⟨x.val,by simp⟩=some a ↔
      ∃ y,pinRel pins y a ∧ number edges y=x := by
  simpa using pinWord_entry edges pins out hd x a

/-- Even an ill-formed source with repeated conflicting pins is rejected, not repaired. -/
theorem densePins_reject_conflict [DecidableEq A] (edges : List (Edge n)) (pins : Pins n A)
    (x y : Fin n) (a c : A) (hx : pinRel pins x a) (hy : pinRel pins y c)
    (he : number edges x=number edges y) (hne : a≠c) : densePins edges pins=none := by
  cases hd : densePins edges pins with
  | none => rfl
  | some out =>
    have hh := densePins_some edges pins out hd
    have ha : pinRel out (number edges x) a := (hh.2.2 _ _).mpr ⟨x,hx,rfl⟩
    have hc : pinRel out (number edges x) c := (hh.2.2 _ _).mpr ⟨y,hy,he.symm⟩
    exact False.elim (hne (hh.1 _ _ _ ha hc))

end HomDenseNumbering
