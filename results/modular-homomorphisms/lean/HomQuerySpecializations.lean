import HomQueryTables
import HomCostStages

open HomTransfer HomRelDigits HomDigits Relation
open scoped BigOperators

namespace HomQueryTables

universe u
variable {σ : Signature.{u}} {n b h : ℕ} {A : Type}

private theorem closure_map {X Y : Type} {g : X → X → Prop} {k : Y → Y → Prop}
    (f : X → Y) (hf : ∀ x y,g x y → k (f x) (f y))
    {x y : X} (hxy : EqvGen g x y) : EqvGen k (f x) (f y) := by
  induction hxy with
  | rel x y h => exact EqvGen.rel _ _ (hf x y h)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

private theorem closure_labels {X : Type} (e : Fin n ≃ X)
    (g : X → X → Prop) (edges : List (Edge n))
    (he : ∀ x y,edgeRel edges x y ↔ g (e x) (e y)) (x y : Fin n) :
    EqvGen (edgeRel edges) x y ↔ EqvGen g (e x) (e y) := by
  constructor
  · exact closure_map e (fun x y => (he x y).mp)
  · intro hh
    have hh' := closure_map e.symm (fun x y h =>
      (he (e.symm x) (e.symm y)).mpr (by simpa using h)) hh
    simpa using hh'

def digitEncode (x : Fin (b+1) × Fin n) : Fin ((b+1)*n) := finProdFinEquiv x
def digitDecode (x : Fin ((b+1)*n)) : Fin (b+1) × Fin n := finProdFinEquiv.symm x

@[simp] theorem digitDecode_encode (x : Fin (b+1) × Fin n) :
    digitDecode (digitEncode x) = x := Equiv.symm_apply_apply finProdFinEquiv x

@[simp] theorem digitEncode_decode (x : Fin ((b+1)*n)) :
    digitEncode (digitDecode x) = x := Equiv.apply_symm_apply finProdFinEquiv x

variable [LinearOrder A]

/-- The concrete bounded list of adjacent-copy prefix equalities. -/
def digitEdges (guess : Fin b → DifferenceGuess A n) : List (Edge ((b+1)*n)) :=
  (List.ofFn (id : Fin b → Fin b)).flatMap fun i =>
    ((List.ofFn (id : Fin n → Fin n)).filter fun j => j < (guess i).coordinate).map
      fun j => (digitEncode (i.castSucc,j),digitEncode (i.succ,j))

theorem digitEdges_iff (guess : Fin b → DifferenceGuess A n) (x y : Fin ((b+1)*n)) :
    edgeRel (digitEdges guess) x y ↔ PrefixEq guess (digitDecode x) (digitDecode y) := by
  simp only [edgeRel,digitEdges,List.mem_flatMap,List.mem_ofFn,List.mem_map,
    List.mem_filter, id_eq,exists_eq,true_and,decide_eq_true_eq,exists_true_left]
  constructor
  · rintro ⟨i, j, hj, heq⟩
    refine ⟨i,j,hj,?_,?_⟩
    · have hx := congrArg (fun p => digitDecode p.1) heq
      simpa using hx.symm
    · have hy := congrArg (fun p => digitDecode p.2) heq
      simpa using hy.symm
  · rintro ⟨i,j,hj,hx,hy⟩
    refine ⟨i,j,hj,?_⟩
    apply Prod.ext
    · have hx' := congrArg digitEncode hx
      simpa only [digitEncode_decode] using hx'.symm
    · have hy' := congrArg digitEncode hy
      simpa only [digitEncode_decode] using hy'.symm

def digitProjection (guess : Fin b → DifferenceGuess A n)
    (x : Fin ((b+1)*n)) : QueryVertices guess :=
  Quot.mk (PrefixEq guess) (digitDecode x)

@[simp] theorem digitProjection_encode (guess : Fin b → DifferenceGuess A n)
    (i : Fin (b+1)) (x : Fin n) :
    digitProjection guess (digitEncode (i,x)) = copyMap guess i x := by
  simp [digitProjection,copyMap]

theorem digitProjection_surjective (guess : Fin b → DifferenceGuess A n) :
    Function.Surjective (digitProjection guess) := by
  intro q
  obtain ⟨x,rfl⟩ := Quot.mk_surjective q
  exact ⟨digitEncode x,by simp [digitProjection]⟩

theorem digitProjection_kernel (guess : Fin b → DifferenceGuess A n)
    (x y : Fin ((b+1)*n)) :
    digitProjection guess x = digitProjection guess y ↔ EqvGen (edgeRel (digitEdges guess)) x y := by
  rw [digitProjection,digitProjection,Quot.eq]
  exact (closure_labels finProdFinEquiv.symm (PrefixEq guess) (digitEdges guess)
    (digitEdges_iff guess) x y).symm

noncomputable def digitQueryEquiv (guess : Fin b → DifferenceGuess A n) :
    QueryVertices guess ≃ Representative (digitEdges guess) :=
  relabelQuotient _ _ (digitProjection_surjective guess) (digitProjection_kernel guess)

/-- The literal list of copied input rows before least-label quotienting. -/
def digitInputRows (rows : Rows σ n) : Rows σ ((b+1)*n) :=
  fun r => (List.ofFn (id : Fin (b+1) → Fin (b+1))).flatMap fun i =>
    (rows r).map (Vector.map fun x => digitEncode (i,x))

theorem digitInputRows_iff (rows : Rows σ n) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin ((b+1)*n)) :
    tableRelations (digitInputRows (b := b) rows) r row ↔
      ∃ i source,tableRelations rows r source ∧
        (fun j => digitEncode (i,source j)) = row := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simp only [digitInputRows,List.mem_flatMap,List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left,List.mem_map] at hv
    obtain ⟨i,w,hw,rfl⟩ := hv
    exact ⟨i,w.get,⟨w,hw,rfl⟩,by funext j; simp [Vector.get]⟩
  · rintro ⟨i,_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨v.map (fun x => digitEncode (i,x)),?_,?_⟩
    · simp only [digitInputRows,List.mem_flatMap,List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left,List.mem_map]
      exact ⟨i,v,hv,rfl⟩
    · funext j
      simp [Vector.get]

/-- Executable row output represents the exact queryRelations used at digitTree's leaves. -/
theorem digitQuery_rows (rows : Rows σ n) (guess : Fin b → DifferenceGuess A n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → QueryVertices guess) :
    quotientTableRelations (digitEdges guess) (digitInputRows rows) r (digitQueryEquiv guess ∘ row) ↔
      queryRelations (tableRelations rows) guess r row := by
  rw [show digitQueryEquiv guess = relabelQuotient _ _ (digitProjection_surjective guess)
    (digitProjection_kernel guess) from rfl,quotientRows_refine]
  constructor
  · rintro ⟨_,hraw,hq⟩
    obtain ⟨i,source,hs,rfl⟩ := (digitInputRows_iff rows r _).mp hraw
    exact ⟨i,source,hs,by
      funext j
      simpa only [Function.comp_apply,digitProjection_encode] using (congrFun hq j).symm⟩
  · rintro ⟨i,source,hs,rfl⟩
    refine ⟨(fun j => digitEncode (i,source j)),(digitInputRows_iff rows r _).mpr
      ⟨i,source,hs,rfl⟩,?_⟩
    funext j
    simp

def PinTableSpec {P : Set (Fin n)} (pins : Pins n A) (pin : P → A) : Prop :=
  ∀ x a,pinRel pins x a ↔ ∃ v : P,v.val=x ∧ pin v=a

def digitInputPins (pins : Pins n A) (guess : Fin b → DifferenceGuess A n) :
    Pins ((b+1)*n) A :=
  ((List.ofFn (id : Fin (b+1) → Fin (b+1))).flatMap fun i =>
    pins.map (fun p => (digitEncode (i,p.1),p.2))) ++
  ((List.ofFn (id : Fin b → Fin b)).map fun i =>
    (digitEncode (i.castSucc,(guess i).coordinate),(guess i).low)) ++
  ((List.ofFn (id : Fin b → Fin b)).map fun i =>
    (digitEncode (i.succ,(guess i).coordinate),(guess i).high))

theorem digitInputPins_image (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n)
    (z : QueryVertices guess) (a : A) :
    (∃ x,pinRel (digitInputPins pins guess) x a ∧ digitProjection guess x=z) ↔
      queryPins pin guess z a := by
  constructor
  · rintro ⟨x,hx,hxz⟩
    simp only [pinRel,digitInputPins,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left] at hx
    rcases hx with (⟨i,p,hp,hpx⟩ | ⟨i,hix⟩) | ⟨i,hix⟩
    · have hxa := Prod.mk.inj hpx
      obtain ⟨v,hv,hpin⟩ := (hs p.1 p.2).mp hp
      apply Or.inl
      refine ⟨i,v,?_,?_⟩
      · rw [← hxz,← hxa.1,hv,digitProjection_encode]
      · exact hxa.2.symm.trans hpin.symm
    · have hxa := Prod.mk.inj hix
      exact Or.inr (Or.inl ⟨i,by rw [← hxz,← hxa.1,digitProjection_encode],hxa.2.symm⟩)
    · have hxa := Prod.mk.inj hix
      exact Or.inr (Or.inr ⟨i,by rw [← hxz,← hxa.1,digitProjection_encode],hxa.2.symm⟩)
  · intro hz
    rcases hz with ⟨i,v,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
    · refine ⟨digitEncode (i,v.val),?_,by simp⟩
      simp only [pinRel,digitInputPins,List.mem_append,List.mem_flatMap,List.mem_map,
        List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left]
      exact Or.inl (Or.inl ⟨i,(v.val,pin v),(hs _ _).mpr ⟨v,rfl,rfl⟩,rfl⟩)
    · refine ⟨digitEncode (i.castSucc,(guess i).coordinate),?_,by simp⟩
      simp only [pinRel,digitInputPins,List.mem_append,List.mem_flatMap,List.mem_map,
        List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left]
      exact Or.inl (Or.inr ⟨i,rfl⟩)
    · refine ⟨digitEncode (i.succ,(guess i).coordinate),?_,by simp⟩
      simp only [pinRel,digitInputPins,List.mem_append,List.mem_flatMap,List.mem_map,
        List.mem_ofFn,id_eq,exists_eq,true_and,exists_true_left]
      exact Or.inr ⟨i,rfl⟩

/-- The emitted concrete pins have exactly the queryPins semantics of a digitTree leaf. -/
theorem digitQuery_pins (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n)
    (out : List (Representative (digitEdges guess) × A))
    (hout : quotientPins (digitEdges guess) (digitInputPins pins guess)=some out)
    (z : QueryVertices guess) (a : A) :
    typedPinRel out (digitQueryEquiv guess z) a ↔ queryPins pin guess z a := by
  change typedPinRel out (relabelQuotient _ _ (digitProjection_surjective guess)
    (digitProjection_kernel guess) z) a ↔ _
  rw [quotientPins_refine (digitEdges guess) (digitInputPins pins guess)
    (digitProjection guess) (digitProjection_surjective guess)
    (digitProjection_kernel guess) out hout z a]
  exact digitInputPins_image pins pin hs guess z a


/-- Consecutive labels for the anchor summand followed by the source summand. -/
def anchorEncode (x : Fin h ⊕ Fin n) : Fin (h+n) := finSumFinEquiv x
def anchorDecode (x : Fin (h+n)) : Fin h ⊕ Fin n := finSumFinEquiv.symm x
@[simp] theorem anchorDecode_encode (x : Fin h ⊕ Fin n) :
    anchorDecode (anchorEncode x)=x := Equiv.symm_apply_apply finSumFinEquiv x
@[simp] theorem anchorEncode_decode (x : Fin (h+n)) :
    anchorEncode (anchorDecode x)=x := Equiv.apply_symm_apply finSumFinEquiv x

/-- Pin edges and selected anchor-pair edges, generated by bounded finite scans. -/
def anchorEdges (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h))) : List (Edge (h+n)) :=
  pins.map (fun p => (anchorEncode (.inr p.1),anchorEncode (.inl p.2))) ++
    (List.ofFn (id : Fin h → Fin h)).flatMap fun i =>
      ((List.ofFn (id : Fin h → Fin h)).filter fun j => ∃ e ∈ F,i ∈ e ∧ j ∈ e).map
        fun j => (anchorEncode (.inl i),anchorEncode (.inl j))

theorem anchorEdges_iff (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    (x y : Fin (h+n)) : edgeRel (anchorEdges pins F) x y ↔
      anchorIdentifications pin F (anchorDecode x) (anchorDecode y) := by
  simp only [edgeRel,anchorEdges,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_ofFn,List.mem_filter,id_eq,exists_eq,true_and,exists_true_left,decide_eq_true_eq]
  constructor
  · rintro (⟨p,hp,hp'⟩ | ⟨i,j,⟨e,he,hi,hj⟩,hij⟩)
    · obtain ⟨v,hv,hpin⟩ := (hs p.1 p.2).mp hp
      have hx := congrArg (fun p => anchorDecode p.1) hp'
      have hy := congrArg (fun p => anchorDecode p.2) hp'
      exact Or.inl ⟨v,by simpa [hv] using hx.symm,by simpa [hpin] using hy.symm⟩
    · have hx := congrArg (fun p => anchorDecode p.1) hij
      have hy := congrArg (fun p => anchorDecode p.2) hij
      exact Or.inr ⟨e,he,i,hi,j,hj,by simpa using hx.symm,by simpa using hy.symm⟩
  · rintro (⟨v,hx,hy⟩ | ⟨e,he,i,hi,j,hj,hx,hy⟩)
    · refine Or.inl ⟨(v.val,pin v),(hs _ _).mpr ⟨v,rfl,rfl⟩,?_⟩
      apply Prod.ext
      · simpa only [anchorEncode_decode] using (congrArg anchorEncode hx).symm
      · simpa only [anchorEncode_decode] using (congrArg anchorEncode hy).symm
    · refine Or.inr ⟨i,j,⟨e,he,hi,hj⟩,?_⟩
      apply Prod.ext
      · simpa only [anchorEncode_decode] using (congrArg anchorEncode hx).symm
      · simpa only [anchorEncode_decode] using (congrArg anchorEncode hy).symm

def anchorProjection {P : Set (Fin n)} (pin : P → Fin h)
    (F : Finset (Finset (Fin h))) (x : Fin (h+n)) :=
  Quotient.mk (EqvGen.setoid (anchorIdentifications pin F)) (anchorDecode x)

theorem anchorProjection_surjective {P : Set (Fin n)} (pin : P → Fin h)
    (F : Finset (Finset (Fin h))) : Function.Surjective (anchorProjection pin F) := by
  intro z
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  exact ⟨anchorEncode x,by simp [anchorProjection]⟩

theorem anchorProjection_kernel (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    (x y : Fin (h+n)) : anchorProjection pin F x=anchorProjection pin F y ↔
      EqvGen (edgeRel (anchorEdges pins F)) x y := by
  rw [anchorProjection,anchorProjection,Quotient.eq]
  exact (closure_labels finSumFinEquiv.symm (anchorIdentifications pin F)
    (anchorEdges pins F) (anchorEdges_iff pins pin hs F) x y).symm

noncomputable def anchorQueryEquiv (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    Quotient (EqvGen.setoid (anchorIdentifications pin F)) ≃ Representative (anchorEdges pins F) :=
  relabelQuotient _ _ (anchorProjection_surjective pin F) (anchorProjection_kernel pins pin hs F)

def anchorInputRows (S : Rows σ n) (T : Rows σ h) : Rows σ (h+n) :=
  fun r => (T r).map (Vector.map fun x => anchorEncode (.inl x)) ++
    (S r).map (Vector.map fun x => anchorEncode (.inr x))

theorem anchorInputRows_iff (S : Rows σ n) (T : Rows σ h) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (h+n)) : tableRelations (anchorInputRows S T) r row ↔
      anchorUnion (tableRelations S) (tableRelations T) r (anchorDecode ∘ row) := by
  simp only [tableRelations,anchorInputRows,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨v,(⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩),he⟩
    · refine Or.inl ⟨w.get,⟨w,hw,rfl⟩,?_⟩
      funext j
      have hj := congrFun he j
      simpa [Vector.get] using (congrArg anchorDecode hj)
    · refine Or.inr ⟨w.get,⟨w,hw,rfl⟩,?_⟩
      funext j
      have hj := congrFun he j
      simpa [Vector.get] using (congrArg anchorDecode hj)
  · rintro (⟨s,⟨v,hv,rfl⟩,he⟩ | ⟨s,⟨v,hv,rfl⟩,he⟩)
    · refine ⟨v.map (fun x => anchorEncode (.inl x)),Or.inl ⟨v,hv,rfl⟩,?_⟩
      funext j
      have hj := congrArg anchorEncode (congrFun he j)
      simpa [Function.comp_apply,Vector.get] using hj
    · refine ⟨v.map (fun x => anchorEncode (.inr x)),Or.inr ⟨v,hv,rfl⟩,?_⟩
      funext j
      have hj := congrArg anchorEncode (congrFun he j)
      simpa [Function.comp_apply,Vector.get] using hj

/-- Concrete emitted rows are precisely the ordinary anchorTree leaf. -/
theorem anchorQuery_rows (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Quotient (EqvGen.setoid (anchorIdentifications pin F))) :
    quotientTableRelations (anchorEdges pins F) (anchorInputRows S T) r
      (anchorQueryEquiv pins pin hs F ∘ row) ↔
        anchorQuotient (tableRelations S) (tableRelations T) pin F r row := by
  change quotientTableRelations _ _ r (relabelQuotient _ _ _ _ ∘ row) ↔ _
  rw [quotientRows_refine]
  constructor
  · rintro ⟨source,hsource,he⟩
    exact ⟨anchorDecode ∘ source,(anchorInputRows_iff S T r source).mp hsource,he⟩
  · rintro ⟨source,hsource,he⟩
    refine ⟨anchorEncode ∘ source,(anchorInputRows_iff S T r _).mpr ?_,?_⟩
    · simpa only [Function.comp_def,anchorDecode_encode] using hsource
    · simpa only [Function.comp_def,anchorProjection,anchorDecode_encode] using he


/-- The pin-conflict test uses the same quotient classes as digitTree's guard. -/
theorem digitQuery_mappedPins (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n)
    (z : QueryVertices guess) (a : A) :
    typedPinRel ((digitInputPins pins guess).map
      (fun p => (repMap (digitEdges guess) p.1,p.2))) (digitQueryEquiv guess z) a ↔
        queryPins pin guess z a := by
  rw [← digitInputPins_image pins pin hs guess z a]
  constructor
  · rintro h
    obtain ⟨⟨x,c⟩,hx,he⟩ := List.mem_map.mp h
    have hc := congrArg Prod.snd he
    change c=a at hc
    subst c
    refine ⟨x,hx,?_⟩
    apply (digitQueryEquiv guess).injective
    exact (relabelQuotient_apply _ _ _ _ x).trans (congrArg Prod.fst he)
  · rintro ⟨x,hx,rfl⟩
    apply List.mem_map.mpr
    exact ⟨(x,a),hx,Prod.ext (relabelQuotient_apply _ _ _ _ x).symm rfl⟩

theorem digitQuery_consistent (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n) :
    PinConsistent (typedPinRel ((digitInputPins pins guess).map
      (fun p => (repMap (digitEdges guess) p.1,p.2)))) ↔
        PinConsistent (queryPins pin guess) := by
  constructor
  · intro hc z a c ha hb
    exact hc (digitQueryEquiv guess z) a c
      ((digitQuery_mappedPins pins pin hs guess z a).mpr ha)
      ((digitQuery_mappedPins pins pin hs guess z c).mpr hb)
  · intro hc z a c ha hb
    obtain ⟨z,rfl⟩ := (digitQueryEquiv guess).surjective z
    exact hc z a c ((digitQuery_mappedPins pins pin hs guess z a).mp ha)
      ((digitQuery_mappedPins pins pin hs guess z c).mp hb)

/-- Exactly the zero-branch condition of the actual digitTree. -/
theorem digitQuery_none (pins : Pins n A) {P : Set (Fin n)}
    (pin : P → A) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess A n) :
    quotientPins (digitEdges guess) (digitInputPins pins guess)=none ↔
      ¬PinConsistent (queryPins pin guess) := by
  rw [quotientPins_none,digitQuery_consistent pins pin hs guess]

/-- Anchor pinning is implemented by gluing, with no output pin constraint. -/
theorem anchorQuery_pin_gluing (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    (x : Fin n) (a : Fin h) :
    edgeRel (anchorEdges pins F) (anchorEncode (.inr x)) (anchorEncode (.inl a)) ↔
      pinRel pins x a := by
  rw [anchorEdges_iff pins pin hs F]
  simp only [anchorDecode_encode,anchorIdentifications,Sum.inr.injEq,Sum.inl.injEq,
    Sum.inr_ne_inl,false_and,and_false,exists_false,or_false]
  rw [hs]
  exact ⟨fun ⟨v,hx,ha⟩ => ⟨v,hx.symm,ha.symm⟩,
    fun ⟨v,hx,ha⟩ => ⟨v,hx.symm,ha.symm⟩⟩

end HomQueryTables
#print axioms HomQueryTables.digitQuery_rows
#print axioms HomQueryTables.digitQuery_pins
#print axioms HomQueryTables.digitQuery_none
#print axioms HomQueryTables.anchorQuery_rows
#print axioms HomQueryTables.anchorQuery_pin_gluing
