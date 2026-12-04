import HomDenseWords

open HomTransfer HomRelDigits HomDigits HomQueryTables HomDenseNumbering HomDenseWords Relation

namespace HomAnchorDense
variable {n h : ℕ}

def hostEdges (F : Finset (Finset (Fin h))) : List (Edge h) :=
  generatorEdges (fun i j => ∃ e ∈ F,i ∈ e ∧ j ∈ e)

def freeVertices (pins : Pins n (Fin h)) : List (Fin n) :=
  (List.ofFn id).filter fun i => (lookupPin i pins).isNone

theorem free_mem (pins : Pins n (Fin h)) (i : Fin n) :
    i ∈ freeVertices pins ↔ lookupPin i pins=none := by
  simp [freeVertices,List.mem_ofFn,Option.isNone_iff_eq_none]

theorem free_nodup (pins : Pins n (Fin h)) : (freeVertices pins).Nodup :=
  (List.nodup_ofFn_ofInjective Function.injective_id).filter _

def freeEquiv (pins : Pins n (Fin h)) :
    Fin (freeVertices pins).length ≃ {i : Fin n // lookupPin i pins=none} where
  toFun x := ⟨(freeVertices pins).get x,(free_mem pins _).mp (List.get_mem _ x)⟩
  invFun x := ⟨(freeVertices pins).idxOf x.val,
    List.idxOf_lt_length_iff.mpr ((free_mem pins _).mpr x.property)⟩
  left_inv x := Fin.ext (List.get_idxOf (free_nodup pins) x)
  right_inv x := Subtype.ext (List.idxOf_get
    (List.idxOf_lt_length_iff.mpr ((free_mem pins _).mpr x.property)))

/-- Host ranks precede all free-source ranks; pins use their host class rank. -/
def label (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h))) :
    Fin h ⊕ Fin n → Fin ((representatives (hostEdges F)).length+(freeVertices pins).length)
  | .inl a => finSumFinEquiv (.inl (number (hostEdges F) a))
  | .inr i => match hi : lookupPin i pins with
    | some a => finSumFinEquiv (.inl (number (hostEdges F) a))
    | none => finSumFinEquiv (.inr ((freeEquiv pins).symm ⟨i,hi⟩))

def sectionMap (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (x : Fin ((representatives (hostEdges F)).length+(freeVertices pins).length)) :
    Fin h ⊕ Fin n :=
  match finSumFinEquiv.symm x with
  | .inl a => .inl (denseEquiv (hostEdges F) a).val
  | .inr i => .inr (freeEquiv pins i).val

theorem lookup_spec (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (i : Fin n) (a : Fin h) :
    lookupPin i pins=some a ↔ ∃ v : P,v.val=i ∧ pin v=a := by
  constructor
  · intro hi
    exact (hs i a).mp (lookupPin_some i pins a hi)
  · intro hi
    have ha := (hs i a).mpr hi
    obtain ⟨b,hb⟩ := (lookupPin_exists i pins).mpr ⟨a,ha⟩
    obtain ⟨v,hv,hvb⟩ := (hs i b).mp (lookupPin_some i pins b hb)
    obtain ⟨w,hw,hwa⟩ := hi
    have he : v=w := Subtype.ext (hv.trans hw.symm)
    have : b=a := hvb.symm.trans ((congrArg pin he).trans hwa)
    simpa [this] using hb

theorem label_section (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (x : Fin ((representatives (hostEdges F)).length+(freeVertices pins).length)) :
    label pins F (sectionMap pins F x)=x := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  cases x with
  | inl a =>
    simp only [sectionMap,Equiv.symm_apply_apply,label]
    congr 1
    apply Sum.inl.inj_iff.mpr
    apply (denseEquiv (hostEdges F)).injective
    apply Subtype.ext
    simp only [denseEquiv_number,repMap]
    exact (mem_representatives _ _).mp (denseEquiv (hostEdges F) a).property
  | inr i =>
    simp only [sectionMap,Equiv.symm_apply_apply,label]
    split <;> rename_i hi
    · have hh := (freeEquiv pins i).property
      rw [hi] at hh
      contradiction
    · simp

theorem label_generator (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    (x y : Fin h ⊕ Fin n) (he : anchorIdentifications pin F x y) :
    label pins F x=label pins F y := by
  rcases he with ⟨v,rfl,rfl⟩ | ⟨e,he,i,hi,j,hj,rfl,rfl⟩
  · have hl := (lookup_spec pins pin hs v.val (pin v)).mpr ⟨v,rfl,rfl⟩
    simp only [label]
    split <;> rename_i hi
    · have hh := Option.some.inj (hi.symm.trans hl)
      rw [hh]
    · rw [hl] at hi
      contradiction
  · simp only [label]
    congr 2
    exact (number_eq_iff _ i j).mpr (EqvGen.rel _ _
      ((generatorEdges_iff _ i j).mpr ⟨e,he,hi,hj⟩))

theorem label_closure (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    {x y : Fin h ⊕ Fin n} (he : EqvGen (anchorIdentifications pin F) x y) :
    label pins F x=label pins F y := by
  induction he with
  | rel x y he => exact label_generator pins pin hs F x y he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

theorem host_path {P : Set (Fin n)} (pin : P → Fin h)
    (F : Finset (Finset (Fin h))) {a b : Fin h}
    (he : EqvGen (edgeRel (hostEdges F)) a b) :
    EqvGen (anchorIdentifications pin F) (.inl a) (.inl b) := by
  induction he with
  | rel a b he =>
    obtain ⟨e,he,ha,hb⟩ := (generatorEdges_iff _ a b).mp he
    exact EqvGen.rel _ _ (Or.inr ⟨e,he,a,ha,b,hb,rfl,rfl⟩)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih hj => exact EqvGen.trans _ _ _ ih hj

theorem path_section (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) (x : Fin h ⊕ Fin n) :
    EqvGen (anchorIdentifications pin F) x (sectionMap pins F (label pins F x)) := by
  cases x with
  | inl a =>
    simp only [label,sectionMap,Equiv.symm_apply_apply,denseEquiv_number,repMap]
    exact host_path pin F (labelTable_rep _ a)
  | inr i =>
    cases hl : lookupPin i pins with
    | none =>
      simp only [label]
      split <;> rename_i hp
      · rw [hl] at hp
        contradiction
      · simp only [sectionMap,Equiv.symm_apply_apply]
        simp
        exact EqvGen.refl _
    | some a =>
      simp only [label]
      split <;> rename_i hp
      · have hh := Option.some.inj (hp.symm.trans hl)
        subst hh
        simp only [sectionMap,Equiv.symm_apply_apply,denseEquiv_number,repMap]
        obtain ⟨v,hv,hva⟩ := (lookup_spec pins pin hs i _).mp hl
        exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl ⟨v,congrArg Sum.inr hv.symm,
          congrArg Sum.inl hva.symm⟩)) (host_path pin F (labelTable_rep _ _))
      · rw [hl] at hp
        contradiction

theorem label_kernel (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) (x y : Fin h ⊕ Fin n) :
    label pins F x=label pins F y ↔ EqvGen (anchorIdentifications pin F) x y := by
  constructor
  · intro he
    have hx := path_section pins pin hs F x
    have hy := path_section pins pin hs F y
    rw [he] at hx
    exact EqvGen.trans _ _ _ hx (EqvGen.symm _ _ hy)
  · exact label_closure pins pin hs F

/-- Semantic equivalence only; emitted labels use the executable function above. -/
def quotientEquiv (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    Quotient (EqvGen.setoid (anchorIdentifications pin F)) ≃
      Fin ((representatives (hostEdges F)).length+(freeVertices pins).length) where
  toFun := Quotient.lift (label pins F) (fun _ _ he => label_closure pins pin hs F he)
  invFun x := Quotient.mk _ (sectionMap pins F x)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound (path_section pins pin hs F x).symm
  right_inv x := label_section pins F x

@[simp] theorem quotientEquiv_apply (pins : Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h)))
    (x : Fin h ⊕ Fin n) :
    quotientEquiv pins pin hs F (Quotient.mk _ x)=label pins F x := rfl

variable {σ : Signature.{0}}

/-- Raw rows stay ordered and duplicated rows stay duplicated. -/
def input (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) : HomRelCode.Input σ :=
  ⟨(representatives (hostEdges F)).length+(freeVertices pins).length,
    fun r => ((anchorInputRows S T r).map
      (Vector.map (fun x => label pins F (anchorDecode x)))).map Vector.get⟩

theorem input_row_count (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (r : σ.Symbol) :
    ((input S T pins F).rows r).length=(T r).length+(S r).length := by
  simp [input,anchorInputRows]

theorem input_rows (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Quotient (EqvGen.setoid (anchorIdentifications pin F))) :
    HomExplicitSAT.source (input S T pins F).rows r (quotientEquiv pins pin hs F ∘ row) ↔
      anchorQuotient (tableRelations S) (tableRelations T) pin F r row := by
  simp only [HomExplicitSAT.source,input,List.mem_map]
  constructor
  · rintro ⟨v,⟨v,hv,rfl⟩,he⟩
    refine ⟨anchorDecode ∘ v.get,(anchorInputRows_iff S T r _).mp ⟨v,hv,rfl⟩,?_⟩
    funext j
    apply (quotientEquiv pins pin hs F).injective
    simpa [Vector.get,Function.comp_def] using congrFun he j
  · rintro ⟨raw,hraw,he⟩
    obtain ⟨v,hv,hve⟩ := (anchorInputRows_iff S T r (anchorEncode ∘ raw)).mpr
      (by simpa [Function.comp_def] using hraw)
    refine ⟨_,⟨v,hv,rfl⟩,?_⟩
    funext j
    have hj := congrFun hve j
    have heq := congrFun he j
    have hjj : v.get j=anchorEncode (raw j) := hj
    have hh : label pins F (anchorDecode (v.get j)) = quotientEquiv pins pin hs F (row j) := by
      rw [hjj,anchorDecode_encode]
      exact congrArg (quotientEquiv pins pin hs F) heq
    simpa [Vector.get,Function.comp_def] using hh

def homEquiv (S : Rows σ n) (T : Rows σ h) {B : Type} (U : Relations σ B)
    (pins : Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    {f // Preserves (HomExplicitSAT.source (input S T pins F).rows) U f} ≃
    {f // Preserves (anchorQuotient (tableRelations S) (tableRelations T) pin F) U f} where
  toFun f := ⟨f.val ∘ quotientEquiv pins pin hs F,by
    intro r t ht
    exact f.property r _ ((input_rows S T pins pin hs F r t).mpr ht)⟩
  invFun f := ⟨f.val ∘ (quotientEquiv pins pin hs F).symm,by
    intro r t ht
    exact f.property r _ ((input_rows S T pins pin hs F r
      ((quotientEquiv pins pin hs F).symm ∘ t)).mp
      (by simpa [Function.comp_def] using ht))⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

theorem word_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r ∈ symbols)
    (bad : ∀ r,List (HomExplicitSAT.Row σ r h)) (p : ℕ)
    (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) :
    HomHardness.standardOracle (HomRelCode.plainProblem symbols bad p)
      ((input S T pins F).encode symbols)=
    some ((HomCost.Query.of (anchorQuotient (tableRelations S) (tableRelations T) pin F)).ask
      (HomCost.hostResidue (HomExplicitSAT.target bad) p)) := by
  rw [HomRelCode.plain_word_answer symbols hsym bad p]
  exact congrArg (fun c => some (c % p))
    (Nat.card_congr (homEquiv S T (HomExplicitSAT.target bad) pins pin hs F))

theorem sorted_idx_count {α : Type} [LinearOrder α] (l : List α)
    (hl : l.Pairwise (· < ·)) (x : α) (hx : x ∈ l) :
    l.idxOf x=(l.filter (fun y => y < x)).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hp := List.pairwise_cons.mp hl
    by_cases ha : a=x
    · subst a
      rw [List.idxOf_cons_self]
      have hf : (l.filter (fun y => y < x))=[] := List.filter_eq_nil_iff.mpr (by
        intro y hy
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hp.1 y hy))
      simp [hf]
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
      have hax := hp.1 x hx'
      rw [List.idxOf_cons_ne l ha,ih hp.2 hx']
      simp [hax]

theorem free_rank (pins : Pins n (Fin h)) (i : Fin n) (hi : lookupPin i pins=none) :
    ((freeEquiv pins).symm ⟨i,hi⟩).val=
      ((freeVertices pins).filter (fun j => j < i)).length := by
  have hh := sorted_idx_count (freeVertices pins)
    ((List.pairwise_ofFn.mpr (fun _ _ hij => hij)).filter _) i ((free_mem pins i).mpr hi)
  convert hh using 1
  change (freeVertices pins).idxOf i= _
  congr 3
  exact Subsingleton.elim _ _

theorem label_host_value (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h))) (a : Fin h) :
    (label pins F (.inl a)).val=(number (hostEdges F) a).val := by
  simp [label]

theorem label_pinned_value (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (i : Fin n) (a : Fin h) (hi : lookupPin i pins=some a) :
    (label pins F (.inr i)).val=(number (hostEdges F) a).val := by
  simp only [label]
  split <;> rename_i hj
  · have hh := Option.some.inj (hj.symm.trans hi)
    simp [hh]
  · rw [hi] at hj
    contradiction

theorem label_free_value (pins : Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (i : Fin n) (hi : lookupPin i pins=none) :
    (label pins F (.inr i)).val=(representatives (hostEdges F)).length+
      ((freeVertices pins).filter (fun j => j < i)).length := by
  simp only [label]
  split <;> rename_i hj
  · rw [hi] at hj
    contradiction
  · simpa only [finSumFinEquiv_apply_right] using
      congrArg (fun k => (representatives (hostEdges F)).length+k) (free_rank pins i hj)

/-- Invalid raw pin tables return zero without an oracle call. -/
def safeInput (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) : Option (HomRelCode.Input σ) :=
  if conflicts pins then none else some (input S T pins F)

def safeCall (oracle : HomHardness.Word → Option ℕ) (symbols : List σ.Symbol)
    (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) : ℕ :=
  match safeInput S T pins F with
  | none => 0
  | some q => (oracle (q.encode symbols)).getD 0

theorem safeCall_conflict (oracle : HomHardness.Word → Option ℕ) (symbols : List σ.Symbol)
    (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (hc : ¬PinConsistent (pinRel pins)) :
    safeCall oracle symbols S T pins F=0 := by
  simp [safeCall,safeInput,(conflicts_correct pins).mpr hc]

theorem safeInput_legal (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) :
    safeInput S T pins F=some (input S T pins F) := by
  have hp : PinConsistent (pinRel pins) := by
    intro i a b ha hb
    obtain ⟨v,hv,hva⟩ := (hs i a).mp ha
    obtain ⟨w,hw,hwb⟩ := (hs i b).mp hb
    have he : v=w := Subtype.ext (hv.trans hw.symm)
    exact hva.symm.trans ((congrArg pin he).trans hwb)
  have hc : conflicts pins=false := by
    cases hb : conflicts pins
    · rfl
    · exact False.elim ((conflicts_correct pins).mp hb hp)
  simp [safeInput,hc]

theorem safeCall_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r ∈ symbols)
    (bad : ∀ r,List (HomExplicitSAT.Row σ r h)) (p : ℕ)
    (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) :
    safeCall (HomHardness.standardOracle (HomRelCode.plainProblem symbols bad p))
      symbols S T pins F =
    (HomCost.Query.of (anchorQuotient (tableRelations S) (tableRelations T) pin F)).ask
      (HomCost.hostResidue (HomExplicitSAT.target bad) p) := by
  simp only [safeCall,safeInput_legal S T pins pin hs F]
  rw [word_answer symbols hsym bad p S T pins pin hs F]
  rfl

theorem input_vertices_bound (S : Rows σ n) (T : Rows σ h) (pins : Pins n (Fin h))
    (F : Finset (Finset (Fin h))) : (input S T pins F).vertices ≤ h+n := by
  exact Nat.add_le_add (representatives_length _) (by
    simpa only [freeVertices,List.length_ofFn] using
      List.length_filter_le (fun i : Fin n => (lookupPin i pins).isNone) (List.ofFn id))

theorem hostEdges_bound (F : Finset (Finset (Fin h))) : (hostEdges F).length ≤ h*h :=
  generatorEdges_length _

end HomAnchorDense

#print axioms HomAnchorDense.safeCall_answer

#print axioms HomAnchorDense.label_free_value

#print axioms HomAnchorDense.input_rows
