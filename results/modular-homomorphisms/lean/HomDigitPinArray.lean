import HomQuotientTable
import HomDenseWords

open HomTransfer HomRelDigits HomDigits HomQueryTables HomHardness HomExplicitSAT

namespace HomDigitLabels.PinArray
variable {A : Type} [DecidableEq A] {k : ℕ}

def insert (v : Vector (Option A) k) (p : Fin k × A) : Option (Vector (Option A) k) :=
  match v.get p.1 with
  | none => some (v.set p.1 (some p.2))
  | some a => if a=p.2 then some v else none

/-- A finite array fold: equal repeated colours are retained; unequal ones reject. -/
def collect : List (Fin k × A) → Option (Vector (Option A) k)
  | [] => some (Vector.replicate k none)
  | p::ps => (collect ps).bind (fun v => insert v p)

def Realizes (ps : List (Fin k × A)) (v : Vector (Option A) k) : Prop :=
  ∀ q a,v.get q=some a ↔ (q,a) ∈ ps

theorem insert_some (v w : Vector (Option A) k) (p : Fin k × A)
    (hw : insert v p=some w) (q : Fin k) (a : A) :
    w.get q=some a ↔ (q,a)=p ∨ v.get q=some a := by
  unfold insert at hw
  cases hv : v.get p.1 with
  | none =>
    simp only [hv] at hw
    cases hw
    by_cases hq : q=p.1
    · subst q
      have hv' : v[p.1.val]=none := hv
      simp [Vector.get,hv',Prod.ext_iff,eq_comm]
    · have hq' : q.val≠p.1.val := fun hh => hq (Fin.ext hh)
      have hq'' : p.1.val≠q.val := Ne.symm hq'
      simp [Vector.get,hq,hq'',Prod.ext_iff]
  | some c =>
    simp only [hv] at hw
    split at hw
    · rename_i hc
      cases hw
      subst c
      constructor
      · exact Or.inr
      · rintro (he | he)
        · cases he
          exact hv
        · exact he
    · contradiction

theorem insert_none (v : Vector (Option A) k) (p : Fin k × A) :
    insert v p=none ↔ ∃ a,v.get p.1=some a ∧ a≠p.2 := by
  unfold insert
  cases hv : v.get p.1 with
  | none => simp
  | some a => simp

theorem collect_some (ps : List (Fin k × A)) (v : Vector (Option A) k)
    (hv : collect ps=some v) : Realizes ps v := by
  induction ps generalizing v with
  | nil =>
    simp only [collect,Option.some.injEq] at hv
    subst v
    intro q a
    simp [Vector.get]
  | cons p ps ih =>
    simp only [collect] at hv
    cases hc : collect ps with
    | none => simp [hc] at hv
    | some w =>
      simp only [hc,Option.bind_some] at hv
      intro q a
      rw [insert_some w v p hv q a,ih w hc q a]
      exact List.mem_cons.symm

theorem collect_consistent (ps : List (Fin k × A)) (v : Vector (Option A) k)
    (hv : collect ps=some v) : PinConsistent (typedPinRel ps) := by
  intro q a b ha hb
  have he := (collect_some ps v hv q a).mpr ha
  have hf := (collect_some ps v hv q b).mpr hb
  exact Option.some.inj (he.symm.trans hf)

theorem collect_complete (ps : List (Fin k × A)) (hp : PinConsistent (typedPinRel ps)) :
    ∃ v,collect ps=some v := by
  induction ps with
  | nil => exact ⟨_,rfl⟩
  | cons p ps ih =>
    have ht : PinConsistent (typedPinRel ps) := by
      intro q a b ha hb
      exact hp q a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
    obtain ⟨v,hv⟩ := ih ht
    have hn : insert v p≠none := by
      intro hh
      obtain ⟨a,ha,he⟩ := (insert_none v p).mp hh
      have hm := (collect_some ps v hv p.1 a).mp ha
      exact he (hp p.1 a p.2 (List.mem_cons_of_mem _ hm) (List.mem_cons_self))
    cases hs : insert v p with
    | none => exact False.elim (hn hs)
    | some w => exact ⟨w,by simp [collect,hv,hs]⟩

theorem collect_none (ps : List (Fin k × A)) :
    collect ps=none ↔ ¬PinConsistent (typedPinRel ps) := by
  constructor
  · intro hc hp
    obtain ⟨v,hv⟩ := collect_complete ps hp
    rw [hc] at hv
    contradiction
  · intro hp
    cases hc : collect ps with
    | none => rfl
    | some v => exact False.elim (hp (collect_consistent ps v hc))


variable {n h b : ℕ}

def segmentLabel (g : Fin b → DifferenceGuess (Fin h) n) (x : Fin n)
    (r : Fin (cuts (coords g) x b+1)) : Fin (base (coords g) b n) :=
  ⟨base (coords g) b x+r,by
    have hb := (base_strict (coords g) b).monotone (show x.val+1≤n by omega)
    simp only [base] at hb
    omega⟩

theorem segmentLabel_copy (g : Fin b → DifferenceGuess (Fin h) n) (x : Fin n)
    (r : Fin (cuts (coords g) x b+1)) :
    ∃ i : Fin (b+1),segmentLabel g x r=label g (i,x) := by
  obtain ⟨i,hi,he⟩ := cuts_fill (coords g) x b (show r.val≤cuts (coords g) x b by omega)
  exact ⟨⟨i,by omega⟩,Fin.ext (by simp only [segmentLabel,label]; omega)⟩

theorem copy_segmentLabel (g : Fin b → DifferenceGuess (Fin h) n) (x : Fin n)
    (i : Fin (b+1)) :
    ∃ r : Fin (cuts (coords g) x b+1),segmentLabel g x r=label g (i,x) := by
  refine ⟨⟨cuts (coords g) x i,?_⟩,rfl⟩
  have hm := cuts_mono (coords g) x (show i.val≤b by omega)
  omega

def inheritedColumn (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) : List (Fin (base (coords g) b n) × Fin h) :=
  match v x with
  | none => []
  | some a => (List.ofFn fun r : Fin (cuts (coords g) x b+1) => (segmentLabel g x r,a))

def endpointColumn (g : Fin b → DifferenceGuess (Fin h) n) (x : Fin n) :
    List (Fin (base (coords g) b n) × Fin h) :=
  (List.ofFn fun i : Fin b => i).flatMap fun i =>
    if (g i).coordinate=x then
      [(label g (i.castSucc,x),(g i).low),(label g (i.succ,x),(g i).high)]
    else []

def column (g : Fin b → DifferenceGuess (Fin h) n) (v : Fin n → Option (Fin h))
    (x : Fin n) : List (Fin (base (coords g) b n) × Fin h) :=
  inheritedColumn g v x ++ endpointColumn g x

def candidates (g : Fin b → DifferenceGuess (Fin h) n) (v : Fin n → Option (Fin h)) :
    List (Fin (base (coords g) b n) × Fin h) :=
  (List.ofFn fun x : Fin n => x).flatMap (column g v)

theorem inheritedColumn_mem (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) (q : Fin (base (coords g) b n)) (a : Fin h) :
    (q,a)∈inheritedColumn g v x ↔ v x=some a ∧ ∃ i : Fin (b+1),q=label g (i,x) := by
  unfold inheritedColumn
  cases hv : v x with
  | none => simp
  | some c =>
    simp only [List.mem_ofFn,Prod.mk.injEq,Option.some.injEq]
    constructor
    · rintro ⟨r,hq,hc⟩
      subst c
      obtain ⟨i,hi⟩ := segmentLabel_copy g x r
      exact ⟨rfl,i,hq.symm.trans hi⟩
    · rintro ⟨hc,i,hi⟩
      subst c
      obtain ⟨r,hr⟩ := copy_segmentLabel g x i
      exact ⟨r,hr.trans hi.symm,rfl⟩

theorem endpointColumn_mem (g : Fin b → DifferenceGuess (Fin h) n) (x : Fin n)
    (q : Fin (base (coords g) b n)) (a : Fin h) :
    (q,a)∈endpointColumn g x ↔
      ∃ i : Fin b,(g i).coordinate=x ∧
        ((q=label g (i.castSucc,x) ∧ a=(g i).low) ∨
         (q=label g (i.succ,x) ∧ a=(g i).high)) := by
  simp only [endpointColumn,List.mem_flatMap,List.mem_ofFn,exists_eq,true_and]
  constructor
  · rintro ⟨i,hi⟩
    by_cases hx : (g i).coordinate=x
    · exact ⟨i,hx,by simpa [hx,Prod.ext_iff] using hi⟩
    · simp [hx] at hi
  · rintro ⟨i,hx,hi⟩
    exact ⟨i,by simpa [hx,Prod.ext_iff] using hi⟩

theorem candidates_mem (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (q : Fin (base (coords g) b n)) (a : Fin h) :
    (q,a)∈candidates g v ↔
      (∃ i : Fin (b+1),∃ x : Fin n,v x=some a ∧ q=label g (i,x)) ∨
      (∃ i : Fin b,q=label g (i.castSucc,(g i).coordinate) ∧ a=(g i).low) ∨
      (∃ i : Fin b,q=label g (i.succ,(g i).coordinate) ∧ a=(g i).high) := by
  simp only [candidates,List.mem_flatMap,List.mem_ofFn,exists_eq,true_and,column,List.mem_append,
    inheritedColumn_mem,endpointColumn_mem]
  constructor
  · rintro ⟨x,hx|hx⟩
    · obtain ⟨hv,i,hi⟩ := hx
      exact Or.inl ⟨i,x,hv,hi⟩
    · obtain ⟨i,rfl,hi|hi⟩ := hx
      · exact Or.inr (Or.inl ⟨i,hi⟩)
      · exact Or.inr (Or.inr ⟨i,hi⟩)
  · rintro (⟨i,x,hv,hi⟩|⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨x,Or.inl ⟨hv,i,hi⟩⟩
    · exact ⟨(g i).coordinate,Or.inr ⟨i,rfl,Or.inl hi⟩⟩
    · exact ⟨(g i).coordinate,Or.inr ⟨i,rfl,Or.inr hi⟩⟩


theorem option_pin (v : Fin n → Option (Fin h)) (x : Fin n) (a : Fin h) :
    (∃ z : HomExplicitSAT.pinDomain v,z.val=x ∧ a=pinValue v z) ↔ v x=some a := by
  constructor
  · rintro ⟨z,rfl,ha⟩
    have hz := z.property
    cases hv : v z.val with
    | none =>
      change (v z.val).isSome=true at hz
      rw [hv] at hz
      contradiction
    | some c => simpa [pinValue,hv] using congrArg some ha.symm
  · intro hv
    have hz : x∈HomExplicitSAT.pinDomain v := by simp [HomExplicitSAT.pinDomain,hv]
    exact ⟨⟨x,hz⟩,rfl,by simp [pinValue,hv]⟩

@[simp] theorem project_copy (g : Fin b → DifferenceGuess (Fin h) n)
    (i : Fin (b+1)) (x : Fin n) : project g (copyMap g i x)=label g (i,x) := rfl

theorem candidates_queryPins (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (q : QueryVertices g) (a : Fin h) :
    (project g q,a)∈candidates g v ↔ queryPins (pinValue v) g q a := by
  rw [candidates_mem]
  constructor
  · rintro (⟨i,x,hv,hq⟩|⟨i,hq,ha⟩|⟨i,hq,ha⟩)
    · obtain ⟨z,hz,ha⟩ := (option_pin v x a).mpr hv
      apply Or.inl
      refine ⟨i,z,?_,ha⟩
      apply project_injective g
      simpa [hz] using hq
    · exact Or.inr (Or.inl ⟨i,project_injective g hq,ha⟩)
    · exact Or.inr (Or.inr ⟨i,project_injective g hq,ha⟩)
  · rintro (⟨i,z,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩)
    · exact Or.inl ⟨i,z.val,(option_pin v z.val (pinValue v z)).mp ⟨z,rfl,rfl⟩,rfl⟩
    · exact Or.inr (Or.inl ⟨i,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,rfl,rfl⟩)

theorem candidates_consistent (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) :
    PinConsistent (typedPinRel (candidates g v)) ↔ PinConsistent (queryPins (pinValue v) g) := by
  constructor
  · intro hp q a c ha hc
    exact hp (project g q) a c ((candidates_queryPins g v q a).mpr ha)
      ((candidates_queryPins g v q c).mpr hc)
  · intro hp x a c ha hc
    obtain ⟨q,rfl⟩ := project_surjective g x
    exact hp q a c ((candidates_queryPins g v q a).mp ha)
      ((candidates_queryPins g v q c).mp hc)

theorem digit_collect_none (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) :
    collect (candidates g v)=none ↔ ¬PinConsistent (queryPins (pinValue v) g) := by
  rw [collect_none,candidates_consistent]

theorem digit_collect_some (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) (q : QueryVertices g) (a : Fin h) :
    out.get (project g q)=some a ↔ queryPins (pinValue v) g q a :=
  (collect_some (candidates g v) out ho (project g q) a).trans (candidates_queryPins g v q a)

variable {σ : Signature.{0}}

def queryInput (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) : HomRelCode.Input σ :=
  ⟨base (coords g) b n,fun r => CopyTable.mappedRows g (rows r)⟩

theorem queryInput_rows (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (base (coords g) b n)) :
    source (queryInput g rows).rows r row ↔
    queryRelations (source rows) g r ((equivalence g).symm ∘ row) := by
  change row∈CopyTable.mappedRows g (rows r) ↔ _
  rw [CopyTable.mappedRows_mem]
  constructor
  · rintro ⟨i,t,ht,rfl⟩
    refine ⟨i,t,ht,?_⟩
    funext j
    apply (equivalence g).injective
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,t,ht,?_⟩
    funext j
    have hh := congrArg (fun f => (equivalence g) (f j)) he
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hh.symm

def pinnedInput (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) : Option (HomRelCode.Pins σ h) :=
  (collect (candidates g v)).map fun out => ⟨queryInput g rows,fun x => out.get x⟩

def call (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) : ℕ :=
  match pinnedInput g rows v with
  | none => 0
  | some q => (oracle (q.encode symbols)).getD 0

theorem call_conflict (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h))
    (hc : ¬PinConsistent (queryPins (pinValue v) g)) :
    call oracle symbols g rows v=0 := by
  simp [call,pinnedInput,(digit_collect_none g v).mpr hc]


theorem fixAt (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) (x : Fin (base (coords g) b n)) (a : Fin h) :
    out.get x=some a ↔ queryPins (pinValue v) g ((equivalence g).symm x) a := by
  have hh := digit_collect_some g v out ho ((equivalence g).symm x) a
  change out.get ((equivalence g) ((equivalence g).symm x))=some a ↔ _ at hh
  simpa only [Equiv.apply_symm_apply] using hh

noncomputable def pinnedEquiv (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (T : Relations σ (Fin h))
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) :
    PinnedHom (source (queryInput g rows).rows) T (pinValue out.get) ≃
    RelPinned (queryRelations (source rows) g) T (queryPins (pinValue v) g) where
  toFun f := ⟨f.val ∘ (equivalence g),by
    constructor
    · intro r t ht
      have hd := (queryInput_rows g rows r ((equivalence g) ∘ t)).mpr
        (by simpa [Function.comp_def] using ht)
      exact f.property.1 r _ hd
    · intro q a hq
      have hx := (fixAt g v out ho ((equivalence g) q) a).mpr (by simpa using hq)
      exact (HomDenseWords.option_constraints _ f.val).mp f.property.2 _ _ hx⟩
  invFun f := ⟨f.val ∘ (equivalence g).symm,by
    constructor
    · intro r t ht
      exact f.property.1 r _ ((queryInput_rows g rows r t).mp ht)
    · apply (HomDenseWords.option_constraints _ _).mpr
      intro x a hx
      exact f.property.2 _ _ ((fixAt g v out ho x a).mp hx)⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

theorem call_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ)
    (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) :
    call (standardOracle (HomRelCode.pinnedProblem symbols bad p)) symbols g rows v =
    queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p := by
  cases ho : collect (candidates g v) with
  | none =>
    have hc := (digit_collect_none g v).mp ho
    rw [call_conflict _ _ _ _ _ hc]
    simp [queryAnswer,hc]
  | some out =>
    simp only [call,pinnedInput,ho,Option.map_some]
    change (standardOracle (HomRelCode.pinnedProblem symbols bad p)
      ((⟨queryInput g rows,out.get⟩ : HomRelCode.Pins σ h).encode symbols)).getD 0 = _
    rw [HomRelCode.pinned_word_answer symbols hsym bad p]
    change Nat.card (PinnedHom _ _ _) % p = _
    rw [queryAnswer_eq]
    exact congrArg (fun c => c % p) (Nat.card_congr (pinnedEquiv g rows (target bad) v out ho))


theorem range_columns {T : Type} (c : ℕ → ℕ) (b n : ℕ) (f : ℕ → List T) :
    (List.range (base c b n)).flatMap f =
    (List.range n).flatMap fun x => (List.range (cuts c x b+1)).flatMap
      (fun r => f (base c b x+r)) := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [base,List.range_add,List.flatMap_append,List.flatMap_map,ih]
    conv_rhs => rw [List.range_succ]
    simp only [List.flatMap_append,List.flatMap_singleton]

theorem ofFn_nat {T : Type} (f : ℕ → T) (k : ℕ) :
    List.ofFn (fun i : Fin k => f i.val)=(List.range k).map f := by
  simpa using List.ofFn_getElem_eq_map (List.range k) f

def total (out : Vector (Option (Fin h)) k) (q : ℕ) : Option (Fin h) :=
  if hq : q<k then out.get ⟨q,hq⟩ else none

theorem total_fin (out : Vector (Option (Fin h)) k) (q : Fin k) :
    total out q=out.get q := by simp [total,q.isLt]

def columnCode (g : Fin b → DifferenceGuess (Fin h) n)
    (out : Vector (Option (Fin h)) (base (coords g) b n)) (x : Fin n) : Word :=
  (List.ofFn fun r => out.get (segmentLabel g x r)).flatMap HomRelCode.optCode


theorem canonical_pin_word (g : Fin b → DifferenceGuess (Fin h) n)
    (out : Vector (Option (Fin h)) (base (coords g) b n)) :
    (List.ofFn out.get).flatMap HomRelCode.optCode =
      (List.ofFn fun x : Fin n => columnCode g out x).flatten := by
  have hf : (List.ofFn out.get).flatMap HomRelCode.optCode =
      (List.range (base (coords g) b n)).flatMap (fun q => HomRelCode.optCode (total out q)) := by
    rw [List.flatMap_def,List.map_ofFn]
    have he : (List.ofFn fun q => HomRelCode.optCode (out.get q)) =
        List.ofFn (fun q : Fin (base (coords g) b n) => HomRelCode.optCode (total out q)) := by
      congr 1
      funext q
      rw [total_fin]
    simp only [Function.comp_def]
    rw [he,ofFn_nat (fun q => HomRelCode.optCode (total out q)) (base (coords g) b n)]
    rfl
  rw [hf,range_columns]
  have hc (x : Fin n) : columnCode g out x =
      (List.range (cuts (coords g) x b+1)).flatMap
        (fun r => HomRelCode.optCode (total out (base (coords g) b x+r))) := by
    rw [columnCode,List.flatMap_def,List.map_ofFn]
    have he : (List.ofFn fun r => HomRelCode.optCode (out.get (segmentLabel g x r))) =
        List.ofFn (fun r : Fin (cuts (coords g) x b+1) =>
          HomRelCode.optCode (total out (base (coords g) b x+r))) := by
      congr 1
      funext r
      exact congrArg HomRelCode.optCode (total_fin out (segmentLabel g x r)).symm
    simp only [Function.comp_def]
    rw [he,ofFn_nat (fun r => HomRelCode.optCode (total out (base (coords g) b x+r))) (cuts (coords g) x b+1)]
    rfl
  simp_rw [hc]
  exact congrArg List.flatten (ofFn_nat (fun x =>
    (List.range (cuts (coords g) x b+1)).flatMap
      (fun r => HomRelCode.optCode (total out (base (coords g) b x+r)))) n).symm


/-- A segment lies in exactly one physical source column. -/
theorem label_segment_iff (g : Fin b → DifferenceGuess (Fin h) n)
    (x y : Fin n) (r : Fin (cuts (coords g) x b+1)) (i : Fin (b+1)) :
    segmentLabel g x r=label g (i,y) ↔ y=x ∧ cuts (coords g) y i=r.val := by
  have hx : base (coords g) b x+r.val<base (coords g) b (x.val+1) := by
    simp only [base]
    omega
  have hy : base (coords g) b y+cuts (coords g) y i<base (coords g) b (y.val+1) := by
    have hm := cuts_mono (coords g) y (show i.val≤b by omega)
    simp only [base]
    omega
  constructor
  · intro he
    have hh := congrArg Fin.val he
    change base (coords g) b x+r.val=base (coords g) b y+cuts (coords g) y i at hh
    have heq : y=x := by
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · have hb := (base_strict (coords g) b).monotone (show x.val+1≤y.val by omega)
        omega
      · exact hxy.symm
      · have hb := (base_strict (coords g) b).monotone (show y.val+1≤x.val by omega)
        omega
    subst y
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,hr⟩
    exact Fin.ext (by simp only [segmentLabel,label]; omega)

/-- Fixed-template local data: one inherited colour and at most two per cut. -/
def colours (g : Fin b → DifferenceGuess (Fin h) n) (v : Fin n → Option (Fin h))
    (x : Fin n) (r : Fin (cuts (coords g) x b+1)) : List (Fin h) :=
  (v x).toList ++ (List.ofFn fun i : Fin b => i).flatMap fun i =>
    if (g i).coordinate=x then
      (if cuts (coords g) x i=r.val then [(g i).low] else []) ++
      (if cuts (coords g) x i.succ=r.val then [(g i).high] else [])
    else []

theorem colours_mem (g : Fin b → DifferenceGuess (Fin h) n) (v : Fin n → Option (Fin h))
    (x : Fin n) (r : Fin (cuts (coords g) x b+1)) (a : Fin h) :
    a∈colours g v x r ↔ v x=some a ∨
      ∃ i : Fin b,(g i).coordinate=x ∧
        ((cuts (coords g) x i=r.val ∧ a=(g i).low) ∨
         (cuts (coords g) x i.succ=r.val ∧ a=(g i).high)) := by
  simp only [colours,List.mem_append,Option.mem_toList,List.mem_flatMap,List.mem_ofFn,
    exists_eq,true_and]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  by_cases hx : (g i).coordinate=x
  · by_cases hl : cuts (coords g) x i=r.val <;>
      by_cases hh : cuts (coords g) x i.succ=r.val <;> simp [hx,hl,hh,eq_comm]
  · simp [hx]

theorem colours_candidates (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n)
    (r : Fin (cuts (coords g) x b+1)) (a : Fin h) :
    a∈colours g v x r ↔ (segmentLabel g x r,a)∈candidates g v := by
  rw [colours_mem,candidates_mem]
  constructor
  · rintro (hv|⟨i,hi,hlo|hhi⟩)
    · obtain ⟨i,hi⟩ := segmentLabel_copy g x r
      exact Or.inl ⟨i,x,hv,hi⟩
    · exact Or.inr (Or.inl ⟨i,(label_segment_iff g x _ r _).mpr
        ⟨hi,by simpa [hi] using hlo.1⟩,hlo.2⟩)
    · exact Or.inr (Or.inr ⟨i,(label_segment_iff g x _ r _).mpr
        ⟨hi,by simpa [hi] using hhi.1⟩,hhi.2⟩)
  · rintro (⟨i,y,hv,he⟩|⟨i,he,ha⟩|⟨i,he,ha⟩)
    · obtain ⟨rfl,_⟩ := (label_segment_iff g x y r i).mp he
      exact Or.inl hv
    · obtain ⟨hi,hc⟩ := (label_segment_iff g x _ r _).mp he
      exact Or.inr ⟨i,hi,Or.inl ⟨by simpa [hi] using hc,ha⟩⟩
    · obtain ⟨hi,hc⟩ := (label_segment_iff g x _ r _).mp he
      exact Or.inr ⟨i,hi,Or.inr ⟨by simpa [hi] using hc,ha⟩⟩

def colourResult (cs : List A) : Option (Option A) :=
  (collect (cs.map fun a => ((0 : Fin 1),a))).map (fun v => v.get 0)

theorem colourResult_some (cs : List A) (out : Option A)
    (hc : ∀ a,out=some a ↔ a∈cs) : colourResult cs=some out := by
  have hp : PinConsistent (typedPinRel (cs.map fun a => ((0 : Fin 1),a))) := by
    intro q a c ha hc'
    obtain ⟨aa,ha,he⟩ := List.mem_map.mp ha
    obtain ⟨cc,hc',he'⟩ := List.mem_map.mp hc'
    have ea : aa=a := (Prod.mk.inj he).2
    have ec : cc=c := (Prod.mk.inj he').2
    subst aa
    subst cc
    exact Option.some.inj (((hc a).mpr ha).symm.trans ((hc c).mpr hc'))
  obtain ⟨v,hv⟩ := collect_complete _ hp
  unfold colourResult
  rw [hv]
  change some (v.get 0)=some out
  apply congrArg some
  cases ho : out with
  | none =>
    cases he : v.get 0 with
    | none => rfl
    | some a =>
      have hm := (collect_some _ v hv 0 a).mp he
      have ha : a∈cs := by simpa using hm
      have hh := (hc a).mpr ha
      simp [ho] at hh
  | some a =>
    apply (collect_some _ v hv 0 a).mpr
    simpa using (hc a).mp ho

theorem colourResult_on_array (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) (x : Fin n)
    (r : Fin (cuts (coords g) x b+1)) :
    colourResult (colours g v x r)=some (out.get (segmentLabel g x r)) := by
  apply colourResult_some
  intro a
  exact (collect_some _ out ho _ a).trans (colours_candidates g v x r a).symm


theorem colourResult_none (cs : List A) :
    colourResult cs=none ↔ ¬(∀ a∈cs,∀ c∈cs,a=c) := by
  unfold colourResult
  rw [Option.map_eq_none_iff,collect_none]
  apply not_congr
  constructor
  · intro hc a ha c hh
    exact hc 0 a c (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨c,hh,rfl⟩)
  · intro hc q a c ha hh
    obtain ⟨aa,ha,he⟩ := List.mem_map.mp ha
    obtain ⟨cc,hh,he'⟩ := List.mem_map.mp hh
    have ea : aa=a := (Prod.mk.inj he).2
    have ec : cc=c := (Prod.mk.inj he').2
    subst aa
    subst cc
    exact hc a ha c hh

def wordFold : List (Option Word) → Option Word
  | [] => some []
  | q::qs => q.bind fun w => (wordFold qs).map (w++·)

theorem wordFold_map_some (ws : List Word) :
    wordFold (ws.map some)=some ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordFold,ih]

theorem wordFold_ofFn {m : ℕ} (f : Fin m → Option Word) (out : Fin m → Word)
    (hf : ∀ i,f i=some (out i)) : wordFold (List.ofFn f)=some (List.ofFn out).flatten := by
  have he : List.ofFn f=(List.ofFn out).map some := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact hf i
  rw [he,wordFold_map_some]

theorem wordFold_none (ws : List (Option Word)) : wordFold ws=none ↔ none∈ws := by
  induction ws with
  | nil => simp [wordFold]
  | cons w ws ih =>
    cases w with
    | none => simp [wordFold]
    | some w => simpa [wordFold,Option.map_eq_none_iff] using ih

/-- Stream columns, and within a column stream its dense segment colours. -/
def segmentWord (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) : Option Word :=
  wordFold (List.ofFn fun r : Fin (cuts (coords g) x b+1) =>
    (colourResult (colours g v x r)).map HomRelCode.optCode)

def pinWord (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) : Option Word :=
  wordFold (List.ofFn fun x : Fin n => segmentWord g v x)

theorem segmentWord_some (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) (x : Fin n) :
    segmentWord g v x=some (columnCode g out x) := by
  unfold segmentWord
  have he := wordFold_ofFn
    (fun r : Fin (cuts (coords g) x b+1) =>
      (colourResult (colours g v x r)).map HomRelCode.optCode)
    (fun r => HomRelCode.optCode (out.get (segmentLabel g x r)))
    (fun r => by
      change (colourResult (colours g v x r)).map HomRelCode.optCode = _
      rw [colourResult_on_array g v out ho x r]
      rfl)
  simpa only [columnCode,List.flatMap_def,List.map_ofFn,Function.comp_def] using he

theorem pinWord_some (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) :
    pinWord g v=some ((List.ofFn out.get).flatMap HomRelCode.optCode) := by
  rw [pinWord,canonical_pin_word]
  exact wordFold_ofFn _ _ (segmentWord_some g v out ho)

theorem pinWord_none_local (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) :
    pinWord g v=none ↔ ∃ x : Fin n,∃ r : Fin (cuts (coords g) x b+1),
      colourResult (colours g v x r)=none := by
  simp only [pinWord,wordFold_none,List.mem_ofFn,segmentWord,Option.map_eq_none_iff]

theorem pinWord_none (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) :
    pinWord g v=none ↔ collect (candidates g v)=none := by
  constructor
  · intro hp
    cases hc : collect (candidates g v) with
    | none => rfl
    | some out =>
      have hs := pinWord_some g v out hc
      rw [hp] at hs
      contradiction
  · intro hc
    have hn := (collect_none (candidates g v)).mp hc
    classical
    change ¬(∀ q a c,(q,a)∈candidates g v → (q,c)∈candidates g v → a=c) at hn
    push_neg at hn
    obtain ⟨q,a,c,ha,hc,hne⟩ := hn
    obtain ⟨z,hz⟩ := project_surjective g q
    obtain ⟨⟨i,x⟩,rfl⟩ := Quot.mk_surjective z
    obtain ⟨r,hr⟩ := copy_segmentLabel g x i
    have hq : segmentLabel g x r=q := hr.trans hz
    apply (pinWord_none_local g v).mpr
    refine ⟨x,r,(colourResult_none (colours g v x r)).mpr ?_⟩
    intro hh
    exact hne (hh a ((colours_candidates g v x r a).mpr (by simpa [hq] using ha))
      c ((colours_candidates g v x r c).mpr (by simpa [hq] using hc)))


theorem cuts_le (c : ℕ → ℕ) (x b : ℕ) : cuts c x b≤b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [cuts]
    split <;> omega

theorem vertices_bound (g : Fin b → DifferenceGuess (Fin h) n) :
    base (coords g) b n≤(b+1)*n := by
  have hb (m : ℕ) : base (coords g) b m≤(b+1)*m := by
    induction m with
    | zero => simp [base]
    | succ m ih =>
      have hc := cuts_le (coords g) m b
      rw [base,Nat.mul_succ]
      omega
  exact hb n

private theorem flatMap_length_le {X Y : Type} (xs : List X) (f : X → List Y)
    (B : ℕ) (hf : ∀ x∈xs,(f x).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := hf x (List.mem_cons_self)
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem colours_length (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) (r : Fin (cuts (coords g) x b+1)) :
    (colours g v x r).length≤2*b+1 := by
  have he : ((List.ofFn fun i : Fin b => i).flatMap fun i =>
      if (g i).coordinate=x then
        (if cuts (coords g) x i=r.val then [(g i).low] else []) ++
        (if cuts (coords g) x i.succ=r.val then [(g i).high] else []) else []).length≤b*2 := by
    simpa only [List.length_ofFn] using
      flatMap_length_le (List.ofFn fun i : Fin b => i) _ 2 (by
        intro i _
        split <;> try simp
        split <;> split <;> simp)
  have hv : (v x).toList.length≤1 := by cases v x <;> simp
  unfold colours
  rw [List.length_append]
  omega

theorem candidates_length (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) : (candidates g v).length≤n*(3*b+1) := by
  unfold candidates
  apply (flatMap_length_le _ _ (3*b+1) ?_).trans_eq
  · simp
  · intro x _
    have he : (endpointColumn g x).length≤b*2 := by
      unfold endpointColumn
      simpa only [List.length_ofFn] using
        flatMap_length_le (List.ofFn fun i : Fin b => i) _ 2 (by
          intro i _
          split <;> simp)
    have hi : (inheritedColumn g v x).length≤b+1 := by
      unfold inheritedColumn
      cases v x <;> simp only [List.length_nil,List.length_ofFn]
      · omega
      · exact Nat.succ_le_succ (cuts_le (coords g) x b)
    simp only [column,List.length_append]
    omega

/-- Canonical physical input generated by local column scans, without allocating the global array. -/
def word (symbols : List σ.Symbol) (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) : Option Word :=
  (pinWord g v).map (fun pins => (queryInput g rows).encode symbols ++ pins)

theorem word_some (symbols : List σ.Symbol) (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h))
    (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : collect (candidates g v)=some out) :
    word symbols g rows v=some ((⟨queryInput g rows,out.get⟩ : HomRelCode.Pins σ h).encode symbols) := by
  simp [word,pinWord_some g v out ho,HomRelCode.Pins.encode]

theorem word_none (symbols : List σ.Symbol) (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) :
    word symbols g rows v=none ↔ ¬PinConsistent (queryPins (pinValue v) g) := by
  rw [word,Option.map_eq_none_iff,pinWord_none,digit_collect_none]

def wordCall (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h)) : ℕ :=
  match word symbols g rows v with
  | none => 0
  | some q => (oracle q).getD 0

theorem wordCall_eq (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h)) : wordCall oracle symbols g rows v=call oracle symbols g rows v := by
  cases hc : collect (candidates g v) with
  | none =>
    have hp := (pinWord_none g v).mpr hc
    simp [wordCall,word,hp,call,pinnedInput,hc]
  | some out =>
    rw [wordCall,word_some symbols g rows v out hc]
    simp [call,pinnedInput,hc]

theorem wordCall_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) :
    wordCall (standardOracle (HomRelCode.pinnedProblem symbols bad p)) symbols g rows v =
    queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p := by
  rw [wordCall_eq]
  exact call_answer symbols hsym bad p g rows v

theorem pinWord_empty (g : Fin b → DifferenceGuess (Fin h) 0)
    (v : Fin 0 → Option (Fin h)) : pinWord g v=some [] := by
  simp [pinWord,wordFold]

theorem queryInput_row_count (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (r : σ.Symbol) :
    ((queryInput g rows).rows r).length=(b+1)*(rows r).length :=
  CopyTable.mappedRows_length g (rows r)


theorem colourResult_toList (a : Option A) : colourResult a.toList=some a := by
  apply colourResult_some
  intro c
  simp

theorem segmentWord_zero (g : Fin 0 → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) :
    segmentWord g v x=some (HomRelCode.optCode (v x)) := by
  simp [segmentWord,cuts,colours,colourResult_toList,wordFold]

theorem pinWord_zero (g : Fin 0 → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) :
    pinWord g v=some ((List.ofFn v).flatMap HomRelCode.optCode) := by
  have he := wordFold_ofFn (segmentWord g v) (fun x => HomRelCode.optCode (v x))
    (segmentWord_zero g v)
  simpa only [pinWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using he

end HomDigitLabels.PinArray
