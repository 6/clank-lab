import HomDenseNumbering
import HomWordCost

open HomTransfer HomRelDigits HomDigits HomQueryTables HomDenseNumbering HomExplicitSAT HomHardness HomCost
namespace HomDenseWords
variable {σ : Signature.{0}} {n h b : ℕ}
local instance : DecidableEq (Fin h) := LinearOrder.toDecidableEq

def plainInput (edges : List (Edge n)) (rows : Rows σ n) : HomRelCode.Input σ :=
  ⟨(representatives edges).length,fun r => (orderedRows edges rows r).map Vector.get⟩

theorem plainInput_rows (edges : List (Edge n)) (rows : Rows σ n) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives edges).length) :
    source (plainInput edges rows).rows r row ↔ tableRelations (orderedRows edges rows) r row := by
  exact List.mem_map

def pinnedInput (edges : List (Edge n)) (rows : Rows σ n) (pins : HomQueryTables.Pins n (Fin h)) :
    Option (HomRelCode.Pins σ h) :=
  (densePins edges pins).map fun out => ⟨plainInput edges rows,fun x => lookupPin x out⟩

/-- Conflict branch contains no oracle call. -/
def pinCall (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (edges : List (Edge n)) (rows : Rows σ n) (pins : HomQueryTables.Pins n (Fin h)) : ℕ :=
  match pinnedInput edges rows pins with
  | none => 0
  | some g => (oracle (g.encode symbols)).getD 0

@[simp] theorem pinCall_conflict (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    (edges : List (Edge n)) (rows : Rows σ n) (pins : HomQueryTables.Pins n (Fin h))
    (hc : densePins edges pins=none) : pinCall oracle symbols edges rows pins=0 := by
  simp [pinCall,pinnedInput,hc]

theorem plainInput_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (edges : List (Edge n)) (rows : Rows σ n) :
    standardOracle (HomRelCode.plainProblem symbols bad p) ((plainInput edges rows).encode symbols)=
      some ((plainInput edges rows).toQuery.ask (hostResidue (target bad) p)) :=
  HomRelCode.plain_word_answer symbols hs bad p _

theorem pinnedInput_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (edges : List (Edge n)) (rows : Rows σ n)
    (pins : HomQueryTables.Pins n (Fin h)) (out : HomRelCode.Pins σ h)
    (_ho : pinnedInput edges rows pins=some out) :
    standardOracle (HomRelCode.pinnedProblem symbols bad p) (out.encode symbols)=
      some (out.toPinnedQuery.ask (pinResidue (target bad) p)) :=
  HomRelCode.pinned_word_answer symbols hs bad p out

theorem option_constraints {k : ℕ} (v : Fin k → Option (Fin h)) (f : Fin k → Fin h) :
    (∀ x : HomExplicitSAT.pinDomain v,f x.val=pinValue v x) ↔
      ∀ x a,v x=some a → f x=a := by
  constructor
  · intro hall x a ha
    have hx : x ∈ HomExplicitSAT.pinDomain v := by simp [HomExplicitSAT.pinDomain,ha]
    simpa [pinValue,ha] using hall ⟨x,hx⟩
  · intro hall x
    have hx := x.property
    cases hv : v x.val with
    | none =>
      change (v x.val).isSome=true at hx
      rw [hv] at hx
      contradiction
    | some a => simpa [pinValue,hv] using hall x.val a hv

theorem digitInput_rows (rows : Rows σ n) (guess : Fin b → DifferenceGuess (Fin h) n)
    (r : σ.Symbol) (row : Fin (σ.arity r) → Fin (representatives (digitEdges guess)).length) :
    source (plainInput (digitEdges guess) (digitInputRows rows)).rows r row ↔
      queryRelations (tableRelations rows) guess r (digitDenseEquiv guess ∘ row) := by
  rw [plainInput_rows]
  exact digitDenseRows rows guess r row

theorem anchorInput_rows (S : Rows σ n) (T : Rows σ h) (pins : HomQueryTables.Pins n (Fin h))
    {P : Set (Fin n)} (pin : P → Fin h) (hs : PinTableSpec pins pin)
    (F : Finset (Finset (Fin h))) (r : σ.Symbol)
    (row : Fin (σ.arity r) → Fin (representatives (anchorEdges pins F)).length) :
    source (plainInput (anchorEdges pins F) (anchorInputRows S T)).rows r row ↔
      anchorQuotient (tableRelations S) (tableRelations T) pin F r
        (anchorDenseEquiv pins pin hs F ∘ row) := by
  rw [plainInput_rows]
  exact anchorDenseRows S T pins pin hs F r row


theorem digitFixAt (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess (Fin h) n)
    (out : HomQueryTables.Pins (representatives (digitEdges guess)).length (Fin h))
    (ho : densePins (digitEdges guess) (digitInputPins pins guess)=some out)
    (x : Fin (representatives (digitEdges guess)).length) (a : Fin h) :
    lookupPin x out=some a ↔ queryPins pin guess (digitDenseEquiv guess x) a := by
  have hh := (pinWord_entry _ _ _ ho x a).trans ((densePins_some _ _ _ ho).2.2 x a).symm
  have hh' : lookupPin x out=some a ↔ pinRel out x a := by
    convert hh using 2
    congr 1
  exact hh'.trans (digitDensePins pins pin hs guess out ho x a)

noncomputable def digitPinnedEquiv (rows : Rows σ n) (T : Relations σ (Fin h))
    (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess (Fin h) n)
    (out : HomQueryTables.Pins (representatives (digitEdges guess)).length (Fin h))
    (ho : densePins (digitEdges guess) (digitInputPins pins guess)=some out) :
    PinnedHom (source (plainInput (digitEdges guess) (digitInputRows rows)).rows) T
      (pinValue (fun x => lookupPin x out)) ≃
    RelPinned (queryRelations (tableRelations rows) guess) T (queryPins pin guess) where
  toFun f := ⟨f.val ∘ (digitDenseEquiv guess).symm,by
    constructor
    · intro r t ht
      have hd := (digitInput_rows rows guess r ((digitDenseEquiv guess).symm ∘ t)).mpr
        (by simpa [Function.comp_def] using ht)
      exact f.property.1 r _ hd
    · intro q a hq
      have hx := (digitFixAt pins pin hs guess out ho ((digitDenseEquiv guess).symm q) a).mpr
        (by simpa using hq)
      exact (option_constraints _ f.val).mp f.property.2 _ _ hx⟩
  invFun f := ⟨f.val ∘ digitDenseEquiv guess,by
    constructor
    · intro r t ht
      exact f.property.1 r _ ((digitInput_rows rows guess r t).mp ht)
    · apply (option_constraints _ _).mpr
      intro x a hx
      exact f.property.2 _ _ ((digitFixAt pins pin hs guess out ho x a).mp hx)⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

theorem digitWord_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (rows : Rows σ n)
    (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (guess : Fin b → DifferenceGuess (Fin h) n) :
    pinCall (standardOracle (HomRelCode.pinnedProblem symbols bad p)) symbols
      (digitEdges guess) (digitInputRows rows) (digitInputPins pins guess)=
    queryAnswer (queryRelations (tableRelations rows) guess) (target bad) (queryPins pin guess) p := by
  cases ho : densePins (digitEdges guess) (digitInputPins pins guess) with
  | none =>
    rw [pinCall_conflict _ _ _ _ _ ho]
    have hc := (digitDenseConflict pins pin hs guess).mp ho
    simp [queryAnswer,hc]
  | some out =>
    simp only [pinCall,pinnedInput,ho]
    change (standardOracle (HomRelCode.pinnedProblem symbols bad p)
      ((⟨plainInput (digitEdges guess) (digitInputRows rows),fun x => lookupPin x out⟩ : HomRelCode.Pins σ h).encode symbols)).getD 0 = _
    rw [HomRelCode.pinned_word_answer symbols hsym bad p]
    change Nat.card (PinnedHom _ _ _) % p = _
    rw [queryAnswer_eq]
    exact congrArg (fun c => c % p)
      (Nat.card_congr (digitPinnedEquiv rows (target bad) pins pin hs guess out ho))


noncomputable def anchorPlainEquiv (S : Rows σ n) (T : Rows σ h) (U : Relations σ (Fin h))
    (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)}
    (pin : P → Fin h) (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    {f // Preserves (source (plainInput (anchorEdges pins F) (anchorInputRows S T)).rows) U f} ≃
    {f // Preserves (anchorQuotient (tableRelations S) (tableRelations T) pin F) U f} where
  toFun f := ⟨f.val ∘ (anchorDenseEquiv pins pin hs F).symm,by
    intro r t ht
    have hd := (anchorInput_rows S T pins pin hs F r ((anchorDenseEquiv pins pin hs F).symm ∘ t)).mpr
      (by simpa [Function.comp_def] using ht)
    exact f.property r _ hd⟩
  invFun f := ⟨f.val ∘ anchorDenseEquiv pins pin hs F,by
    intro r t ht
    exact f.property r _ ((anchorInput_rows S T pins pin hs F r t).mp ht)⟩
  left_inv f := Subtype.ext (by funext x; simp [Function.comp_def])
  right_inv f := Subtype.ext (by funext x; simp [Function.comp_def])

theorem anchorWord_answer [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (S : Rows σ n) (T : Rows σ h)
    (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (F : Finset (Finset (Fin h))) :
    standardOracle (HomRelCode.plainProblem symbols bad p)
      ((plainInput (anchorEdges pins F) (anchorInputRows S T)).encode symbols)=
    some ((Query.of (anchorQuotient (tableRelations S) (tableRelations T) pin F)).ask
      (hostResidue (target bad) p)) := by
  rw [plainInput_answer symbols hsym bad p]
  exact congrArg (fun c => some (c % p))
    (Nat.card_congr (anchorPlainEquiv S T (target bad) pins pin hs F))

/-- The constructive first-difference enumeration now emits legal physical words. -/
def digitWords (rows : Rows σ n) (pins : HomQueryTables.Pins n (Fin h)) (b : ℕ)
    (symbols : List σ.Symbol) : List (Option Word) :=
  (HomGuessList.families n h b).map fun g =>
    (pinnedInput (digitEdges g) (digitInputRows rows) (digitInputPins pins g)).map
      (fun q => q.encode symbols)

theorem digitWords_length (rows : Rows σ n) (pins : HomQueryTables.Pins n (Fin h)) (b : ℕ)
    (symbols : List σ.Symbol) :
    (digitWords rows pins b symbols).length ≤ (n*h^2)^b := by
  simpa [digitWords] using HomGuessList.families_length_le n h b


def wordCall (oracle : Word → Option ℕ) : Option Word → ℕ
  | none => 0
  | some w => (oracle w).getD 0

def digitWordValue (oracle : Word → Option ℕ) (rows : Rows σ n)
    (pins : HomQueryTables.Pins n (Fin h)) (b : ℕ) (symbols : List σ.Symbol) (p : ℕ) : ℕ :=
  ((digitWords rows pins b symbols).map (wordCall oracle)).sum % p

theorem digitWordValue_eq [Fintype σ.Symbol] (symbols : List σ.Symbol) (hsym : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (rows : Rows σ n)
    (pins : HomQueryTables.Pins n (Fin h)) {P : Set (Fin n)} (pin : P → Fin h)
    (hs : PinTableSpec pins pin) (b : ℕ) :
    digitWordValue (standardOracle (HomRelCode.pinnedProblem symbols bad p))
      rows pins b symbols p =
    (∑ guess : Fin b → DifferenceGuess (Fin h) n,
      queryAnswer (queryRelations (tableRelations rows) guess) (target bad) (queryPins pin guess) p) % p := by
  unfold digitWordValue digitWords
  rw [List.map_map]
  have he : (HomGuessList.families n h b).map
      (wordCall (standardOracle (HomRelCode.pinnedProblem symbols bad p)) ∘ fun g =>
        (pinnedInput (digitEdges g) (digitInputRows rows) (digitInputPins pins g)).map
          (fun q => q.encode symbols)) =
      (HomGuessList.families n h b).map (fun g =>
        queryAnswer (queryRelations (tableRelations rows) g) (target bad) (queryPins pin g) p) := by
    apply List.map_congr_left
    intro g _
    have hh := digitWord_answer symbols hsym bad p rows pins pin hs g
    have hcall : wordCall (standardOracle (HomRelCode.pinnedProblem symbols bad p))
        ((pinnedInput (digitEdges g) (digitInputRows rows) (digitInputPins pins g)).map
          (fun q => q.encode symbols)) =
        pinCall (standardOracle (HomRelCode.pinnedProblem symbols bad p)) symbols
          (digitEdges g) (digitInputRows rows) (digitInputPins pins g) := by
      unfold pinCall
      cases pinnedInput (digitEdges g) (digitInputRows rows) (digitInputPins pins g) <;> rfl
    exact hcall.trans hh
  rw [he,HomGuessList.families_sum]
  congr 1
  apply Finset.sum_congr
  · ext g; simp
  · intro g _; rfl

end HomDenseWords

#print axioms HomDenseWords.digitWordValue_eq

#print axioms HomDenseWords.anchorWord_answer
