import HomDigitPinArray
import HomForwardWordProgram

namespace HomDigitLabels.ForwardBridge
open HomHardness HomHardness.CommonInput HomRelCode HomTransfer HomCost
open HomRelDigits HomDigits HomExplicitSAT
variable {σ : Signature.{0}} {b n : ℕ}

theorem tagged_gives (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (p : ℕ) :
    GivesAnswers (taggedFamily (survivorProblem L symbols p))
      (standardOracle (taggedFamily (survivorProblem L symbols p))) :=
  givesAnswers_of_injective _ (taggedFamily_encode_injective _ fun _ =>
    prefix_injective (pins_prefix symbols hs))


variable [Fintype σ.Symbol]

def denseInput {h : ℕ} (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n))
    (out : Vector (Option (Fin h)) (base (coords g) b n)) : HomRelCode.Pins σ h :=
  ⟨PinArray.queryInput g rows,out.get⟩

omit [Fintype σ.Symbol] in
theorem dense_encoding {h : ℕ} (symbols : List σ.Symbol)
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h)) (u : Word)
    (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out)
    (hu : PinArray.pinWord g v=some u) :
    (denseInput g rows out).encode symbols=(PinArray.queryInput g rows).encode symbols++u := by
  have he := PinArray.pinWord_some g v out ho
  have hw : (List.ofFn out.get).flatMap HomRelCode.optCode=u :=
    Option.some.inj (he.symm.trans hu)
  simp [denseInput,HomRelCode.Pins.encode,hw]

omit [Fintype σ.Symbol] in
theorem dense_value {h : ℕ} (symbols : List σ.Symbol)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ)
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h))
    (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out) :
    (pinnedProblem symbols bad p).value (denseInput g rows out)=
      queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p := by
  change Nat.card (PinnedHom (source (PinArray.queryInput g rows).rows) (target bad)
    (pinValue out.get)) % p = _
  rw [queryAnswer_eq]
  exact congrArg (fun c=>c%p) (Nat.card_congr (PinArray.pinnedEquiv g rows (target bad) v out ho))

omit [Fintype σ.Symbol] in
theorem tagged_dense_answer (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (p : ℕ) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (u : Word) (out : Vector (Option (Fin (Nat.card L[i].Vertex))) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out)
    (hu : PinArray.pinWord g v=some u) (oracle : Word → Option ℕ)
    (hg : GivesAnswers (taggedFamily (survivorProblem L symbols p)) oracle) :
    oracle (unary i.val++(PinArray.queryInput g rows).encode symbols++u)=
      some (queryAnswer (queryRelations (source rows) g) (target (survivorBad L[i]))
        (queryPins (pinValue v) g) p) := by
  apply (hg _ _).mpr
  refine ⟨⟨i,denseInput g rows out⟩,?_,?_⟩
  · change unary i.val++(denseInput g rows out).encode symbols=_
    rw [dense_encoding symbols g rows v u out ho hu,List.append_assoc]
  · exact dense_value symbols (survivorBad L[i]) p g rows v out ho

omit [Fintype σ.Symbol] in
theorem dense_conflict (symbols : List σ.Symbol) (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h))
    (hc : PinArray.pinWord g v=none) (oracle : Word → Option ℕ) :
    PinArray.wordCall oracle symbols g rows v=0 ∧
      ¬PinConsistent (queryPins (pinValue v) g) := by
  constructor
  · simp [PinArray.wordCall,PinArray.word,hc]
  · exact (PinArray.digit_collect_none g v).mp ((PinArray.pinWord_none g v).mp hc)

omit [Fintype σ.Symbol] in
theorem tagged_dense_standard (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (p : ℕ) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (u : Word) (out : Vector (Option (Fin (Nat.card L[i].Vertex))) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out)
    (hu : PinArray.pinWord g v=some u) :
    standardOracle (taggedFamily (survivorProblem L symbols p))
      (unary i.val++(PinArray.queryInput g rows).encode symbols++u)=
      some (queryAnswer (queryRelations (source rows) g) (target (survivorBad L[i]))
        (queryPins (pinValue v) g) p) :=
  tagged_dense_answer L symbols p i g rows v u out ho hu _ (tagged_gives L symbols hs p)

omit [Fintype σ.Symbol] in
theorem dense_answer_lt {h : ℕ} (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h))
    (bad : ∀ r,List (Row σ r h)) (p : ℕ) (hp : 0<p) :
    queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p < p := by
  rw [queryAnswer_eq]
  exact Nat.mod_lt _ hp

/-- Concrete branching: inconsistent pins produce zero without consulting the
oracle; a successful stream is prefixed by the fixed survivor index. -/
def taggedCall (i : ℕ) (oracle : Word → Option ℕ) (symbols : List σ.Symbol)
    {h : ℕ} (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h)) : ℕ :=
  PinArray.wordCall (fun w=>oracle (unary i++w)) symbols g rows v

omit [Fintype σ.Symbol] in
theorem taggedCall_conflict (i : ℕ) (oracle : Word → Option ℕ)
    (symbols : List σ.Symbol) {h : ℕ} (g : Fin b → DifferenceGuess (Fin h) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin h))
    (hc : PinArray.pinWord g v=none) :
    taggedCall i oracle symbols g rows v=0 :=
  (dense_conflict symbols g rows v hc (fun w=>oracle (unary i++w))).1

omit [Fintype σ.Symbol] in
theorem taggedCall_answer (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (p : ℕ) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (oracle : Word → Option ℕ)
    (hg : GivesAnswers (taggedFamily (survivorProblem L symbols p)) oracle) :
    taggedCall i.val oracle symbols g rows v=
      queryAnswer (queryRelations (source rows) g) (target (survivorBad L[i]))
        (queryPins (pinValue v) g) p := by
  cases ho : PinArray.collect (PinArray.candidates g v) with
  | none =>
    have hw := (PinArray.pinWord_none g v).mpr ho
    have hn := (PinArray.digit_collect_none g v).mp ho
    rw [taggedCall_conflict _ _ _ _ _ _ hw]
    simp only [queryAnswer,if_neg hn]
  | some out =>
    rw [taggedCall,PinArray.wordCall,PinArray.word_some symbols g rows v out ho]
    change (oracle (unary i.val++(denseInput g rows out).encode symbols)).getD 0=_
    have hh : oracle (unary i.val++(denseInput g rows out).encode symbols)=
        some (queryAnswer (queryRelations (source rows) g) (target (survivorBad L[i]))
          (queryPins (pinValue v) g) p) :=
      (hg _ _).mpr ⟨⟨i,denseInput g rows out⟩,rfl,
        dense_value symbols (survivorBad L[i]) p g rows v out ho⟩
    rw [hh,Option.getD_some]

noncomputable section
open Classical

/-- The same digit query in the actual survivor's vertex type. Only the host
numbering is inverted; its quotient source and all its pins remain unchanged. -/
def actualDigit (L : List (WeightedHost σ)) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex))) :
    PinnedQuery σ L[i].Vertex :=
  PinnedQuery.of (queryRelations (source rows) g)
    ((vertexLabels L[i].Vertex) ∘ selectPin (queryPins (pinValue v) g))

omit [Fintype σ.Symbol] in
theorem actualDigit_value (L : List (WeightedHost σ)) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (hc : PinConsistent (queryPins (pinValue v) g)) (p : ℕ) :
    (actualDigit L i g rows v).ask (pinResidue L[i].relations p)=
      queryAnswer (queryRelations (source rows) g) (target (survivorBad L[i]))
        (queryPins (pinValue v) g) p := by
  rw [queryAnswer,if_pos hc,survivorBad,target_forbiddenRows]
  change Nat.card (PinnedHom (queryRelations (source rows) g) L[i].relations
    ((vertexLabels L[i].Vertex) ∘ selectPin (queryPins (pinValue v) g))) % p = _
  have he := targetPinEquiv (queryRelations (source rows) g) L[i].relations
    (vertexLabels L[i].Vertex)
    ((vertexLabels L[i].Vertex) ∘ selectPin (queryPins (pinValue v) g))
  simpa [Function.comp_def] using congrArg (fun c=>c%p) (Nat.card_congr he)

theorem canonical_forward_answer (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (p : ℕ) (Q : ForwardQuery L) (oracle : Word → Option ℕ)
    (hg : GivesAnswers (taggedFamily (survivorProblem L symbols p)) oracle) :
    oracle ((taggedFamily (survivorProblem L symbols p)).encode
      ⟨(numberedForward Q).1,(numberedForward Q).2⟩)=
      some (Q.2.ask (pinResidue L[Q.1].relations p)) := by
  have hh : standardOracle (taggedFamily (survivorProblem L symbols p))
      ((taggedFamily (survivorProblem L symbols p)).encode
      ⟨(numberedForward Q).1,(numberedForward Q).2⟩)=
      some (Q.2.ask (pinResidue L[Q.1].relations p)) := by
    change standardOracle _ (query Q.1.val ((numberedForward Q).2.encode symbols))=_
    rw [standardOracle_taggedFamily _ (fun _=>prefix_injective (pins_prefix symbols hs))]
    exact forward_leaf_word Q symbols hs p
  exact (hg _ _).mpr ((tagged_gives L symbols hs p _ _).mp hh)

/-- A legal concrete word may replace the canonical, choice-numbered forward
word at its existing survivor index. This is equality of oracle outputs, not
equality of the two differently numbered source encodings. -/
theorem replace_actualDigit (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (p : ℕ) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (u : Word) (out : Vector (Option (Fin (Nat.card L[i].Vertex))) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out)
    (hu : PinArray.pinWord g v=some u) (oracle : Word → Option ℕ)
    (hg : GivesAnswers (taggedFamily (survivorProblem L symbols p)) oracle) :
    oracle ((taggedFamily (survivorProblem L symbols p)).encode
      ⟨(numberedForward ⟨i,actualDigit L i g rows v⟩).1,
        (numberedForward ⟨i,actualDigit L i g rows v⟩).2⟩)=
      oracle (unary i.val++(PinArray.queryInput g rows).encode symbols++u) := by
  have hc : PinConsistent (queryPins (pinValue v) g) := by
    by_contra hn
    have he := (PinArray.digit_collect_none g v).mpr hn
    rw [ho] at he
    contradiction
  rw [canonical_forward_answer L symbols hs p ⟨i,actualDigit L i g rows v⟩ oracle hg,
    tagged_dense_answer L symbols p i g rows v u out ho hu oracle hg]
  exact congrArg some (actualDigit_value L i g rows v hc p)

theorem taggedCall_canonical_branch (L : List (WeightedHost σ))
    (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols) (p : ℕ) (i : Fin L.length)
    (g : Fin b → DifferenceGuess (Fin (Nat.card L[i].Vertex)) n)
    (rows : ∀ r,List (Row σ r n)) (v : Fin n → Option (Fin (Nat.card L[i].Vertex)))
    (oracle : Word → Option ℕ)
    (hg : GivesAnswers (taggedFamily (survivorProblem L symbols p)) oracle) :
    taggedCall i.val oracle symbols g rows v=
      if PinConsistent (queryPins (pinValue v) g) then
        (oracle ((taggedFamily (survivorProblem L symbols p)).encode
          ⟨(numberedForward ⟨i,actualDigit L i g rows v⟩).1,
            (numberedForward ⟨i,actualDigit L i g rows v⟩).2⟩)).getD 0
      else 0 := by
  rw [taggedCall_answer L symbols p i g rows v oracle hg]
  by_cases hc : PinConsistent (queryPins (pinValue v) g)
  · rw [if_pos hc,canonical_forward_answer L symbols hs p
      ⟨i,actualDigit L i g rows v⟩ oracle hg,Option.getD_some]
    exact (actualDigit_value L i g rows v hc p).symm
  · simp only [if_neg hc,queryAnswer]

omit [Fintype σ.Symbol] in
theorem conflict_summand_zero {h : ℕ}
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h)) (bad : ∀ r,List (Row σ r h)) (p : ℕ)
    (hc : PinArray.pinWord g v=none) :
    queryAnswer (queryRelations (source rows) g) (target bad)
      (queryPins (pinValue v) g) p=0 := by
  have hn := (PinArray.digit_collect_none g v).mp ((PinArray.pinWord_none g v).mp hc)
  simp only [queryAnswer,if_neg hn]

end
end HomDigitLabels.ForwardBridge
