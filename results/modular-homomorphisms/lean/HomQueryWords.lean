import HomWordCost

open HomTransfer HomRelDigits HomExplicitSAT HomHardness HomCost
open scoped BigOperators

namespace HomRelCode

noncomputable section
open Classical

variable {σ : Signature.{0}} {n m : ℕ}

/-- Encode one copy of each row after choosing labels for the query vertices. -/
def numbered (Q : Query σ) (e : Fin n ≃ Q.Vertex) : Input σ :=
  ⟨n, fun r => (Q.rowList r).map (fun t => e.symm ∘ t.val)⟩

theorem numbered_rows (Q : Query σ) (e : Fin n ≃ Q.Vertex) :
    source (numbered Q e).rows = labelRelations Q.rows e := by
  funext r row
  apply propext
  change row ∈ (Q.rowList r).map _ ↔ Q.rows r (e ∘ row)
  rw [List.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    simpa [Function.comp_def] using t.property
  · intro hr
    refine ⟨⟨e ∘ row, hr⟩, ?_, ?_⟩
    · simp [Query.rowList]
    · funext i
      exact e.symm_apply_apply _

def numberedPins (Q : PinnedQuery σ (Fin m)) (e : Fin n ≃ Q.source.Vertex) : Pins σ m :=
  ⟨numbered Q.source e, fun x =>
    if h : e x ∈ Q.domain then some (Q.pin ⟨_, h⟩) else none⟩

private theorem numbered_pin_constraints (Q : PinnedQuery σ (Fin m))
    (e : Fin n ≃ Q.source.Vertex) (f : Fin n → Fin m) :
    (∀ x : HomExplicitSAT.pinDomain (numberedPins Q e).fixAt, f x.1 = pinValue _ x) ↔
      ∀ x : e ⁻¹' Q.domain, f x.1 = labelPin e Q.pin x := by
  constructor
  · intro hall x
    have hx : e x.1 ∈ Q.domain := x.property
    have hm : x.1 ∈ HomExplicitSAT.pinDomain (numberedPins Q e).fixAt := by
      simp [HomExplicitSAT.pinDomain, numberedPins, hx]
    simpa [pinValue, numberedPins, labelPin, hx] using hall ⟨x.1, hm⟩
  · intro hall x
    have hx : e x.1 ∈ Q.domain := by
      by_cases hm : e x.1 ∈ Q.domain
      · exact hm
      · have hf := x.property
        simp [HomExplicitSAT.pinDomain, numberedPins, hm] at hf
    simpa [pinValue, numberedPins, labelPin, hx] using hall ⟨x.1, hx⟩

private def numbered_hom_equiv (Q : Query σ) (e : Fin n ≃ Q.Vertex)
    {A : Type} (T : Relations σ A) :
    {f // Preserves Q.rows T f} ≃ {f // Preserves (source (numbered Q e).rows) T f} where
  toFun f := ⟨f.val ∘ e, by
    rw [numbered_rows]
    exact fun r t ht => f.property r (e ∘ t) ht⟩
  invFun f := ⟨f.val ∘ e.symm, by
    intro r t ht
    have hs : source (numbered Q e).rows r (e.symm ∘ t) := by
      rw [numbered_rows]
      simpa [labelRelations, Function.comp_def] using ht
    exact f.property r _ hs⟩
  left_inv f := Subtype.ext (by ext i; simp)
  right_inv f := Subtype.ext (by ext i; simp)

theorem numbered_plain_answer [Fintype σ.Symbol] (Q : Query σ) (e : Fin n ≃ Q.Vertex)
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r m)) (q : ℕ) :
    standardOracle (plainProblem symbols bad q) ((numbered Q e).encode symbols) =
      some (Q.ask (hostResidue (target bad) q)) := by
  rw [plain_word_answer symbols hs]
  exact congrArg (fun c => some (c % q)) (Nat.card_congr (numbered_hom_equiv Q e (target bad)).symm)

theorem numbered_pinned_answer [Fintype σ.Symbol] (Q : PinnedQuery σ (Fin m))
    (e : Fin n ≃ Q.source.Vertex) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (bad : ∀ r, List (Row σ r m)) (q : ℕ) :
    standardOracle (pinnedProblem symbols bad q) ((numberedPins Q e).encode symbols) =
      some (Q.ask (pinResidue (target bad) q)) := by
  rw [pinned_word_answer symbols hs]
  let t := target bad
  have h : Nat.card (PinnedHom (source (numbered Q.source e).rows) t
      (pinValue (numberedPins Q e).fixAt)) =
      Nat.card (PinnedHom (labelRelations Q.source.rows e) t (labelPin e Q.pin)) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    exact and_congr (by rw [numbered_rows]) (numbered_pin_constraints Q e f)
  exact congrArg (fun c => some (c % q))
    (h.trans (Nat.card_congr (labelPinnedEquiv Q.source.rows t e Q.pin).symm))

/-- Sum of the lengths of a list of blocks, each of bounded width. -/
private theorem length_blocks {α : Type*} (xs : List α) (f : α → Word) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  rw [List.length_flatMap]
  simpa using (xs.map (fun x => (f x).length)).sum_le_card_nsmul k
    (by simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hf)

private theorem vertex_length (i : Fin n) : (vertexCode i).length ≤ n := by
  simpa only [vertexCode, unary, List.length_append, List.length_replicate, List.length_singleton] using Nat.succ_le_of_lt i.isLt

private theorem row_length {k : ℕ} (row : Fin k → Fin n) : (rowCode row).length ≤ k * n := by
  simpa [rowCode] using length_blocks (List.ofFn row) vertexCode n (fun i _ => vertex_length i)

private theorem table_length {k : ℕ} (rows : List (Fin k → Fin n)) :
    (tableCode rows).length ≤ rows.length + 1 + rows.length * (k * n) := by
  have hb := length_blocks rows rowCode (k*n) (fun row _ => row_length row)
  simpa only [tableCode, unary, List.length_append, List.length_replicate, List.length_singleton] using Nat.add_le_add_left hb (rows.length + 1)

private theorem query_vertices_le [Fintype σ.Symbol] (Q : Query σ) (e : Fin n ≃ Q.Vertex) :
    n ≤ Q.size := by
  have hn : n = Nat.card Q.Vertex := by simpa using Nat.card_congr e
  rw [hn]
  exact Nat.le_add_right _ _

private theorem query_rows_le [Fintype σ.Symbol] (Q : Query σ) (r : σ.Symbol) :
    (Q.rowList r).length ≤ Q.size := by
  rw [Query.size_eq_lists]
  have h : (Q.rowList r).length ≤ ∑ i, (Q.rowList i).length :=
    Finset.single_le_sum (f := fun i => (Q.rowList i).length) (fun i _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- A concrete polynomial in the typed source size bounds the actual number of bits.
The signature and its listing are fixed; repetitions in the listing are allowed. -/
theorem numbered_length [Fintype σ.Symbol] (Q : Query σ) (e : Fin n ≃ Q.Vertex)
    (symbols : List σ.Symbol) (a : ℕ) (ha : ∀ r, σ.arity r ≤ a) :
    ((numbered Q e).encode symbols).length ≤
      (1 + symbols.length * (a+2)) * (Q.size+1)^2 := by
  have hn := query_vertices_le Q e
  have ht (r : σ.Symbol) :
      (tableCode ((numbered Q e).rows r)).length ≤ (a+2)*(Q.size+1)^2 := by
    have hr : ((numbered Q e).rows r).length ≤ Q.size := by simpa [numbered] using query_rows_le Q r
    calc
      _ ≤ _ := table_length ((numbered Q e).rows r)
      _ ≤ Q.size+1 + Q.size*(a*Q.size) := by gcongr <;> first | exact ha r | exact hn
      _ ≤ _ := by nlinarith
  have hl := length_blocks symbols (fun r => tableCode ((numbered Q e).rows r))
    ((a+2)*(Q.size+1)^2) (fun r _ => ht r)
  change (unary n ++ codeRows symbols (numbered Q e).rows).length ≤ _
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton, codeRows]
  calc
    _ ≤ (Q.size+1)^2 + symbols.length*((a+2)*(Q.size+1)^2) := by
      apply Nat.add_le_add _ hl
      nlinarith
    _ = _ := by ring

private theorem pin_length (c : Option (Fin m)) : (optCode c).length ≤ m+1 := by
  cases c with
  | none => simp [optCode]
  | some i => simpa [optCode, Nat.add_comm] using Nat.add_le_add_right (vertex_length i) 1

theorem numbered_pins_length [Fintype σ.Symbol] (Q : PinnedQuery σ (Fin m))
    (e : Fin n ≃ Q.source.Vertex) (symbols : List σ.Symbol)
    (a : ℕ) (ha : ∀ r, σ.arity r ≤ a) :
    ((numberedPins Q e).encode symbols).length ≤
      (1 + symbols.length * (a+2) + (m+1)) * (Q.size+1)^2 := by
  have hn := query_vertices_le Q.source e
  have hq : Q.source.size ≤ Q.size := Nat.le_add_right _ _
  have ht := numbered_length Q.source e symbols a ha
  have hp := length_blocks (List.ofFn (numberedPins Q e).fixAt) optCode (m+1) (fun c _ => pin_length c)
  simp only [List.length_ofFn] at hp
  change ((numbered Q.source e).encode symbols ++ _).length ≤ _
  rw [List.length_append]
  calc
    _ ≤ (1 + symbols.length*(a+2))*(Q.source.size+1)^2 +
        (numberedPins Q e).query.vertices * (m+1) := Nat.add_le_add ht hp
    _ ≤ (1 + symbols.length*(a+2))*(Q.size+1)^2 + (Q.size+1)^2 * (m+1) := by
      change _ + n * (m+1) ≤ _
      gcongr
      nlinarith
    _ = _ := by ring


/-- A fixed target's forbidden table is finite and independent of each oracle call. -/
def forbiddenRows {A : Type} (T : Relations σ A) (e : Fin m ≃ A)
    (r : σ.Symbol) : List (Row σ r m) :=
  (Finset.univ.filter (fun t => ¬ T r (e ∘ t))).toList

theorem target_forbiddenRows {A : Type} (T : Relations σ A) (e : Fin m ≃ A) :
    target (forbiddenRows T e) = labelRelations T e := by
  funext r t
  apply propext
  simp [target, forbiddenRows, labelRelations]

def numberTarget {A : Type} (Q : PinnedQuery σ A) (e : Fin m ≃ A) : PinnedQuery σ (Fin m) :=
  ⟨Q.source, Q.domain, e.symm ∘ Q.pin⟩

@[simp] theorem numberTarget_size [Fintype σ.Symbol] {A : Type} (Q : PinnedQuery σ A)
    (e : Fin m ≃ A) : (numberTarget Q e).size = Q.size := by
  simp only [PinnedQuery.size, PinnedQuery.pinList_length, numberTarget]

/-- A bijection of target labels transports every pin, including repeated pin values. -/
def targetPinEquiv {X A : Type} (S : Relations σ X) (T : Relations σ A)
    (e : Fin m ≃ A) {P : Set X} (pin : P → A) :
    PinnedHom S T pin ≃ PinnedHom S (labelRelations T e) (e.symm ∘ pin) where
  toFun f := ⟨e.symm ∘ f.val, by
    constructor
    · intro r t ht
      simpa [labelRelations, Function.comp_def] using f.property.1 r t ht
    · exact fun x => congrArg e.symm (f.property.2 x)⟩
  invFun f := ⟨e ∘ f.val, by
    constructor
    · exact fun r t ht => f.property.1 r t ht
    · intro x
      simpa [Function.comp_def] using congrArg e (f.property.2 x)⟩
  left_inv f := Subtype.ext (by ext; simp)
  right_inv f := Subtype.ext (by ext; simp)

theorem fixed_target_pinned_answer [Fintype σ.Symbol] {A : Type} (Q : PinnedQuery σ A)
    (l : Fin n ≃ Q.source.Vertex) (e : Fin m ≃ A) (T : Relations σ A)
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) (p : ℕ) :
    standardOracle (pinnedProblem symbols (forbiddenRows T e) p)
        ((numberedPins (numberTarget Q e) l).encode symbols) =
      some (Q.ask (pinResidue T p)) := by
  rw [numbered_pinned_answer _ _ _ hs]
  change some (Nat.card (PinnedHom Q.source.rows (target (forbiddenRows T e))
    (e.symm ∘ Q.pin)) % p) = _
  rw [target_forbiddenRows]
  exact congrArg (fun c => some (c % p)) (Nat.card_congr (targetPinEquiv Q.source.rows T e Q.pin).symm)

def vertexLabels (X : Type) [Finite X] : Fin (Nat.card X) ≃ X := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFinOfCardEq (α := X) (n := Nat.card X) (by rw [Nat.card_eq_fintype_card])).symm


end
end HomRelCode

#print axioms HomRelCode.numbered_plain_answer
#print axioms HomRelCode.numbered_pinned_answer
#print axioms HomRelCode.numbered_length
#print axioms HomRelCode.numbered_pins_length
#print axioms HomRelCode.target_forbiddenRows
#print axioms HomRelCode.fixed_target_pinned_answer
