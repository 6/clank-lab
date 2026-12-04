import HomRelCode
import HomJointTransfer

open HomTransfer HomExplicitSAT HomHardness HomCost
open scoped BigOperators

namespace HomRelCode
variable {σ : Signature.{0}} {m : ℕ}
noncomputable section

/-- Interpret the labeled row list as the actual finite source. Repeated input rows
are harmless: source relations are membership predicates. -/
def Input.toQuery (g : Input σ) : HomCost.Query σ :=
  HomCost.Query.of (source g.rows)

def Pins.toPinnedQuery (g : Pins σ m) : HomCost.PinnedQuery σ (Fin m) :=
  HomCost.PinnedQuery.of (source g.query.rows) (pinValue g.fixAt)

@[simp] theorem toQuery_rows (g : Input σ) (r : σ.Symbol)
    (x : Fin (σ.arity r) → Fin g.vertices) :
    g.toQuery.rows r x ↔ x ∈ g.rows r := Iff.rfl

@[simp] theorem toPinnedQuery_rows (g : Pins σ m) (r : σ.Symbol)
    (x : Fin (σ.arity r) → Fin g.query.vertices) :
    g.toPinnedQuery.source.rows r x ↔ x ∈ g.query.rows r := Iff.rfl

@[simp] theorem toPinnedQuery_pin (g : Pins σ m)
    (x : pinDomain g.fixAt) : g.toPinnedQuery.pin x = pinValue g.fixAt x := rfl

theorem plain_word_answer [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (bad : ∀ r, List (Row σ r m)) (q : ℕ) (g : Input σ) :
    standardOracle (plainProblem symbols bad q) (g.encode symbols) =
      some (g.toQuery.ask (hostResidue (target bad) q)) := by
  apply (plainOracle symbols hs bad q _ _).2
  exact ⟨g, rfl, rfl⟩

theorem pinned_word_answer [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (bad : ∀ r, List (Row σ r m)) (q : ℕ) (g : Pins σ m) :
    standardOracle (pinnedProblem symbols bad q) (g.encode symbols) =
      some (g.toPinnedQuery.ask (pinResidue (target bad) q)) := by
  apply (pinnedOracle symbols hs bad q _ _).2
  exact ⟨g, rfl, rfl⟩

/-- The word bridge includes prime powers (and exponent zero) without a side condition. -/
theorem plain_power_word_answer [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (bad : ∀ r, List (Row σ r m)) (p a : ℕ) (g : Input σ) :
    standardOracle (plainProblem symbols bad (p ^ a)) (g.encode symbols) =
      some (g.toQuery.ask (hostResidue (target bad) (p ^ a))) :=
  plain_word_answer symbols hs bad (p ^ a) g

theorem pinned_power_word_answer [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (bad : ∀ r, List (Row σ r m)) (p a : ℕ) (g : Pins σ m) :
    standardOracle (pinnedProblem symbols bad (p ^ a)) (g.encode symbols) =
      some (g.toPinnedQuery.ask (pinResidue (target bad) (p ^ a))) :=
  pinned_word_answer symbols hs bad (p ^ a) g

private theorem row_card_le_length {n : ℕ} (rows : ∀ r, List (Row σ r n)) (r : σ.Symbol) :
    Nat.card {x // source rows r x} ≤ (rows r).length := by
  classical
  have he : {x // source rows r x} ≃ ↥((rows r).toFinset) :=
    Equiv.subtypeEquivRight fun _ => by simp [source]
  calc
    _ = Nat.card ↥((rows r).toFinset) := Nat.card_congr he
    _ = (rows r).toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := List.toFinset_card_le (rows r)

private theorem member_length_le {n : ℕ} (symbols : List σ.Symbol)
    (rows : ∀ r, List (Row σ r n)) {r : σ.Symbol} (hr : r ∈ symbols) :
    (rows r).length ≤ rowCount symbols rows := by
  induction symbols with
  | nil => simp at hr
  | cons s ss ih =>
    simp only [rowCount, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have h := ih hr
      unfold rowCount at h
      omega

/-- Distinct source rows are bounded even if the encoding repeats a symbol or row. -/
theorem toQuery_size_le [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (g : Input σ) :
    g.toQuery.size ≤ (Fintype.card σ.Symbol + 1) *
      (g.vertices + rowCount symbols g.rows + 1) := by
  have ht : totalTuples (source g.rows) ≤ Fintype.card σ.Symbol * rowCount symbols g.rows := by
    unfold totalTuples
    calc
      _ ≤ ∑ _r : σ.Symbol, rowCount symbols g.rows :=
        Finset.sum_le_sum fun r _ => (row_card_le_length g.rows r).trans (member_length_le symbols g.rows (hs r))
      _ = _ := by simp
  change Nat.card (Fin g.vertices) + totalTuples (source g.rows) ≤ _
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  nlinarith

private theorem rows_word_lower {n : ℕ} (symbols : List σ.Symbol)
    (rows : ∀ r, List (Row σ r n)) : rowCount symbols rows ≤ (codeRows symbols rows).length := by
  induction symbols with
  | nil => simp [rowCount, codeRows]
  | cons r rs ih =>
    simp only [rowCount, codeRows, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at *
    apply Nat.add_le_add _ ih
    simp [tableCode, unary]

theorem plain_size_le_word [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (g : Input σ) :
    g.toQuery.size ≤ (Fintype.card σ.Symbol + 1) * (g.encode symbols).length := by
  apply (toQuery_size_le symbols hs g).trans
  apply Nat.mul_le_mul_left
  have hr := rows_word_lower symbols g.rows
  simp only [Input.encode, List.length_append, unary, List.length_replicate, List.length_singleton]
  omega

theorem pinned_size_le_word [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (g : Pins σ m) :
    g.toPinnedQuery.size ≤ (2 * (Fintype.card σ.Symbol + 1)) * (g.encode symbols).length := by
  have hq := plain_size_le_word symbols hs g.query
  have hw : (g.query.encode symbols).length ≤ (g.encode symbols).length := by
    simp [Pins.encode]
  have hz := g.toPinnedQuery.size_le
  change g.toPinnedQuery.size ≤ _
  have hq' : g.toPinnedQuery.source.size ≤
      (Fintype.card σ.Symbol + 1) * (g.encode symbols).length :=
    hq.trans (Nat.mul_le_mul_left _ hw)
  nlinarith
end
end HomRelCode

#print axioms HomRelCode.plain_word_answer
#print axioms HomRelCode.pinned_word_answer
#print axioms HomRelCode.plain_size_le_word
#print axioms HomRelCode.pinned_size_le_word
