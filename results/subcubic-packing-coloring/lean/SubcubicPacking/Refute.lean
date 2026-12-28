-- States refuted by checked records.
import SubcubicPacking.Patterns

namespace SubcubicPacking.Search

/-- The state has a checked record, which may cite other refuted states. -/
inductive Refuted (n : Ty → Nat) (m : Nat) : St → Prop
  | mk {s : St} (D : List St) (c : Cert) : (∀ d ∈ D, Refuted n m d) → check n m patterns D c [s] = true → Refuted n m s

/-- Every starting state with these numbers of owners is refuted. -/
def Row (r : List Nat) : Prop := ∃ D, starts (types r) D = true ∧ ∀ d ∈ D, Refuted (types r) (r.getD 0 0) d

theorem all_nil {α : Type} {p : α → Prop} : ∀ a ∈ ([] : List α), p a := fun _ h => nomatch h
theorem all_cons {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (t : ∀ b ∈ l, p b) : ∀ b ∈ a :: l, p b := by
  intro b m
  cases m with
  | head => exact h
  | tail _ m => exact t b m

end SubcubicPacking.Search
