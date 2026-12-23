import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! Lists of vertices, edge counts, induced paths, colourable sets. -/
namespace ExactChords
open Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Number of pairs `(a,b)`, `a` in the first list and `b` in the second, that are adjacent. -/
noncomputable def X (A B : List V) : ℕ :=
  (A.map fun a => B.countP fun b => decide (G.Adj a b)).sum

/-- Number of edges inside a list of distinct vertices. -/
noncomputable def E : List V → ℕ
  | [] => 0
  | a :: l => X G [a] l + E l

/-- An induced path, given by its list of vertices. -/
def Ind : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => G.Adj a b ∧ (∀ c ∈ l, ¬ G.Adj a c ∧ a ≠ c) ∧ Ind (b :: l)

/-- A path, not necessarily induced. -/
def Pth (l : List V) : Prop := l.IsChain G.Adj ∧ l.Nodup

/-- A cycle with exactly `k` chords, listed in cyclic order. -/
def HasCyc (k : ℕ) : Prop :=
  ∃ c : List V, 3 ≤ c.length ∧ Pth G c ∧
    (∀ a ∈ c.head?, ∀ b ∈ c.getLast?, G.Adj b a) ∧ E G c = c.length + k

variable {G}

@[simp] theorem X_nil_left (B : List V) : X G [] B = 0 := by simp [X]
@[simp] theorem X_nil_right (A : List V) : X G A [] = 0 := by simp [X]
theorem X_cons_left (a : V) (A B : List V) : X G (a :: A) B = X G [a] B + X G A B := by
  simp [X]
theorem X_append_left (A A' B : List V) : X G (A ++ A') B = X G A B + X G A' B := by
  simp [X]
theorem X_append_right (A B B' : List V) : X G A (B ++ B') = X G A B + X G A B' := by
  induction A with
  | nil => simp
  | cons a A ih => rw [X_cons_left, X_cons_left a A B, X_cons_left a A B', ih]; simp [X]; omega
theorem X_cons_right (A B : List V) (b : V) : X G A (b :: B) = X G A [b] + X G A B := by
  rw [← X_append_right]; rfl
theorem X_single (a b : V) : X G [a] [b] = if G.Adj a b then 1 else 0 := by
  simp [X, List.countP_cons]
theorem X_symm (A B : List V) : X G A B = X G B A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [X_cons_left, X_cons_right, ih]
    have : ∀ B : List V, X G [a] B = X G B [a] := by
      intro B
      induction B with
      | nil => simp
      | cons b B ihB => rw [X_cons_right, X_cons_left b B, ihB, X_single, X_single, G.adj_comm]
    rw [this]
theorem X_count (g : V) (l : List V) : X G [g] l = l.countP fun b => decide (G.Adj g b) := by
  simp [X]
theorem X_eq_zero {A B : List V} : X G A B = 0 ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  simp [X, List.sum_eq_zero_iff, List.countP_eq_zero]

@[simp] theorem E_nil : E G [] = 0 := rfl
theorem E_cons (a : V) (l : List V) : E G (a :: l) = X G [a] l + E G l := rfl
@[simp] theorem E_single (a : V) : E G [a] = 0 := by simp [E_cons]
theorem E_append (A B : List V) : E G (A ++ B) = E G A + E G B + X G A B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.cons_append, E_cons, E_cons, ih, X_append_right, X_cons_left a A B]; omega
theorem E_reverse (A : List V) : E G A.reverse = E G A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have : X G [a] A.reverse = X G [a] A := by simp [X]
    rw [List.reverse_cons, E_append, ih, E_single, X_symm, this, E_cons]
    omega
theorem X_reverse_right (A B : List V) : X G A B.reverse = X G A B := by
  induction A with
  | nil => simp
  | cons a A ih => rw [X_cons_left, X_cons_left a A B, ih]; simp [X]

/-! ### Induced paths -/

theorem Ind.tail {a : V} {l : List V} (h : Ind G (a :: l)) : Ind G l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2.2

theorem ind_join {A B : List V} {r : V} :
    Ind G (A ++ r :: B) ↔ Ind G (A ++ [r]) ∧ Ind G (r :: B) ∧
      ∀ c ∈ A, ∀ d ∈ B, ¬ G.Adj c d ∧ c ≠ d := by
  induction A with
  | nil => simp [Ind]
  | cons a A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => simp [Ind]
      | cons b B => simp [Ind]; tauto
    | cons a' A =>
      simp only [List.cons_append, Ind] at ih ⊢
      rw [ih]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨h1, fun c hc => h2 c (by tauto), h3⟩, h4, ?_⟩
        rintro c (rfl | hc) d hd
        · exact h2 d (by tauto)
        · exact h5 c (by simpa using hc) d hd
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
        refine ⟨h1, ?_, h3, h4, fun c hc d hd => h5 c (Or.inr (by simpa using hc)) d hd⟩
        rintro c (hc | hc | hc)
        · exact h2 c (Or.inl hc)
        · exact h2 c (Or.inr hc)
        · exact h5 a (Or.inl rfl) c hc

theorem Ind.left {A B : List V} (h : Ind G (A ++ B)) : Ind G A := by
  rcases A.eq_nil_or_concat with rfl | ⟨A', a, rfl⟩
  · trivial
  · have : Ind G (A' ++ a :: B) := by simpa using h
    simpa using (ind_join.1 this).1

theorem Ind.right {A B : List V} (h : Ind G (A ++ B)) : Ind G B := by
  induction A with
  | nil => simpa using h
  | cons a A ih => exact ih (Ind.tail h)

/-- Gluing two induced paths by an edge. -/
theorem ind_glue {A B : List V} {a b : V} :
    Ind G (A ++ a :: b :: B) ↔ Ind G (A ++ [a]) ∧ Ind G (b :: B) ∧ G.Adj a b ∧
      (∀ d ∈ B, ¬ G.Adj a d ∧ a ≠ d) ∧ ∀ c ∈ A, ∀ d ∈ b :: B, ¬ G.Adj c d ∧ c ≠ d := by
  rw [ind_join]
  simp only [Ind]
  tauto

theorem Ind.pth {l : List V} (h : Ind G l) : Pth G l := by
  induction l with
  | nil => simp [Pth]
  | cons a l ih =>
    cases l with
    | nil => simp [Pth]
    | cons b l =>
      obtain ⟨h1, h2⟩ := ih h.2.2
      refine ⟨List.isChain_cons_cons.2 ⟨h.1, h1⟩, List.nodup_cons.2 ⟨?_, h2⟩⟩
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact G.loopless.irrefl _ h.1
      · exact (h.2.1 a hm).2 rfl

theorem Ind.E {l : List V} (h : Ind G l) (hl : l ≠ []) : E G l + 1 = l.length := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have := ih h.2.2 (by simp)
      have h0 : X G [a] l = 0 := X_eq_zero.2 (by
        intro x hx c hc
        rw [List.mem_singleton.1 hx]
        exact (h.2.1 c hc).1)
      rw [E_cons, X_cons_right, h0, X_single]
      simp only [h.1, ite_true]
      simp only [List.length_cons] at *
      omega

theorem Ind.reverse {l : List V} (h : Ind G l) : Ind G l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      have h1 := ih h.2.2
      have : (a :: b :: l).reverse = l.reverse ++ b :: a :: [] := by simp
      rw [this, ind_glue]
      refine ⟨by simpa using h1, trivial, h.1.symm, by simp, ?_⟩
      intro c hc d hd
      rw [List.mem_singleton.1 hd]
      have := h.2.1 c (List.mem_reverse.1 hc)
      exact ⟨fun e => this.1 e.symm, fun e => this.2 e.symm⟩

/-! ### Splitting a list at a contact -/

theorem split_suffix (p : V → Prop) {l : List V} {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ l.countP fun b => decide (p b)) :
    ∃ A z B, l = A ++ z :: B ∧ p z ∧ (z :: B).countP (fun b => decide (p b)) = c := by
  induction l with
  | nil => simp at h2; omega
  | cons a l ih =>
    by_cases h : c ≤ l.countP fun b => decide (p b)
    · obtain ⟨A, z, B, rfl, hz, hc⟩ := ih h
      exact ⟨a :: A, z, B, rfl, hz, hc⟩
    · by_cases ha : p a
      · refine ⟨[], a, l, rfl, ha, ?_⟩
        simp only [List.countP_cons, ha, decide_true, ite_true] at h2 ⊢
        omega
      · simp [ha] at h2; omega

theorem split_prefix (p : V → Prop) {l : List V} {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ l.countP fun b => decide (p b)) :
    ∃ A z B, l = A ++ z :: B ∧ p z ∧ (A ++ [z]).countP (fun b => decide (p b)) = c := by
  obtain ⟨A, z, B, h, hz, hc⟩ := split_suffix p (l := l.reverse) h1 (by simpa using h2)
  refine ⟨B.reverse, z, A.reverse, ?_, hz, ?_⟩
  · have := congrArg List.reverse h
    simpa using this
  · rw [← hc]
    simp [List.countP_append, List.countP_cons]

end ExactChords
