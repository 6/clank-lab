import HuovaSaarelaCounting.Transfer
import Mathlib.Data.List.OfFn

namespace HuovaSaarela

variable {α : Type}

/-- Overlapping occurrences of a factor, scanning one starting position at a time. -/
noncomputable def factorCount (u : List α) : List α → ℕ
  | [] => 0
  | a :: w =>
    open Classical in
    (if (a :: w).take u.length = u then 1 else 0) + factorCount u w

/-- The original definition compares all nonempty factors of lengths at most `k`. -/
def AbelianEquivalent (k : ℕ) (u v : List α) : Prop :=
  ∀ t : List α, 0 < t.length → t.length ≤ k → factorCount t u = factorCount t v

def wordPower (p : ℕ) (root : List α) : List α :=
  (List.replicate p root).flatten

/-- The empty word and empty roots are excluded, and each word is counted once. -/
def StrongPower (k p : ℕ) (w : List α) : Prop :=
  w ≠ [] ∧ ∃ root : List α, root ≠ [] ∧ AbelianEquivalent k w (wordPower p root)

noncomputable def numberOfWords [Fintype α] (P : List α → Prop) (L : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun w : Fin L → α => P (List.ofFn w))).card

noncomputable def wordCount (q k p L : ℕ) : ℕ :=
  numberOfWords (StrongPower (α := Fin q) k p) L

/-- Ordinary suffix, read in the original order. -/
def suffix (h : ℕ) (w : List α) : List α := (w.reverse.take h).reverse

@[simp] theorem length_suffix (h : ℕ) (w : List α) :
    (suffix h w).length = min h w.length := by simp [suffix]

theorem suffix_eq_self {h : ℕ} {w : List α} (hw : w.length ≤ h) :
    suffix h w = w := by simp [suffix, List.take_of_length_le, hw]

theorem suffix_cons_of_le {h : ℕ} (a : α) (w : List α) (hw : h ≤ w.length) :
    suffix h (a :: w) = suffix h w := by
  simp [suffix, List.take_append, List.reverse_cons, Nat.sub_eq_zero_of_le hw]

/-- Edges are indexed by their exact `h+1` letters, retaining parallel loops at `h=0`. -/
abbrev Edge (α : Type) (h : ℕ) := Fin (h + 1) → α

def edgeStart {h : ℕ} (e : Edge α h) : List α := (List.ofFn e).take h

def edgeEnd {h : ℕ} (e : Edge α h) : List α := (List.ofFn e).drop 1

noncomputable def edgeCount {h : ℕ} (w : List α) (e : Edge α h) : ℕ :=
  factorCount (List.ofFn e) w

/-- Seam multiplicity for a single join of a root having prefix `s` and suffix `t`. -/
noncomputable def seamCount {h : ℕ} (s t : List α) (e : Edge α h) : ℕ :=
  edgeCount (t ++ s) e

def SupportAdjacent {h : ℕ} (S : Edge α h → Prop) (u v : List α) : Prop :=
  ∃ e, S e ∧
    ((edgeStart e = u ∧ edgeEnd e = v) ∨ (edgeStart e = v ∧ edgeEnd e = u))

/-- Both marked vertices and every vertex incident with a support edge must
lie in the same weak component. The empty support allows exactly `s = t`. -/
def ConnectedSupport {h : ℕ} (s t : List α) (S : Edge α h → Prop) : Prop :=
  ∀ v, (v = t ∨ ∃ e, S e ∧ (edgeStart e = v ∨ edgeEnd e = v)) →
    Relation.ReflTransGen (SupportAdjacent S) s v

theorem connectedSupport_empty {h : ℕ} (s t : List α) :
    ConnectedSupport (h := h) s t (fun _ => False) ↔ s = t := by
  constructor
  · intro H
    have ht := H t (Or.inl rfl)
    cases ht with
    | refl => rfl
    | tail _ he => obtain ⟨_, he, _⟩ := he; contradiction
  · rintro rfl v (rfl | ⟨_, he, _⟩)
    · exact .refl
    · contradiction

/-- The local test for lengths beyond the short-root cutoff. -/
def LongTest (h p : ℕ) (w : List α) : Prop :=
  let s := w.take h
  let t := suffix h w
  let c := fun e : Edge α h => (p - 1) * seamCount s t e
  p ∣ w.length ∧
    (∀ e, c e ≤ edgeCount w e ∧ edgeCount w e % p = c e % p) ∧
    ConnectedSupport s t (fun e => c e < edgeCount w e)

def ResidueTest (h p : ℕ) (w : List α) : Prop :=
  ∀ e : Edge α h, edgeCount w e % p =
    ((p - 1) * seamCount (w.take h) (suffix h w) e) % p

def HasLowEdgeCount (h p : ℕ) (w : List α) : Prop :=
  ∃ e : Edge α h, edgeCount w e ≤ (p - 1) * h

theorem factorCount_le (u w : List α) :
    factorCount u w ≤ w.length + 1 - u.length := by
  classical
  induction w with
  | nil => simp [factorCount]
  | cons a w ih =>
    rw [factorCount]
    by_cases he : (a :: w).take u.length = u
    · have hlen := congrArg List.length he
      simp only [List.length_take, List.length_cons] at hlen
      have hu' : u.length ≤ w.length + 1 := by omega
      simp only [he, ite_true, List.length_cons]
      omega
    · simp only [he, ite_false, zero_add, List.length_cons]
      omega

theorem seamCount_le {h : ℕ} {s t : List α}
    (hs : s.length ≤ h) (ht : t.length ≤ h) (e : Edge α h) :
    seamCount s t e ≤ h := by
  have he := factorCount_le (List.ofFn e) (t ++ s)
  simp only [List.length_ofFn, List.length_append] at he
  exact he.trans (by omega)

/-- Reverse a word without changing the set of indexed words of its length. -/
def reverseIndex (n : ℕ) : (Fin n → α) ≃ (Fin n → α) :=
  Equiv.arrowCongr (Fin.revPerm : Equiv.Perm (Fin n)) (Equiv.refl α)

theorem ofFn_reverseIndex (n : ℕ) (w : Fin n → α) :
    List.ofFn (reverseIndex n w) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [reverseIndex, List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm 1]

end HuovaSaarela
