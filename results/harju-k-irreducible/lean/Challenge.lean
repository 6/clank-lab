import Harju

namespace Challenge

abbrev Letter := Fin 3

def squareFree (s : List Letter) : Prop :=
  ∀ p x q, s = p ++ x ++ x ++ q → x = []

def allPrefixes (w : Nat → Letter) : Prop :=
  ∀ n, squareFree ((List.range n).map w)

def finiteWord (k n : Nat) : Prop :=
  ∃ s : List Letter, s.length = n ∧ squareFree s ∧
    ∀ u v z, s = u ++ v ++ z → u ≠ [] → v.length = k →
      z ≠ [] → ¬ squareFree (u ++ z)

def excluded (k n : Nat) : Prop :=
  (k = 1 ∧ (n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 12)) ∨
  (k = 2 ∧ n = 6) ∨ (k = 4 ∧ (n = 8 ∨ n = 9))

theorem classification (cert : Harju.Inputs) :
    ∀ k : Nat, 0 < k →
      (∃ w : Nat → Letter, allPrefixes w ∧ ∀ i : Nat, 0 < i →
        ¬ allPrefixes (fun j => if j < i then w j else w (j+k))) ∧
      ∀ n : Nat, finiteWord k n ↔ ¬ excluded k n :=
  Harju.main_of_inputs cert

example : excluded 4 9 := by simp [excluded]
example : ¬ excluded 4 10 := by simp [excluded]
example : ¬ squareFree [0, 0] := by
  intro h
  have := h [] [0] [] rfl
  contradiction

/-- info: 'Challenge.classification' depends on axioms: [propext, Classical.choice, Harju.bean, Harju.thue, Quot.sound] -/
#guard_msgs in
#print axioms classification

end Challenge
