-- Colorings of the Petersen graph with an edge removed, for the 4-cycle step.
import SubcubicPacking.Square

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

namespace Omitted
-- Vertices indexed as 12,34,13,14,23,24,15,25,35,45.
abbrev I := Fin 10
def mask (i : I) : Nat := match i.val with
  | 0 => 3 | 1 => 12 | 2 => 5 | 3 => 9 | 4 => 6
  | 5 => 10 | 6 => 17 | 7 => 18 | 8 => 20 | _ => 24
def adj (i j : I) : Bool :=
  (mask i &&& mask j == 0) && !(i.val < 2 && j.val < 2)
def label (i : I) : Nat :=
  if i.val < 2 then 1 else if i.val < 6 then i.val else 0
def encode (n : Nat) : B :=
  ⟨n = 1,n = 2,n = 3,n = 4,n = 5⟩
def color (i : I) := encode (label i)
theorem check : (∀ i : I, label i ≤ 5) ∧
    (∀ i j, adj i j = true → label i ≠ label j) ∧
    (∀ i j k, i ≠ k → adj i j = true → adj j k = true → label i ≠ 0 → label i ≠ label k) ∧
    (∀ i : I, i.val < 2 → label i = 1 ∧ (∃ j, adj i j = true) ∧
      (∀ j, adj i j = true → label j = 0)) := by decide +kernel

theorem atom (n : Nat) (h : n ≤ 5) : At1 (encode n) := by
  simp only [At1,encode]; omega

theorem inj (i j : Nat) (hi : i ≤ 5) (hj : j ≤ 5) (e : encode i = encode j) : i = j := by
  simp only [same,encode] at e; omega

theorem clean (i j : Nat) (n : i ≠ 0 → i ≠ j) : Apart (encode i) (encode j) := by
  simp [Apart,same,band_a,band_b,band_c,band_d,band_e,nil_a,nil_b,nil_c,nil_d,nil_e,encode]
  grind

theorem good (F : Graph I) (edge : ∀ i j, F.E i j ↔ adj i j = true) :
    F.Good color ∧ ∀ i : I, i.val < 2 →
      (∃ t, F.E i t) ∧ (∀ t, F.E i t → color t = 0) := by
  obtain ⟨bound,e,n,ends⟩ := check
  constructor
  · refine ⟨fun i => atom _ (bound i),?_,?_⟩
    · exact fun {i j} h eq => e i j ((edge i j).mp h) (inj _ _ (bound i) (bound j) eq)
    · rintro i j h (r|⟨k,r,s⟩)
      · exact clean _ _ (fun _ => e i j ((edge i j).mp r))
      exact clean _ _ (n i k j h ((edge i k).mp r) ((edge k j).mp s))
  intro i h
  obtain ⟨_,⟨j,r⟩,s⟩ := ends i h
  refine ⟨⟨j,(edge i j).mpr r⟩,?_⟩
  intro t l
  unfold color
  rw [s t ((edge i t).mp l)]
  simp [same,encode,nil_a,nil_b,nil_c,nil_d,nil_e]
end Omitted
