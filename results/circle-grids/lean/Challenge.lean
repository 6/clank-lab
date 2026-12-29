import Stable
import First
import Rectangle.Control

/-! Statements in disk coordinates and in units of one diameter.
All tests here are checked by the default Lake build. -/

open Rectangle Rectangle.Stability

namespace Challenge

def Disks {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) : Prop :=
  0 < r ∧
  (∀ i u v, (u-x i)^2 + (v-y i)^2 ≤ r^2 → 0 ≤ u ∧ u ≤ W ∧ 0 ≤ v ∧ v ≤ H) ∧
  (∀ i j, i ≠ j → ∀ u v, (u-x i)^2 + (v-y i)^2 < r^2 →
    (u-x j)^2 + (v-y j)^2 < r^2 → False)

def Upper (n : ℕ) : Prop :=
  ∀ (r W H : ℝ) (x y : Fin n → ℝ), Disks r W H x y → (n : ℝ)*r^2/(W*H) ≤ 1/4

def Sharp (n : ℕ) : Prop :=
  ∃ (r W H : ℝ) (x y : Fin n → ℝ), Disks r W H x y ∧ (n : ℝ)*r^2/(W*H) = 1/4

private theorem same {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ} :
    Disks r W H x y ↔ Packing r W H x y :=
  ⟨fun ⟨hr, hw, hd⟩ => ⟨hr, hw, hd⟩, fun p => ⟨p.radius, p.inside, p.disjoint⟩⟩

private theorem readBound {n : ℕ} (h : Bound n ∧ Attains n) : Upper n ∧ Sharp n := by
  obtain ⟨r, W, H, x, y, hp, he⟩ := h.2
  exact ⟨fun _ _ _ _ _ p => h.1 _ _ _ _ _ (same.mp p), r, W, H, x, y, same.mpr hp, he⟩

example : Upper 9 ∧ Sharp 9 := readBound optimalNine
example : Upper 10 ∧ Sharp 10 := readBound optimalTen
example : ¬ Upper 11 := fun h => eleven fun _ _ _ _ _ p => h _ _ _ _ _ (same.mpr p)

def Grid {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) (m k : ℕ) : Prop :=
  let δ := (1+a)*(1+b) - n
  |a-(m : ℝ)| ≤ δ ∧ |b-(k : ℝ)| ≤ δ ∧
    ∃ f : Fin n ≃ Fin (m+1) × Fin (k+1),
      ∀ i, |x i-((f i).1.val : ℝ)| ≤ δ ∧ |y i-((f i).2.val : ℝ)| ≤ δ

variable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
include ha hab

example (x y : Fin 9 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ b)
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2 + (y i-y j)^2)
    (e : (1+a)*(1+b) < 9.00005) : Grid x y a b 0 8 ∨ Grid x y a b 2 2 :=
  stableNine ⟨x,y,hx,hy,hs⟩ ha hab e

example (x y : Fin 10 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ b)
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2 + (y i-y j)^2)
    (e : (1+a)*(1+b) < 10.00005) : Grid x y a b 0 9 ∨ Grid x y a b 1 4 :=
  stableTen ⟨x,y,hx,hy,hs⟩ ha hab e

end Challenge

-- Tangent neighbors are allowed. A shorter separation fails the test.
example : Test 2 1 4 2 (gridX 2) (gridY 2) := by unfold Test; decide
example : ¬ Test 2 1 4 2 (fun i => 1 + (i.val : ℤ)) (gridY 2) := by unfold Test; decide

/-- info: 'Rectangle.optimalNine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.optimalNine

/-- info: 'Rectangle.optimalTen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.optimalTen

/-- info: 'Rectangle.eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.eleven

/-- info: 'Rectangle.Stability.stableNine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Stability.stableNine

/-- info: 'Rectangle.Stability.stableTen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Stability.stableTen

/-- info: 'Rectangle.Stability.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Stability.rigidity
