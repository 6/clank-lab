import Stable
import First
import Rectangle.Control
import Eleven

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

/-- The 4-3-4 packing: walls at 0 and W, 0 and H, with the centers written out. -/
def FourThreeFour (r W H : ℝ) (x y : Fin 11 → ℝ) : Prop :=
  W = 2*(1+√3)*r ∧ H = 8*r ∧ ∃ e : Equiv.Perm (Fin 11),
    (∀ i, i.val < 4 → x (e i) = r ∧ y (e i) = (2*i.val+1)*r) ∧
    (∀ i, 4 ≤ i.val → i.val < 7 →
      x (e i) = (1+√3)*r ∧ y (e i) = (2*((i.val : ℝ)-4)+2)*r) ∧
    (∀ i, 7 ≤ i.val →
      x (e i) = (1+2*√3)*r ∧ y (e i) = (2*((i.val : ℝ)-7)+1)*r)

private theorem readStaggered {r W H : ℝ} {x y : Fin 11 → ℝ} (hr : 0 < r)
    (s : Eleven.Staggered r W H x y) : FourThreeFour r W H x y := by
  obtain ⟨w, h, e, p, q⟩ := s
  have back {f : Fin 11 → ℝ} {i : Fin 11} {c : ℝ} (t : Eleven.unit r f i = c) :
      f i = (1+2*c)*r := by
    unfold Eleven.unit at t
    rw [div_eq_iff (by positivity)] at t
    linarith
  refine ⟨by rw [w]; ring, h, e, fun i hi => ?_, fun i lo hi => ?_, fun i lo => ?_⟩
  · have t := p false ⟨i.val, hi⟩
    exact ⟨(back t.1).trans (by simp), (back t.2).trans (by ring)⟩
  · have ei : Eleven.mid ⟨i.val-4, by omega⟩ = i := Fin.ext (by simp only [Eleven.mid]; omega)
    have t := q ⟨i.val-4, by omega⟩
    rw [ei] at t
    exact ⟨(back t.1).trans (by ring),
      (back t.2).trans (by simp only [Nat.cast_sub lo]; push_cast; ring)⟩
  · have ei : Eleven.outer true ⟨i.val-7, by omega⟩ = i :=
      Fin.ext (by simp only [Eleven.outer, ite_true]; omega)
    have t := p true ⟨i.val-7, by omega⟩
    rw [ei] at t
    exact ⟨(back t.1).trans (by simp),
      (back t.2).trans (by simp only [Nat.cast_sub lo]; push_cast; ring)⟩

example (r : ℝ) (hr : 0 < r) :
    (∃ W H x y, Disks (n := 11) r W H x y ∧ W*H = 16*(1+√3)*r^2) ∧
    ∀ W H x y, Disks (n := 11) r W H x y → 16*(1+√3)*r^2 ≤ W*H ∧
      (W*H = 16*(1+√3)*r^2 → FourThreeFour r W H x y ∨ FourThreeFour r H W y x) := by
  obtain ⟨⟨W, H, x, y, p, a⟩, h⟩ := Eleven.optimalEleven r hr
  exact ⟨⟨W, H, x, y, same.mpr p, a⟩, fun W H x y d =>
    ⟨(h W H x y (same.mp d)).1, fun t =>
      ((h W H x y (same.mp d)).2 t).imp (readStaggered hr) (readStaggered hr)⟩⟩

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

/-- info: 'Eleven.optimalEleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Eleven.optimalEleven

/-- info: 'Eleven.coverage_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Eleven.coverage_eleven
