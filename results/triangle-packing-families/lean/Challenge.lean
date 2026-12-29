import TrianglePacking.Main
import Graham
/-!
Theorems 1 and 2 of the paper, with every definition that Mathlib lacks written out here. The proofs only pass to the same definitions in
`TrianglePacking`.

A disk packing is given by its centers, at mutual distances at least 1. The packings of Graham and Lubachevsky are given by their
contacts, so each theorem speaks about every packing with these contacts. Their excess `x` is assumed to be at least 0, which follows from
Oler's theorem (see `TrianglePacking.Fits.excess_nonneg`).
-/
namespace Challenge

/-- triangular numbers -/
def T (j : ℕ) : ℕ := j * (j + 1) / 2

/-- `n` points at mutual distances at least 1 fit in the equilateral triangle with corners `(0,0)`, `(S,0)`, `(S/2, S√3/2)`. -/
def Fits (n : ℕ) (S : ℝ) : Prop :=
  ∃ P : Finset (ℝ × ℝ), P.card = n ∧
    (∀ a ∈ P, 0 ≤ a.2 ∧ a.2 ≤ √3 * a.1 ∧ a.2 ≤ √3 * (S - a.1)) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 1 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Least nonnegative side for the centers of n disks of unit diameter. -/
noncomputable def L (n : ℕ) : ℝ := sInf {s : ℝ | 0 ≤ s ∧ Fits n s}

open Filter Topology

/-- **Theorem 1.** The cost of the extra disks tends to zero exactly when
their number divided by the number of rows tends to zero. -/
theorem tight (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ c m) :
    Tendsto (fun m => L (T m + c m) - ((m : ℝ) - 1)) atTop (𝓝 0) ↔
    Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0) :=
  TrianglePacking.tight c hc

/-- info: 'Challenge.tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Challenge.tight

/-- The contacts of the packings for `T(2k)+1` (`q = 1`) and `T(3k+1)+2` (`q = 2`), with `p = k`. There are `m = (p+1)(q+1) - 2` rows and
the side is `m - 1 + s`. The bottom `q` rows are upright and inverted triangles in turn. Upright triangle `i` is moved by `(u i, 0)` from
its lattice place and inverted triangle `i` by `(w i, e i)`. The rows above are moved by `(s/2, s√3/2)`. Disk `j` of row `r` has lattice
place `(j + r/2, r√3/2)`. -/
structure Pattern (p q : ℕ) (s : ℝ) (u w e : ℕ → ℝ) : Prop where
  q_pos : 1 ≤ q
  /-- the first upright triangle stands in the left corner -/
  left : u 0 = 0
  /-- the last disk of the floor is in the right corner -/
  right : ((p * (q + 1) + (q - 1) : ℕ) : ℝ) + u p = ((((p + 1) * (q + 1) - 2 : ℕ) : ℝ) - 1) + s
  /-- in each row, inverted triangle `i` touches upright triangle `i` -/
  touch_left : ∀ i < p, ∀ r < q,
    (((i * (q + 1) + (q - r) : ℕ) : ℝ) + r / 2 + w i - (((i * (q + 1) + (q - r - 1) : ℕ) : ℝ) + r / 2 + u i)) ^ 2
      + (r * (√3 / 2) + e i - r * (√3 / 2)) ^ 2 = 1
  /-- in each row, inverted triangle `i` touches upright triangle `i + 1` -/
  touch_right : ∀ i < p, ∀ r < q,
    ((((i + 1) * (q + 1) : ℕ) : ℝ) + r / 2 + u (i + 1) - (((i * (q + 1) + q : ℕ) : ℝ) + r / 2 + w i)) ^ 2
      + (r * (√3 / 2) - (r * (√3 / 2) + e i)) ^ 2 = 1
  /-- the top row of inverted triangle `i` touches row `q`, disk by disk -/
  touch_top : ∀ i < p, ∀ j, 1 ≤ j → j ≤ q →
    (((i * (q + 1) + j : ℕ) : ℝ) + (q - 1) / 2 + w i - (((i * (q + 1) + (j - 1) : ℕ) : ℝ) + q / 2 + s / 2)) ^ 2
      + ((q + s) * (√3 / 2) - ((q - 1) * (√3 / 2) + e i)) ^ 2 = 1
  /-- neighbors stand in their order from left to right -/
  order_left : ∀ i < p, 0 ≤ 1 + w i - u i
  order_right : ∀ i < p, 0 ≤ 1 + u (i + 1) - w i
  /-- of the two places at distance 1 from the disk before it and the disk above, the raised one takes the right one -/
  side : ∀ i < p, 0 ≤ (1 + w i - u i) * ((1 + s) * (√3 / 2)) - e i * ((1 + s) / 2 - u i)

/-- the contacts of `n` raised disks in the bottom row, which is `Pattern` with `q = 1` without its right end -/
structure Ripple (n : ℕ) (s : ℝ) (u w e : ℕ → ℝ) : Prop where
  left : u 0 = 0
  touch_left : ∀ i < n, (1 + w i - u i) ^ 2 + e i ^ 2 = 1
  touch_right : ∀ i < n, (1 + u (i + 1) - w i) ^ 2 + e i ^ 2 = 1
  touch_top : ∀ i < n, (1 + w i - (1 + s) / 2) ^ 2 + ((1 + s) * (√3 / 2) - e i) ^ 2 = 1
  order_left : ∀ i < n, 0 ≤ 1 + w i - u i
  order_right : ∀ i < n, 0 ≤ 1 + u (i + 1) - w i
  side : ∀ i < n, 0 ≤ (1 + w i - u i) * ((1 + s) * (√3 / 2)) - e i * ((1 + s) / 2 - u i)

/-- disk `i` of row `r` of the lattice, lifted by `s` rows and touching the left side -/
noncomputable def C (s : ℝ) (r i : ℕ) : ℝ × ℝ := ((r + s) / 2 + i, (r + s) * (√3 / 2))

/-- distance 1 -/
def Touch (a b : ℝ × ℝ) : Prop := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1

/-- `x` is on the left of the way from `p` to `q`, or on this line -/
def OnLeft (p q x : ℝ × ℝ) : Prop := 0 ≤ (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

/-- The contacts of the packing for `T(2k+1)+1`, with `2k+1` rows and side `2k + s`, reflected so that its cage is in the left corner:
disks `A₁ = (0,0)`, `A₂ = C s 1 0`, `A₃`, …, `A₁₁`, and from the right corner a ripple of `k - 2` raised disks whose last floor disk is
`A₁₁`. `A₄ = (a4,0)`, `A₉ = (a9,0)` and `A₁₁ = (a11,0)` are on the floor. Of two possible places, `OnLeft` picks the one in the figure. -/
structure CagePattern (k : ℕ) (s : ℝ) (A3 A5 A6 A7 A8 A10 : ℝ × ℝ) (a4 a9 a11 : ℝ) (u w e : ℕ → ℝ) : Prop where
  t31 : Touch A3 (0, 0)
  t32 : Touch A3 (C s 1 0)
  o3 : OnLeft (C s 1 0) (0, 0) A3
  t43 : Touch (a4, 0) A3
  o4 : A3.1 ≤ a4
  t52 : Touch A5 (C s 1 0)
  t54 : Touch A5 (a4, 0)
  o5 : OnLeft (C s 1 0) (a4, 0) A5
  t6C : Touch A6 (C s 2 0)
  t65 : Touch A6 A5
  o6 : OnLeft (C s 2 0) A5 A6
  t7C : Touch A7 (C s 3 1)
  t76 : Touch A7 A6
  o7 : OnLeft (C s 3 1) A6 A7
  t8C : Touch A8 (C s 2 3)
  t87 : Touch A8 A7
  o8 : OnLeft (C s 2 3) A7 A8
  t94 : Touch (a9, 0) (a4, 0)
  o9 : a4 ≤ a9
  t108 : Touch A10 A8
  t109 : Touch A10 (a9, 0)
  o10 : OnLeft A8 (a9, 0) A10
  t1110 : Touch (a11, 0) A10
  o11 : A10.1 ≤ a11
  ripple : Ripple (k - 2) s u w e
  closes : a11 + (2 * ((k - 2 : ℕ) : ℝ) + u (k - 2)) = 2 * k + s

theorem CagePattern.to {k : ℕ} {s : ℝ} {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (h : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) :
    TrianglePacking.CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e :=
  { h with ripple := ⟨h.ripple.left, h.ripple.touch_left, h.ripple.touch_right, h.ripple.touch_top, h.ripple.order_left,
      h.ripple.order_right, h.ripple.side⟩ }
theorem Pattern.to {p q : ℕ} {s : ℝ} {u w e : ℕ → ℝ} (h : Pattern p q s u w e) : TrianglePacking.Pattern p q s u w e :=
  ⟨h.q_pos, h.left, h.right, h.touch_left, h.touch_right, h.touch_top, h.order_left, h.order_right, h.side⟩

/-- **Theorem 2, first family.** For every `k ≥ 734`, `T(2k)+1` disks fit in a smaller triangle than the 1995 packing, whose side is
`2k - 1 + x`. -/
theorem family_2k (k : ℕ) (hk : 734 ≤ k) : ∃ S : ℝ, Fits (T (2 * k) + 1) S ∧
    ∀ (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k 1 x u w e → S < 2 * k - 1 + x := by
  obtain ⟨S, h, h'⟩ := TrianglePacking.family_2k k hk
  exact ⟨S, h, fun x u w e hx p => h' x u w e hx p.to⟩

/-- **Theorem 2, second family.** For every `k ≥ 734`, `T(2k+1)+1` disks fit in a smaller triangle than the 1995 packing, whose side is
`2k + x`. -/
theorem family_2k1 (k : ℕ) (hk : 734 ≤ k) : ∃ S : ℝ, Fits (T (2 * k + 1) + 1) S ∧
    ∀ (x : ℝ) (A3 A5 A6 A7 A8 A10 : ℝ × ℝ) (a4 a9 a11 : ℝ) (u w e : ℕ → ℝ), 0 ≤ x →
      CagePattern k x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e → S < 2 * k + x := by
  obtain ⟨S, h, h'⟩ := TrianglePacking.family_2k1 k hk
  exact ⟨S, h, fun x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e hx p => h' x A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e hx p.to⟩

/-- **Theorem 2, third family.** For every `k ≥ 759`, `T(3k+1)+2` disks fit in a smaller triangle than the 1995 packing, whose side is
`3k + x`. -/
theorem family_3k1 (k : ℕ) (hk : 759 ≤ k) : ∃ S : ℝ, Fits (T (3 * k + 1) + 2) S ∧
    ∀ (x : ℝ) (u w e : ℕ → ℝ), 0 ≤ x → Pattern k 2 x u w e → S < 3 * k + x := by
  obtain ⟨S, h, h'⟩ := TrianglePacking.family_3k1 k hk
  exact ⟨S, h, fun x u w e hx p => h' x u w e hx p.to⟩

/-! The smallest numbers of disks in the paper. -/
example : T (2 * 734) + 1 = 1078247 := by decide
example : T (2 * 734 + 1) + 1 = 1079716 := by decide
example : T (3 * 759 + 1) + 2 = 2595783 := by decide

end Challenge

/-- info: 'Challenge.family_2k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Challenge.family_2k

/-- info: 'Challenge.family_2k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Challenge.family_2k1

/-- info: 'Challenge.family_3k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Challenge.family_3k1
