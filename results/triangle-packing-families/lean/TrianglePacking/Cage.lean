import TrianglePacking.Interval
import TrianglePacking.Ripple
/-! The 1995 pattern with a "depressed cage", for `T(2k+1)+1` disks. -/
namespace TrianglePacking

/-- disk `i` of row `r` of the lattice, lifted by `s` rows and touching the left side -/
noncomputable def C (s : ℝ) (r i : ℕ) : ℝ × ℝ := ((r + s) / 2 + i, (r + s) * (√3 / 2))

/-- The contacts of the pattern with `2k+1` rows and side `2k + s`, with the cage in the left corner:
disks `A₁ = (0,0)`, `A₂ = C 1 0`, `A₃`, …, `A₁₁`, and from the right corner a ripple of `k - 2` raised
disks whose last floor disk is `A₁₁`. Of two possible places, `OnLeft` picks the one in the figure. -/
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

/-! ### Interval bounds -/

def sqrt3 : Iv := (Nat.sqrt (3 * 10 ^ 32), Nat.sqrt (3 * 10 ^ 32) + 1)

def CB (s : Iv) (r i : ℕ) : Box :=
  ((((Iv.nat r).add s).half).add (Iv.nat i), ((Iv.nat r).add s).mul sqrt3.half)

def floorB (a : Iv) : Box := (a, Iv.nat 0)

/-- lower bound for `√(1 - y²)` -/
def low (y : Iv) : ℤ :=
  let m := max (y.1 * y.1) (y.2 * y.2)
  Nat.sqrt (NN * NN - m).toNat

def lowOk (y : Iv) : Bool := decide (low y * low y + max (y.1 * y.1) (y.2 * y.2) ≤ NN * NN)

/-- the cage leaves more than `T / 10⁵` for every excess in the interval `s` -/
def cell (T : ℤ) (s : Iv) : Bool :=
  let A2 := CB s 1 0
  let O := floorB (Iv.nat 0)
  let A3 := meet A2 O
  let a4 := A3.1.add A3.1
  let A5 := meet A2 (floorB a4)
  let A6 := meet (CB s 2 0) A5
  let A7 := meet (CB s 3 1) A6
  let A8 := meet (CB s 2 3) A7
  let F9 := floorB (a4.add (Iv.nat 1))
  let A10 := meet A8 F9
  hgtOk (dist2 A2 O) && decide (0 ≤ A3.1.1) && hgtOk (dist2 A2 (floorB a4)) &&
  hgtOk (dist2 (CB s 2 0) A5) && hgtOk (dist2 (CB s 3 1) A6) && hgtOk (dist2 (CB s 2 3) A7) &&
  hgtOk (dist2 A8 F9) && lowOk A10.2 &&
  decide (2 * T * 10 ^ 11 < 2 * (A10.1.1 + low A10.2) - 7 * NN - s.2)

theorem sqrt3_in : In √3 sqrt3 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 := Nat.sqrt_le' (3 * 10 ^ 32)
  have h2 := Nat.lt_succ_sqrt' (3 * 10 ^ 32)
  unfold In sqrt3
  generalize Nat.sqrt (3 * 10 ^ 32) = r at *
  have h1' : (r : ℝ) ^ 2 ≤ 3 * 10 ^ 32 := by exact_mod_cast h1
  have h2' : 3 * 10 ^ 32 < ((r : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have e : (√3 * 10 ^ 16) ^ 2 = 3 * 10 ^ 32 := by rw [mul_pow, h3]; norm_num
  push_cast
  constructor
  · exact (sq_le_sq₀ (by positivity) (by positivity)).1 (by rw [e]; exact h1')
  · exact (sq_le_sq₀ (by positivity) (by positivity)).1 (by rw [e]; exact h2'.le)

theorem CB_in {s : ℝ} {S : Iv} (h : In s S) (r i : ℕ) : InB (C s r i) (CB S r i) :=
  ⟨(((In.nat r).add h).half).add (In.nat i), ((In.nat r).add h).mul sqrt3_in.half⟩

theorem floor_in {a : ℝ} {A : Iv} (h : In a A) : InB (a, 0) (floorB A) :=
  ⟨h, by have := In.nat 0; rw [Nat.cast_zero] at this; exact this⟩

theorem low_sound {y a x : ℝ} {I : Iv} (hy : In y I) (hok : lowOk I = true)
    (h : (a - x) ^ 2 + (0 - y) ^ 2 = 1) (hx : x ≤ a) : (low I : ℝ) ≤ (a - x) * 10 ^ 16 := by
  rw [lowOk, decide_eq_true_eq] at hok
  have hL : (0 : ℤ) ≤ low I := by unfold low; positivity
  generalize low I = L at *
  have hok' : (L : ℝ) * L + max ((I.1 : ℝ) * I.1) (I.2 * I.2) ≤ 10 ^ 16 * 10 ^ 16 := by
    rw [← NN_cast]; exact_mod_cast hok
  have hyy : (y * 10 ^ 16) ^ 2 ≤ max ((I.1 : ℝ) * I.1) (I.2 * I.2) := by
    obtain ⟨h1, h2⟩ := hy
    rcases le_total 0 (y * 10 ^ 16) with h0 | h0
    · refine le_trans ?_ (le_max_right _ _); nlinarith
    · refine le_trans ?_ (le_max_left _ _); nlinarith
  refine (sq_le_sq₀ (by exact_mod_cast hL) (mul_nonneg (by linarith) (by positivity))).1 ?_
  have : ((a - x) * 10 ^ 16) ^ 2 + (y * 10 ^ 16) ^ 2 = 10 ^ 16 * 10 ^ 16 := by
    linear_combination (10 ^ 16) ^ 2 * h
  nlinarith

theorem cell_sound {T : ℤ} {S : Iv} (h : cell T S = true) {k : ℕ} {s : ℝ} (hs : In s S)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) :
    (T : ℝ) / 10 ^ 5 < a11 - 7 / 2 - s / 2 := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3, h3'⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩, h11⟩, hT⟩ := h
  have b2 := CB_in hs 1 0
  have b0 : InB ((0 : ℝ), (0 : ℝ)) (floorB (Iv.nat 0)) := floor_in (by simpa using In.nat 0)
  have b3 := meet_sound b2 b0 h3 p.t32 p.t31 p.o3
  have hx3 : 0 ≤ A3.1 := by
    have h1 := b3.1.1
    have h2 : (0 : ℝ) ≤ ((meet (CB S 1 0) (floorB (Iv.nat 0))).1.1 : ℝ) := by exact_mod_cast h3'
    exact nonneg_of_mul_nonneg_left (h2.trans h1) (by positivity)
  have e4 : a4 = A3.1 + A3.1 := by
    have h1 := p.t31
    have h2 := p.t43
    unfold Touch at h1 h2
    simp only at h1 h2
    have : (a4 - A3.1) ^ 2 = A3.1 ^ 2 := by linarith
    have := (sq_eq_sq₀ (by linarith [p.o4]) hx3).1 this
    linarith
  have b4 : In a4 ((meet (CB S 1 0) (floorB (Iv.nat 0))).1.add (meet (CB S 1 0) (floorB (Iv.nat 0))).1) := by rw [e4]; exact b3.1.add b3.1
  have b5 := meet_sound b2 (floor_in b4) h5 p.t52 p.t54 p.o5
  have b6 := meet_sound (CB_in hs 2 0) b5 h6 p.t6C p.t65 p.o6
  have b7 := meet_sound (CB_in hs 3 1) b6 h7 p.t7C p.t76 p.o7
  have b8 := meet_sound (CB_in hs 2 3) b7 h8 p.t8C p.t87 p.o8
  have e9 : a9 = a4 + (1 : ℕ) := by
    have h2 := p.t94
    unfold Touch at h2
    simp only [sub_self] at h2
    have : (a9 - a4) ^ 2 = 1 ^ 2 := by linarith
    have := (sq_eq_sq₀ (by linarith [p.o9]) (by norm_num)).1 this
    push_cast; linarith
  have b9 : In a9 (((meet (CB S 1 0) (floorB (Iv.nat 0))).1.add (meet (CB S 1 0) (floorB (Iv.nat 0))).1).add (Iv.nat 1)) := by rw [e9]; exact b4.add (In.nat 1)
  have b10 := meet_sound b8 (floor_in b9) h10 p.t108 p.t109 p.o10
  have b11 := low_sound b10.2 h11 p.t1110 p.o11
  have h1 := b10.1.1
  have hT' := (Int.cast_lt (R := ℝ)).2 hT
  push_cast [NN_cast] at hT'
  have h2 := hs.2
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- the bound on a grid of `n` cells of width `d` -/
def cageB (T : ℤ) (d n : ℕ) : Bool :=
  (List.range n).all fun j => cell T ((j * d : ℕ), ((j + 1) * d : ℕ))

theorem cageB_sound {T : ℤ} {d n : ℕ} (hd : 0 < d) (h : cageB T d n = true) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s * 10 ^ 16 < (d : ℝ) * n) : ∃ j, cell T ((j * d : ℕ), ((j + 1) * d : ℕ)) = true ∧
      In s ((j * d : ℕ), ((j + 1) * d : ℕ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Nat.floor_le (div_nonneg (mul_nonneg hs (by positivity : (0 : ℝ) ≤ 10 ^ 16)) hd'.le)
  have h2 := Nat.lt_floor_add_one (s * 10 ^ 16 / d)
  set j := ⌊s * 10 ^ 16 / d⌋₊
  rw [le_div_iff₀ hd'] at h1
  rw [div_lt_iff₀ hd'] at h2
  have hj : j < n := by
    have : (j : ℝ) * d < n * d := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hd'.le
  unfold cageB at h
  rw [List.all_eq_true] at h
  refine ⟨j, h j (List.mem_range.2 hj), ?_, ?_⟩
  · push_cast; exact h1
  · push_cast; exact h2.le

/-- the cage leaves more than 1.38895 for every excess up to 0.17811 -/
theorem cage_ok : cageB 138895 29685000000 60000 = true := by native_decide

theorem CagePattern.need {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 17811 / 100000)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : 138895 / 10 ^ 5 < z s (k - 2) := by
  obtain ⟨j, h1, h2⟩ := cageB_sound (by norm_num) cage_ok hs (by push_cast; linarith)
  have h3 := cell_sound h1 h2 p
  have h4 := (p.ripple.values hs).1 (k - 2) le_rfl
  have h5 := p.closes
  have h6 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub hk]; norm_num
  rw [h6] at h5
  push_cast at h3
  linarith

end TrianglePacking
