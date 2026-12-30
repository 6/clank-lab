/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The hypotheses of the statements about stages can be met: a drawing in which the cuts move a curve
to any given distance `L`. The guide is `x`, and three pairwise adjacent curves each meet it in the
two ends of `2 ^ L - 1` chords. The intervals of all chords are nested on the guide. On each curve
the chords are arranged as a binary tree with nodes `1, 2, …`: the chords `2n` and `2n + 1` lie on
the two sides of the chord `n`, in the region that it divides. A region made by a cut at the chord
`n` gets a vertex whose level is one more than the depth of `n` in the tree.
-/
import Statements

namespace DiskGraphs.Deep

open DiskGraphs Drawing

/-! ### The binary tree -/

/-- `n` is `m` or below it in the tree. -/
def Desc (m n : ℕ) : Prop := ∃ k, n / 2 ^ k = m

theorem Desc.refl (n : ℕ) : Desc n n := ⟨0, by simp⟩

theorem Desc.up {m n : ℕ} (h : Desc m (n / 2)) : Desc m n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hk⟩

theorem Desc.cases {m n : ℕ} (h : Desc m n) : m = n ∨ Desc m (n / 2) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => left; simpa using hk.symm
  | succ k => right; exact ⟨k, by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hk⟩

theorem Desc.le {m n : ℕ} (h : Desc m n) : m ≤ n := by
  obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _

/-- Two different nodes: one is below the other, or some node separates them. -/
theorem compare : ∀ (N n s : ℕ), n + s ≤ N → 1 ≤ n → 1 ≤ s → n ≠ s →
    (Desc (2 * n) s ∨ Desc (2 * n + 1) s) ∨ (Desc (2 * s) n ∨ Desc (2 * s + 1) n) ∨
      ∃ p, 1 ≤ p ∧ ((Desc (2 * p) n ∧ Desc (2 * p + 1) s) ∨
        (Desc (2 * p + 1) n ∧ Desc (2 * p) s)) := by
  -- the case in which `s` is the larger one
  have key : ∀ (N : ℕ), (∀ n s, n + s ≤ N → 1 ≤ n → 1 ≤ s → n ≠ s →
      (Desc (2 * n) s ∨ Desc (2 * n + 1) s) ∨ (Desc (2 * s) n ∨ Desc (2 * s + 1) n) ∨
      ∃ p, 1 ≤ p ∧ ((Desc (2 * p) n ∧ Desc (2 * p + 1) s) ∨
        (Desc (2 * p + 1) n ∧ Desc (2 * p) s))) →
      ∀ n s, n + s ≤ N + 1 → 1 ≤ n → n < s →
      (Desc (2 * n) s ∨ Desc (2 * n + 1) s) ∨
      ∃ p, 1 ≤ p ∧ ((Desc (2 * p) n ∧ Desc (2 * p + 1) s) ∨
        (Desc (2 * p + 1) n ∧ Desc (2 * p) s)) := by
    intro N ih n s hN hn hs
    by_cases e : n = s / 2
    · left
      rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
      · left; rw [show n = m by omega]; exact Desc.refl _
      · right; rw [show n = m by omega]; exact Desc.refl _
    rcases ih n (s / 2) (by omega) hn (by omega) e with h | h | ⟨p, hp, h⟩
    · exact Or.inl (h.imp Desc.up Desc.up)
    · right
      refine ⟨s / 2, by omega, ?_⟩
      rcases h with h | h
      · have := h.le
        refine Or.inl ⟨h, ?_⟩
        rw [show 2 * (s / 2) + 1 = s by omega]; exact Desc.refl _
      · have := h.le; omega
    · exact Or.inr ⟨p, hp, h.imp (fun h => ⟨h.1, h.2.up⟩) fun h => ⟨h.1, h.2.up⟩⟩
  intro N
  induction N with
  | zero => intro n s; omega
  | succ N ih =>
    intro n s hN hn hs e
    rcases Nat.lt_or_gt_of_ne e with h | h
    · rcases key N ih n s hN hn h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases key N ih s n (by omega) hs h with h | ⟨p, hp, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨p, hp, h.symm.imp And.symm And.symm⟩)

variable (L : ℕ)

/-- The length of the part of the curve that belongs to the subtree at `n`. -/
def wd (n : ℕ) : ℕ := (L + 1) * 2 ^ (L - Nat.log 2 n)

/-- The start of that part. -/
def lo (n : ℕ) : ℕ := if _h : n ≤ 1 then 0 else lo (n / 2) + if n % 2 = 0 then 0 else wd L n
decreasing_by omega

/-- The two ends of the chord `n`. -/
def ea (n : ℕ) : ℕ := lo L n + Nat.log 2 n + 1
def eb (n : ℕ) : ℕ := lo L n + wd L (2 * n)

variable {L}

theorem log_double {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
  rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)

theorem log_double' {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 (2 * n + 1) = Nat.log 2 n + 1 := by
  have := Nat.log_div_base 2 (2 * n + 1)
  rw [show (2 * n + 1) / 2 = n by omega] at this
  have : 0 < Nat.log 2 (2 * n + 1) := Nat.log_pos (by norm_num) (by omega)
  omega

theorem log_lt {n : ℕ} (hn : 1 ≤ n) (h : n < 2 ^ L) : Nat.log 2 n < L :=
  Nat.log_lt_of_lt_pow (by omega) h

theorem wd_pos (n : ℕ) : L + 1 ≤ wd L n := Nat.le_mul_of_pos_right _ (by positivity)

theorem wd_double {n : ℕ} (hn : 1 ≤ n) (h : n < 2 ^ L) : wd L n = 2 * wd L (2 * n) := by
  have := log_lt hn h
  unfold wd
  rw [log_double hn, show L - Nat.log 2 n = (L - (Nat.log 2 n + 1)) + 1 by omega, pow_succ]
  ring

theorem wd_double' {n : ℕ} (hn : 1 ≤ n) : wd L (2 * n + 1) = wd L (2 * n) := by
  unfold wd; rw [log_double hn, log_double' hn]

theorem lo_double {n : ℕ} (hn : 1 ≤ n) : lo L (2 * n) = lo L n := by
  rw [lo, dite_eq_right (by omega), ite_eq_left (by omega), show 2 * n / 2 = n by omega, add_zero]

theorem lo_double' {n : ℕ} (hn : 1 ≤ n) : lo L (2 * n + 1) = eb L n := by
  rw [lo, dite_eq_right (by omega), ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega,
    wd_double' hn, eb]

/-- The part of a subtree contains the parts of its subtrees. -/
theorem part_sub {m : ℕ} (hm : 1 ≤ m) : ∀ n, n < 2 ^ L → Desc m n →
    lo L m ≤ lo L n ∧ lo L n + wd L n ≤ lo L m + wd L m ∧ Nat.log 2 m ≤ Nat.log 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases h.cases with rfl | h'
    · exact ⟨le_rfl, le_rfl, le_rfl⟩
    have h2 := h'.le
    have i := ih (n / 2) (by omega) (by omega) h'
    have w := wd_double (L := L) (n := n / 2) (by omega) (by omega)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show 2 * k / 2 = k by omega] at *
      rw [lo_double (by omega), log_double (by omega)]
      omega
    · rw [show (2 * k + 1) / 2 = k by omega] at *
      rw [lo_double' (by omega), log_double' (by omega), wd_double' (by omega), eb]
      omega

theorem ea_lt_eb {n : ℕ} (hn : 1 ≤ n) (h : n < 2 ^ L) : ea L n < eb L n := by
  have := log_lt hn h
  have := wd_pos (L := L) (2 * n)
  unfold ea eb; omega

/-- A chord on the first side of `m` has both ends between those of `m`. -/
theorem left_in {m n : ℕ} (hm : 1 ≤ m) (h : n < 2 ^ L) (hd : Desc (2 * m) n) :
    ea L m < ea L n ∧ eb L n < eb L m := by
  have hn := hd.le
  obtain ⟨h1, h2, h3⟩ := part_sub (by omega) n h hd
  have w := wd_double (L := L) (n := n) (by omega) h
  have := wd_pos (L := L) (2 * n)
  rw [lo_double hm] at h1 h2
  rw [log_double hm] at h3
  unfold ea eb; omega

/-- A chord on the other side of `m` comes after it. -/
theorem right_out {m n : ℕ} (hm : 1 ≤ m) (h : n < 2 ^ L) (hd : Desc (2 * m + 1) n) :
    eb L m < ea L n := by
  have hn := hd.le
  obtain ⟨h1, h2, h3⟩ := part_sub (by omega) n h hd
  rw [lo_double' hm] at h1
  unfold ea; omega

/-- The place `z` is between the ends of the chord `n`. -/
def In (L n z : ℕ) : Prop := 4 * ea L n < z ∧ z < 4 * eb L n

/-- The first side. -/
theorem In.of_left {m n z : ℕ} (hm : 1 ≤ m) (h : n < 2 ^ L) (hd : Desc (2 * m) n)
    (hz : 4 * ea L n ≤ z ∧ z ≤ 4 * eb L n) : In L m z := by
  have := left_in hm h hd
  unfold In; omega

theorem In.not_of_right {m n z : ℕ} (hm : 1 ≤ m) (h : n < 2 ^ L) (hd : Desc (2 * m + 1) n)
    (hz : 4 * ea L n ≤ z ∧ z ≤ 4 * eb L n) : ¬ In L m z := by
  have := right_out hm h hd
  unfold In; omega

/-- The chord `m` does not separate the ends of the chord `n`. -/
theorem ends_in {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : m < 2 ^ L) (hn' : n < 2 ^ L) :
    In L m (4 * ea L n) ↔ In L m (4 * eb L n) := by
  have l := ea_lt_eb hn hn'
  by_cases e : n = m
  · subst e; unfold In; omega
  rcases compare _ m n le_rfl hm hn (Ne.symm e) with (h | h) | (h | h) | ⟨p, hp, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · exact iff_of_true (In.of_left hm hn' h ⟨le_rfl, by omega⟩) (In.of_left hm hn' h ⟨by omega, le_rfl⟩)
  · exact iff_of_false (In.not_of_right hm hn' h ⟨le_rfl, by omega⟩)
      (In.not_of_right hm hn' h ⟨by omega, le_rfl⟩)
  · have := left_in hn hm' h; unfold In; omega
  · have := right_out hn hm' h; have := ea_lt_eb hm hm'; unfold In; omega
  · have := left_in hp hm' h; have := right_out hp hn' h'; unfold In; omega
  · have := left_in hp hn' h'; have := right_out hp hm' h; unfold In; omega

/-- Different chords have different ends. -/
theorem ends_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : m < 2 ^ L) (hn' : n < 2 ^ L)
    (e : m ≠ n) : ea L m ≠ ea L n ∧ ea L m ≠ eb L n ∧ eb L m ≠ ea L n ∧ eb L m ≠ eb L n := by
  have l := ea_lt_eb hn hn'
  have l' := ea_lt_eb hm hm'
  rcases compare _ m n le_rfl hm hn e with (h | h) | (h | h) | ⟨p, hp, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · have := left_in hm hn' h; omega
  · have := right_out hm hn' h; omega
  · have := left_in hn hm' h; omega
  · have := right_out hn hm' h; omega
  · have := left_in hp hm' h; have := right_out hp hn' h'; omega
  · have := left_in hp hn' h'; have := right_out hp hm' h; omega

/-- The region of the place `z` after the cuts `1, …, t` is divided by the chord `s`, if there is
one: `s` is on the same side as `z` of every node above it. -/
def At (L s z : ℕ) : Prop :=
  ∀ m, 1 ≤ m → (Desc (2 * m) s → In L m z) ∧ (Desc (2 * m + 1) s → ¬ In L m z)

theorem exists_at (L z : ℕ) : ∀ t, ∃ s, t < s ∧ s / 2 ≤ t ∧ At L s z := by
  intro t
  induction t with
  | zero => exact ⟨1, by omega, by omega, fun m hm =>
      ⟨fun h => by have := h.le; omega, fun h => by have := h.le; omega⟩⟩
  | succ t ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    by_cases e : s = t + 1
    swap
    · exact ⟨s, by omega, by omega, h3⟩
    by_cases i : In L s z
    · refine ⟨2 * s, by omega, by omega, fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rcases h.cases with h | h
        · rwa [show m = s by omega]
        · exact (h3 m hm).1 (by rwa [show 2 * s / 2 = s by omega] at h)
      · rcases h.cases with h | h
        · omega
        · exact (h3 m hm).2 (by rwa [show 2 * s / 2 = s by omega] at h)
    · refine ⟨2 * s + 1, by omega, by omega, fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rcases h.cases with h | h
        · omega
        · exact (h3 m hm).1 (by rwa [show (2 * s + 1) / 2 = s by omega] at h)
      · rcases h.cases with h | h
        · rwa [show m = s by omega]
        · exact (h3 m hm).2 (by rwa [show (2 * s + 1) / 2 = s by omega] at h)

/-- A chord `m` with `m < s` that is not above `s` has the place `z` on its outer side. -/
theorem At.out {s z m : ℕ} (h : At L s z) (hm : 1 ≤ m) (hm' : m < 2 ^ L) (hs : m < s)
    (h1 : ¬ Desc (2 * m) s) : ¬ In L m z := by
  rcases compare _ m s le_rfl hm (by omega) (by omega) with (k | k) | (k | k) |
      ⟨p, hp, ⟨k, k'⟩ | ⟨k, k'⟩⟩
  · exact (h1 k).elim
  · exact (h m hm).2 k
  · have := k.le; omega
  · have := k.le; omega
  · intro i
    exact (h p hp).2 k' (In.of_left hp hm' k ⟨i.1.le, i.2.le⟩)
  · intro i
    exact In.not_of_right hp hm' k ⟨i.1.le, i.2.le⟩ ((h p hp).1 k')

/-- Every chord `m < s` has the place `z` on the same side as the chord `s`. -/
theorem At.same {s z m : ℕ} (h : At L s z) (hm : 1 ≤ m) (hs : m < s) (hs' : s < 2 ^ L) :
    In L m z ↔ In L m (4 * ea L s) := by
  have l := ea_lt_eb (L := L) (n := s) (by omega) hs'
  by_cases k : Desc (2 * m) s
  · exact iff_of_true ((h m hm).1 k) (In.of_left hm hs' k ⟨le_rfl, by omega⟩)
  · refine iff_of_false (h.out hm (by omega) hs k) ?_
    have g : At L s (4 * ea L s) := fun m hm =>
      ⟨fun k => In.of_left hm hs' k ⟨le_rfl, by omega⟩,
        fun k => In.not_of_right hm hs' k ⟨le_rfl, by omega⟩⟩
    exact g.out hm (by omega) hs k

/-- The chord above `s` bounds the region of `z`. -/
theorem At.parent {s z m : ℕ} (h : At L s z) (hs : 2 ≤ s) (hs' : s / 2 < 2 ^ L) (hm : 1 ≤ m)
    (hms : m < s) (hm' : m < 2 ^ L) (e : m ≠ s / 2) :
    In L m z ↔ In L m (4 * ea L (s / 2)) := by
  have l := ea_lt_eb (L := L) (n := s / 2) (by omega) hs'
  have g : At L (s / 2) z := fun m hm => ⟨fun k => (h m hm).1 k.up, fun k => (h m hm).2 k.up⟩
  rcases Nat.lt_or_gt_of_ne e with k | k
  · exact g.same hm k hs'
  · have n1 : ¬ Desc (2 * m) s := fun k' => by have := k'.le; omega
    refine iff_of_false (h.out hm hm' hms n1) ?_
    rcases compare _ m (s / 2) le_rfl hm (by omega) e with (k | k) | (k | k) |
      ⟨p, hp, ⟨k, k'⟩ | ⟨k, k'⟩⟩
    · have := k.le; omega
    · have := k.le; omega
    · have := left_in (by omega) hm' k; unfold In; omega
    · have := right_out (by omega) hm' k; unfold In; omega
    · have := left_in hp hm' k; have := right_out hp hs' k'; unfold In; omega
    · have := left_in hp hs' k'; have := right_out hp hm' k; unfold In; omega

/-- All other chords that bound the region are above `s`. -/
theorem At.cap_le {s z n : ℕ} (h : At L s z) (hn : 1 ≤ n) (hs : n < s) (hn' : n < 2 ^ L)
    (hc : ∀ m, 1 ≤ m → m ≤ s / 2 → m ≠ n → (In L m z ↔ In L m (4 * ea L n))) :
    n ≤ s / 2 := by
  have l := ea_lt_eb hn hn'
  rcases compare _ n s le_rfl hn (by omega) (by omega) with (k | k) | (k | k) |
      ⟨p, hp, ⟨k, k'⟩ | ⟨k, k'⟩⟩
  · have := k.le; omega
  · have := k.le; omega
  · have := k.le; omega
  · have := k.le; omega
  · have p1 := k.le; have p2 := k'.le
    exact ((h p hp).2 k' ((hc p hp (by omega) (by omega)).2
      (In.of_left hp hn' k ⟨le_rfl, by omega⟩))).elim
  · have p1 := k.le; have p2 := k'.le
    exact (In.not_of_right hp hn' k ⟨le_rfl, by omega⟩
      ((hc p hp (by omega) (by omega)).1 ((h p hp).1 k'))).elim

/-! ### The drawing -/

/-- The vertices have a level, and two of them are adjacent if their levels differ by at most
one. -/
abbrev Vert := ℕ × Fin 3

def Gr : SimpleGraph Vert where
  Adj a b := a ≠ b ∧ a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem near {a b : Vert} (h : a.1 ≤ b.1 + 1) (h' : b.1 ≤ a.1 + 1) : Near Gr a b := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr ⟨e, h, h'⟩

variable (L)

/-- The number of chords. The chord `n` of the curve `(0, j)` has the number `3 (n - 1) + j`. -/
def Q : ℕ := 3 * (2 ^ L - 1)

/-- The chord to which a hit belongs. The chord with number `r` has the hits `Q - 1 - r` and
`Q + r`. -/
def rk (u : ℕ) : ℕ := if u < Q L then Q L - 1 - u else u - Q L

def nd (u : ℕ) : ℕ := rk L u / 3 + 1

def cu (u : ℕ) : Vert := (0, ⟨rk L u % 3, Nat.mod_lt _ (by norm_num)⟩)

def place (u : ℕ) : ℕ := if u < Q L then 4 * ea L (nd L u) else 4 * eb L (nd L u)

def ch (r : ℕ) : ℕ × ℕ := (Q L - 1 - r, Q L + r)

open Classical in
/-- The node whose chord has an end at the place `s`. -/
noncomputable def nodeAt (s : ℕ) : ℕ :=
  if h : ∃ n, (1 ≤ n ∧ n < 2 ^ L) ∧ (s = 4 * ea L n ∨ s = 4 * eb L n) then h.choose else 0

/-- The drawing without the classes. -/
noncomputable def pre : Drawing Vert (Multiplicative ℤ) where
  N := 2 * Q L
  own := cu L
  pl := place L
  up u := u < Q L
  H _ s := Multiplicative.ofAdd (nodeAt L s : ℤ)
  Cr _ _ _ _ := False
  cls _ _ _ := none

open Classical in
/-- The level of the curve through `z`: one more than the depth of the last chord on its
boundary. -/
noncomputable def lev (v : Vert) (C : Finset (ℕ × ℕ)) (z : ℕ) : ℕ :=
  (Finset.range (Q L)).sup fun r =>
    if (pre L).Cap C v z (ch L r) then Nat.log 2 (r / 3 + 1) + 1 else 0

noncomputable def dr : Drawing Vert (Multiplicative ℤ) :=
  { pre L with cls := fun v C z => some (if lev L v C z = 0 then v else (lev L v C z, 0)) }

/-- The guide. -/
def gu : Vert := (L + 1, 0)

def mem : Finset Vert := {gu L, (0, 0), (0, 1), (0, 2)}

variable {L}

theorem lt_pow {r : ℕ} (h : r < Q L) : r / 3 + 1 < 2 ^ L := by
  have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  unfold Q at h; omega

theorem nodeAt_end {n s : ℕ} (hn : 1 ≤ n) (hn' : n < 2 ^ L)
    (h : s = 4 * ea L n ∨ s = 4 * eb L n) : nodeAt L s = n := by
  have ex : ∃ n, (1 ≤ n ∧ n < 2 ^ L) ∧ (s = 4 * ea L n ∨ s = 4 * eb L n) := ⟨n, ⟨hn, hn'⟩, h⟩
  unfold nodeAt
  rw [dite_eq_left ex]
  by_contra e
  have k := ex.choose_spec
  have := ends_ne k.1.1 hn k.1.2 hn' e
  omega

theorem rk_lt {u : ℕ} (h : u < 2 * Q L) : rk L u < Q L := by
  unfold rk; split_ifs <;> omega

theorem nd_lt {u : ℕ} (h : u < 2 * Q L) : nd L u < 2 ^ L := lt_pow (rk_lt h)

theorem nodeAt_place {u : ℕ} (h : u < 2 * Q L) : nodeAt L (place L u) = nd L u := by
  refine nodeAt_end (by unfold nd; omega) (nd_lt h) ?_
  unfold place; split_ifs <;> simp

/-- A hit is known from its curve, its node and its side of the middle of the guide. -/
theorem rk_eq {u u' : ℕ} (h : cu L u = cu L u') (h' : nd L u = nd L u') : rk L u = rk L u' := by
  have := congrArg (fun a : Vert => (a.2 : ℕ)) h
  simp only [cu] at this
  unfold nd at h'; omega

theorem side_eq {u u' : ℕ} (h : rk L u = rk L u') (hu : u < 2 * Q L) :
    u = u' ∨ u + u' = 2 * Q L - 1 := by
  unfold rk at h; split_ifs at h <;> omega

/-- The other end of the chord. -/
theorem mirror {u : ℕ} (hu : u < 2 * Q L) :
    rk L (2 * Q L - 1 - u) = rk L u ∧ cu L (2 * Q L - 1 - u) = cu L u ∧
      nd L (2 * Q L - 1 - u) = nd L u := by
  have : rk L (2 * Q L - 1 - u) = rk L u := by unfold rk; split_ifs <;> omega
  exact ⟨this, by unfold cu; simp only [this], by unfold nd; rw [this]⟩

theorem chord_form {v : Vert} {C : Finset (ℕ × ℕ)} (h : (dr L).Ok C v) {c : ℕ × ℕ} (hc : c ∈ C)
    (e : cu L c.1 = v) : c.1 < c.2 ∧ c.2 < 2 * Q L ∧ c.1 + c.2 = 2 * Q L - 1 ∧
      rk L c.2 = rk L c.1 ∧ cu L c.2 = v ∧ c = ch L (rk L c.1) := by
  obtain ⟨h1, ⟨h2, -⟩, ⟨h3, h4⟩, h5⟩ := h.chord c hc e
  have h2 : c.1 < 2 * Q L := h2
  have h3 : c.2 < 2 * Q L := h3
  have h4 : cu L c.2 = v := h4
  have h5 : nodeAt L (place L c.1) = nodeAt L (place L c.2) := by
    exact_mod_cast (Multiplicative.ofAdd.injective h5)
  rw [nodeAt_place h2, nodeAt_place h3] at h5
  have k := rk_eq (e.trans h4.symm) h5
  have s := (side_eq k h2).resolve_left h1.ne
  refine ⟨h1, h3, s, k.symm, h4, Prod.ext ?_ ?_⟩ <;>
    · simp only [ch]; unfold rk; split_ifs <;> omega

/-- Two chords never alternate on the guide. -/
theorem not_link {v w : Vert} {C : Finset (ℕ × ℕ)} (h : (dr L).Ok C v) (h' : (dr L).Ok C w)
    {c c' : ℕ × ℕ} (hc : c ∈ C) (e : cu L c.1 = v) (hc' : c' ∈ C) (e' : cu L c'.1 = w) :
    ¬ Link c c' := by
  have a := chord_form h hc e
  have b := chord_form h' hc' e'
  simp only [Link, Und]; omega

theorem ins_iff {r z : ℕ} (hr : r < Q L) : (dr L).Ins (ch L r) z ↔ In L (r / 3 + 1) z := by
  have l := ea_lt_eb (L := L) (n := r / 3 + 1) (by omega) (lt_pow hr)
  have h1 : place L (Q L - 1 - r) = 4 * ea L (r / 3 + 1) := by
    unfold place nd rk
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show Q L - 1 - (Q L - 1 - r) = r by omega]
  have h2 : place L (Q L + r) = 4 * eb L (r / 3 + 1) := by
    unfold place nd rk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show Q L + r - Q L = r by omega]
  change (place L (Q L - 1 - r) < z ∧ z < place L (Q L + r)) ∨
    (place L (Q L + r) < z ∧ z < place L (Q L - 1 - r)) ↔ _
  rw [h1, h2]; unfold In; omega

theorem place_cases (u : ℕ) :
    place L u = 4 * ea L (nd L u) ∨ place L u = 4 * eb L (nd L u) := by
  unfold place; split_ifs <;> simp

/-- The two ends of a chord are not separated by another chord. -/
theorem ends_same {v : Vert} {C : Finset (ℕ × ℕ)} (h : (dr L).Ok C v) {u u' : ℕ}
    (hu : u < 2 * Q L) (hn : nd L u' = nd L u) :
    (dr L).Same C v (place L u) (place L u') := by
  intro c hc e
  have a := chord_form h hc e
  have hr : rk L c.1 < Q L := rk_lt (by omega)
  rw [a.2.2.2.2.2, ins_iff hr, ins_iff hr]
  have k := ends_in (L := L) (m := rk L c.1 / 3 + 1) (n := nd L u) (by omega) (by unfold nd; omega)
    (lt_pow hr) (nd_lt hu)
  rcases place_cases (L := L) u with p | p <;> rcases place_cases (L := L) u' with p' | p' <;>
    rw [p, p', hn]
  · exact k
  · exact k.symm

/-- If a hit is not used, the other end of its chord is not used. -/
theorem surv_mirror {v : Vert} {C : Finset (ℕ × ℕ)} (h : (dr L).Ok C v) {u : ℕ}
    (hu : u < 2 * Q L) (hv : cu L u = v) (hs : (dr L).Surv C u) :
    (dr L).Surv C (2 * Q L - 1 - u) := by
  intro c hc e
  have e : cu L c.1 = v := (show cu L c.1 = cu L (2 * Q L - 1 - u) from e).trans
    ((mirror hu).2.1.trans hv)
  have a := chord_form h hc e
  have b := hs c hc (e.trans hv.symm)
  constructor <;> intro k <;> omega

/-- Both ends of a chord, if one of them is not used. -/
theorem partner {v : Vert} {C : Finset (ℕ × ℕ)} (h : (dr L).Ok C v) {u : ℕ}
    (hu : (dr L).Hit v u) (hs : (dr L).Surv C u) :
    2 * Q L - 1 - u ≠ u ∧ (dr L).Hit v (2 * Q L - 1 - u) ∧ (dr L).Surv C (2 * Q L - 1 - u) ∧
      (dr L).Same C v ((dr L).pl u) ((dr L).pl (2 * Q L - 1 - u)) ∧
      (dr L).H v ((dr L).pl u) = (dr L).H v ((dr L).pl (2 * Q L - 1 - u)) := by
  have h1 : u < 2 * Q L := hu.1
  have h2 : cu L u = v := hu.2
  have m := mirror h1
  refine ⟨by omega, ⟨show _ < 2 * Q L by omega, m.2.1.trans h2⟩, surv_mirror h h1 h2 hs,
    ends_same h h1 m.2.2, ?_⟩
  change Multiplicative.ofAdd (nodeAt L (place L u) : ℤ) =
    Multiplicative.ofAdd (nodeAt L (place L (2 * Q L - 1 - u)) : ℤ)
  rw [nodeAt_place h1, nodeAt_place (by omega), m.2.2]

/-- Two hits of one curve with one label are the ends of a chord. -/
theorem mates {v : Vert} {p q : ℕ} (hp : (dr L).Hit v p) (hq : (dr L).Hit v q) (n : p ≠ q)
    (e : (dr L).H v ((dr L).pl p) = (dr L).H v ((dr L).pl q)) : p + q = 2 * Q L - 1 := by
  have h1 : p < 2 * Q L := hp.1
  have h2 : q < 2 * Q L := hq.1
  have e : nodeAt L (place L p) = nodeAt L (place L q) := by
    exact_mod_cast (Multiplicative.ofAdd.injective e)
  rw [nodeAt_place h1, nodeAt_place h2] at e
  exact (side_eq (rk_eq (hp.2.trans hq.2.symm) e) h1).resolve_left n

/-! ### Which cuts are made -/

/-- The hit `u` of the curve `(0, j)` at the left end of the chord `n`. -/
theorem hit_ch (j : Fin 3) {n : ℕ} (hn : 1 ≤ n) (hn' : n < 2 ^ L) :
    3 * (n - 1) + j < Q L ∧ rk L (ch L (3 * (n - 1) + j)).1 = 3 * (n - 1) + j ∧
      cu L (ch L (3 * (n - 1) + j)).1 = (0, j) := by
  have hj := j.2
  have h1 : 3 * (n - 1) + (j : ℕ) < Q L := by unfold Q; omega
  have h2 : rk L (ch L (3 * (n - 1) + j)).1 = 3 * (n - 1) + j := by
    simp only [ch]; unfold rk; split_ifs <;> omega
  refine ⟨h1, h2, ?_⟩
  unfold cu; rw [Prod.mk.injEq]
  exact ⟨rfl, Fin.ext (by simp only [h2]; omega)⟩

/-- The cuts of one curve are made at the nodes `1, …, t`. -/
theorem segment {C : Finset (ℕ × ℕ)} (j : Fin 3) (h : (dr L).Ok C (0, j)) :
    ∃ t < 2 ^ L, ∀ n, 1 ≤ n → n < 2 ^ L → (ch L (3 * (n - 1) + j) ∈ C ↔ n ≤ t) := by
  classical
  let P : ℕ → Prop := fun n => 1 ≤ n ∧ n < 2 ^ L ∧ ch L (3 * (n - 1) + j) ∈ C
  have p1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  by_cases ex : ∃ n, P n
  swap
  · push Not at ex
    exact ⟨0, by omega, fun n h1 h2 => iff_of_false (fun k => ex n ⟨h1, h2, k⟩) (by omega)⟩
  obtain ⟨n₀, hn₀⟩ := ex
  let t := Nat.findGreatest P (2 ^ L)
  have ht : P t := Nat.findGreatest_spec (m := n₀) hn₀.2.1.le hn₀
  refine ⟨t, ht.2.1, fun n h1 h2 => ⟨fun k => Nat.le_findGreatest h2.le ⟨h1, h2, k⟩, fun k => ?_⟩⟩
  rcases k.eq_or_lt with rfl | k
  · exact ht.2.2
  have a := hit_ch (L := L) j h1 h2
  have b := hit_ch (L := L) j ht.1 ht.2.1
  have hj := j.2
  have ns := h.clear _ ht.2.2 (ch L (3 * (n - 1) + j)).1 b.2.2
    ⟨show _ < 2 * Q L by simp only [ch]; omega, a.2.2⟩ (by simp only [Und, ch]; omega)
  unfold Drawing.Surv at ns
  push Not at ns
  obtain ⟨c, hc, e, k'⟩ := ns
  have f := chord_form h hc ((show cu L c.1 = _ from e).trans a.2.2)
  have : rk L c.1 = 3 * (n - 1) + j := by
    by_cases m : (ch L (3 * (n - 1) + j)).1 = c.1
    · rw [← m]; exact a.2.1
    · rw [← f.2.2.2.1, ← k' m]; exact a.2.1
  rw [← this, ← f.2.2.2.2.2]; exact hc

/-- The place `z` of the curve `(0, j)` has the level of a node `s` just after the nodes that are
cut, and the chord of `s`, if there is one, is in the same region. -/
theorem level {C : Finset (ℕ × ℕ)} (j : Fin 3) (h : (dr L).Ok C (0, j)) {t : ℕ} (_ht : t < 2 ^ L)
    (hC : ∀ n, 1 ≤ n → n < 2 ^ L → (ch L (3 * (n - 1) + j) ∈ C ↔ n ≤ t)) (z : ℕ) :
    ∃ s, t < s ∧ s / 2 ≤ t ∧ lev L (0, j) C z = Nat.log 2 s ∧
      (s < 2 ^ L → (dr L).Same C (0, j) z (place L (ch L (3 * (s - 1) + j)).1)) ∧
      (2 ≤ s → (dr L).Cap C (0, j) z (ch L (3 * (s / 2 - 1) + j))) := by
  classical
  obtain ⟨s, h1, h2, h3⟩ := exists_at L z t
  have hj := j.2
  -- the cuts of this curve
  have own : ∀ c ∈ C, cu L c.1 = (0, j) → ∃ n, 1 ≤ n ∧ n ≤ t ∧ c = ch L (3 * (n - 1) + j) := by
    intro c hc e
    have f := chord_form h hc e
    have r := rk_lt (L := L) (u := c.1) (by omega)
    have e' := congrArg (fun a : Vert => (a.2 : ℕ)) e
    simp only [cu] at e'
    have e2 : rk L c.1 = 3 * (rk L c.1 / 3 + 1 - 1) + j := by omega
    have e3 : c = ch L (3 * (rk L c.1 / 3 + 1 - 1) + j) := by rw [← e2]; exact f.2.2.2.2.2
    exact ⟨rk L c.1 / 3 + 1, by omega,
      (hC _ (by omega) (lt_pow r)).1 (e3 ▸ hc), e3⟩
  have ins : ∀ n, 1 ≤ n → n < 2 ^ L → ∀ y, (dr L).Ins (ch L (3 * (n - 1) + j)) y ↔ In L n y := by
    intro n n1 n2 y
    rw [ins_iff (hit_ch j n1 n2).1, show (3 * (n - 1) + (j : ℕ)) / 3 + 1 = n by omega]
  have pla : ∀ n, 1 ≤ n → n < 2 ^ L → place L (ch L (3 * (n - 1) + j)).1 = 4 * ea L n := by
    intro n n1 n2
    have a := hit_ch (L := L) j n1 n2
    unfold place nd
    rw [ite_eq_left (by simp only [ch]; omega), a.2.1,
      show (3 * (n - 1) + (j : ℕ)) / 3 + 1 = n by omega]
  have capp : 2 ≤ s → (dr L).Cap C (0, j) z (ch L (3 * (s / 2 - 1) + j)) := by
    intro s2
    refine ⟨(hC _ (by omega) (by omega)).2 h2, (hit_ch j (by omega) (by omega)).2.2, ?_⟩
    intro c hc e n
    obtain ⟨m, m1, m2, rfl⟩ := own c hc e
    rw [ins m m1 (by omega), ins m m1 (by omega)]
    change _ ↔ In L m (place L _)
    rw [pla _ (by omega) (by omega)]
    exact h3.parent s2 (by omega) m1 (by omega) (by omega) fun k => n (by rw [k])
  refine ⟨s, h1, h2, ?_, fun k c hc e => ?_, capp⟩
  · apply le_antisymm
    · unfold lev
      refine Finset.sup_le fun r hr => ?_
      have hr := Finset.mem_range.1 hr
      split_ifs with c
      swap
      · omega
      obtain ⟨n, n1, n2, e⟩ := own _ c.1 c.2.1
      have e : r = 3 * (n - 1) + j := by have := congrArg Prod.snd e; simp only [ch] at this; omega
      subst e
      rw [show (3 * (n - 1) + (j : ℕ)) / 3 + 1 = n by omega]
      have : n ≤ s / 2 := by
        refine h3.cap_le n1 (by omega) (by omega) fun m m1 m2 m4 => ?_
        have m3 : m < 2 ^ L := by omega
        have := c.2.2 _ ((hC m m1 m3).2 (by omega)) (hit_ch j m1 m3).2.2 fun k => m4 (by
          have := congrArg Prod.snd k; simp only [ch] at this; omega)
        change (dr L).Ins _ _ ↔ (dr L).Ins _ (place L _) at this
        rwa [ins m m1 m3, ins m m1 m3, pla n n1 (by omega)] at this
      calc Nat.log 2 n + 1 ≤ Nat.log 2 (s / 2) + 1 := by gcongr
        _ = Nat.log 2 s := by
          rw [Nat.log_div_base]
          have : 0 < Nat.log 2 s := Nat.log_pos (by norm_num) (by omega)
          omega
    · by_cases s2 : 2 ≤ s
      swap
      · rw [show s = 1 by omega]; simp
      have a := hit_ch (L := L) j (n := s / 2) (by omega) (by omega)
      have := Finset.le_sup (f := fun r => if (pre L).Cap C (0, j) z (ch L r) then
        Nat.log 2 (r / 3 + 1) + 1 else 0) (Finset.mem_range.2 a.1)
      rw [ite_eq_left (show (pre L).Cap C (0, j) z _ from capp s2),
        show (3 * (s / 2 - 1) + (j : ℕ)) / 3 + 1 = s / 2 by omega,
        Nat.log_div_base] at this
      have : 0 < Nat.log 2 s := Nat.log_pos (by norm_num) (by omega)
      unfold lev; omega
  · obtain ⟨m, m1, m2, rfl⟩ := own c hc e
    rw [ins m m1 (by omega), ins m m1 (by omega), pla s (by omega) k]
    exact h3.same m1 (by omega) k

theorem log_step {s t : ℕ} (h1 : t < s) (h2 : s / 2 ≤ t) :
    Nat.log 2 (t + 1) ≤ Nat.log 2 s ∧ Nat.log 2 s ≤ Nat.log 2 t + 1 := by
  refine ⟨Nat.log_mono_right h1, ?_⟩
  have := Nat.log_div_base 2 s
  have := Nat.log_mono_right (b := 2) h2
  omega

/-- The levels after the cuts at `1, …, t`. -/
theorem lev_bounds {C : Finset (ℕ × ℕ)} (j : Fin 3) (h : (dr L).Ok C (0, j)) {t : ℕ}
    (ht : t < 2 ^ L)
    (hC : ∀ n, 1 ≤ n → n < 2 ^ L → (ch L (3 * (n - 1) + j) ∈ C ↔ n ≤ t)) (z : ℕ) :
    (t = 0 ∧ lev L (0, j) C z = 0) ∨
      (1 ≤ t ∧ Nat.log 2 (t + 1) ≤ lev L (0, j) C z ∧ lev L (0, j) C z ≤ Nat.log 2 t + 1) := by
  obtain ⟨s, h1, h2, h3, -⟩ := level j h ht hC z
  rw [h3]
  rcases Nat.eq_zero_or_pos t with rfl | k
  · left; rw [show s = 1 by omega]; simp
  · right; exact ⟨k, log_step h1 h2⟩

theorem cls_level {v a : Vert} {C : Finset (ℕ × ℕ)} {z : ℕ} (h : (dr L).cls v C z = some a)
    (hv : v.1 = 0) : a.1 = lev L v C z := by
  have := Option.some.inj h
  subst this
  split_ifs with k
  · rw [hv, k]
  · rfl

/-- A curve that does not meet the guide has no caps. -/
theorem no_cap {v : Vert} {C : Finset (ℕ × ℕ)} (h : ∀ c ∈ C, cu L c.1 ≠ v) (z : ℕ) :
    lev L v C z = 0 := by
  classical
  unfold lev
  refine Nat.le_zero.1 (Finset.sup_le fun r _ => ?_)
  rw [ite_eq_right fun k => h _ k.1 k.2.1]

theorem cls_other {v a : Vert} {C : Finset (ℕ × ℕ)} {z : ℕ} (h : (dr L).cls v C z = some a)
    (hv : v.1 ≠ 0) : a = v := by
  have k := Option.some.inj h
  rw [no_cap fun c _ e => hv (by rw [← e]; rfl)] at k
  simpa using k.symm

theorem no_mid {C : Finset (ℕ × ℕ)} {v w : Vert} {z z' : ℕ} (hv : (dr L).Ok C v)
    (hw : (dr L).Ok C w) {q} : ¬ (dr L).IsX C v z w z' q := by
  rcases q with q | q
  · exact fun h => h.1
  · exact fun h => not_link hv hw h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1

/-- One of two disjoint curves is at most one level above the other. -/
theorem disj_aux {C : Finset (ℕ × ℕ)} (j j' : Fin 3) (h : (dr L).Ok C (0, j))
    (h' : (dr L).Ok C (0, j')) {z z' : ℕ} (D : (dr L).Dj C (0, j) z (0, j') z') :
    lev L (0, j') C z' ≤ lev L (0, j) C z + 1 := by
  obtain ⟨t, ht, hC⟩ := segment j h
  obtain ⟨t', ht', hC'⟩ := segment j' h'
  obtain ⟨s, h1, h2, h3, h4, -⟩ := level j h ht hC z
  obtain ⟨s', h1', h2', h3', -, h5'⟩ := level j' h' ht' hC' z'
  rw [h3, h3']
  by_cases s2 : 2 ≤ s'
  swap
  · rw [show s' = 1 by omega]; simp
  have goal : s' / 2 ≤ s := by
    by_contra k
    have hs : s < 2 ^ L := by omega
    have a := hit_ch (L := L) j (n := s) (by omega) hs
    have b := hit_ch (L := L) j' (n := s' / 2) (by omega) (by omega)
    have hj := j.2
    have hj' := j'.2
    refine D.right _ (ch L (3 * (s - 1) + j)).1 (h5' s2)
      ⟨show _ < 2 * Q L by simp only [ch]; omega, a.2.2⟩ ?_ (h4 hs)
      (by simp only [Und, ch]; omega)
    intro c hc e
    have f := chord_form h hc ((show cu L c.1 = _ from e).trans a.2.2)
    constructor <;> intro m
    · have : c = ch L (3 * (s - 1) + j) := by
        rw [f.2.2.2.2.2, ← m, a.2.1]
      have := (hC s (by omega) hs).1 (this ▸ hc)
      omega
    · have : c = ch L (3 * (s - 1) + j) := by
        rw [f.2.2.2.2.2, ← f.2.2.2.1, ← m, a.2.1]
      have := (hC s (by omega) hs).1 (this ▸ hc)
      omega
  have e := Nat.log_div_base 2 s'
  have := Nat.log_mono_right (b := 2) goal
  omega

/-- The record satisfies the 23 conditions. -/
theorem picture (hL : 1 ≤ L) : Picture Gr (gu L) (mem L) (dr L) := by
  classical
  have two : ∀ v ∈ mem L, v ≠ gu L → ∃ j : Fin 3, v = (0, j) := by
    intro v hv n
    simp only [mem, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (n rfl).elim
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  exact
    { own_mem := fun u _ => by
        have : ∀ j : Fin 3, ((0, j) : Vert) ∈ mem L := fun j => by
          fin_cases j <;> simp [mem]
        exact this _
      guide_free := fun u _ e => by have := congrArg Prod.fst e; simp [dr, pre, cu, gu] at this
      pl_inj := fun u u' hu hu' o e => by
        have hu : u < 2 * Q L := hu
        have hu' : u' < 2 * Q L := hu'
        have e : place L u = place L u' := e
        have n := congrArg (nodeAt L) e
        rw [nodeAt_place hu, nodeAt_place hu'] at n
        rcases side_eq (rk_eq o n) hu with k | k
        · exact k
        have l := ea_lt_eb (L := L) (n := nd L u) (by unfold nd; omega) (nd_lt hu)
        unfold place at e; rw [← n] at e
        split_ifs at e <;> omega
      pl_mod := fun u hu => by
        have hu : u < 2 * Q L := hu
        have l := ea_lt_eb (L := L) (n := nd L u) (by unfold nd; omega) (nd_lt hu)
        have : 0 < ea L (nd L u) := by unfold ea; omega
        rcases place_cases (L := L) u with k | k <;>
          · change place L u % 4 = 0 ∧ 0 < place L u
            omega
      cr_mod := fun _ _ _ _ h => h.elim
      cr_symm := fun _ _ _ _ h => h
      cr_inj := fun _ _ _ _ _ _ h => h.elim
      cr_adj := fun _ _ _ _ _ h => h
      guide_adj := fun u _ h => by have := h.2.1; simp [dr, pre, cu, gu] at this; omega
      congr := fun v C C' z z' _ _ _ _ h _ => by
        have : lev L v C z = lev L v C' z' := by
          unfold lev
          refine Finset.sup_congr rfl fun r _ => ?_
          have : (pre L).Cap C v z (ch L r) ↔ (pre L).Cap C' v z' (ch L r) := h (ch L r)
          simp only [this]
        change some _ = some _
        rw [this]
      whole := fun v _ C z h => by
        change some _ = some _
        rw [no_cap h, ite_eq_left rfl]
      leaf := fun _ _ _ _ _ _ _ h => by cases h
      cut := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h
      system := fun v C z z' a b h _ _ ha hb => by
        rcases Nat.eq_zero_or_pos v.1 with k | k
        · obtain ⟨_, j⟩ := v
          obtain rfl : _ = 0 := k
          obtain ⟨t, ht, hC⟩ := segment j h
          have a1 := cls_level ha rfl
          have b1 := cls_level hb rfl
          have : Nat.log 2 t ≤ Nat.log 2 (t + 1) := Nat.log_mono_right (by omega)
          rcases lev_bounds j h ht hC z with m | m <;>
            rcases lev_bounds j h ht hC z' with m' | m' <;>
            exact near (by omega) (by omega)
        · rw [cls_other ha k.ne', cls_other hb k.ne']; exact Or.inl rfl
      parent := fun v C c z z' a b o h h' _ _ ha hb => by
        have o : cu L c.1 = v := o
        obtain ⟨_, j⟩ := v
        obtain rfl : 0 = _ := congrArg Prod.fst o
        obtain ⟨t, ht, hC⟩ := segment j h
        obtain ⟨t', ht', hC'⟩ := segment j h'
        have a1 := cls_level ha rfl
        have b1 := cls_level hb rfl
        have hj := j.2
        have le : t ≤ t' := by
          rcases Nat.eq_zero_or_pos t with k | k
          · omega
          · exact (hC' t k ht).1 (Finset.mem_insert_of_mem ((hC t k ht).2 le_rfl))
        have le' : t' ≤ t + 1 := by
          by_contra k
          have e1 : ch L (3 * (t + 1 - 1) + j) = c := by
            refine (Finset.mem_insert.1 ((hC' (t + 1) (by omega) (by omega)).2 (by omega))
              ).resolve_right fun m => ?_
            have := (hC (t + 1) (by omega) (by omega)).1 m; omega
          have e2 : ch L (3 * (t + 2 - 1) + j) = c := by
            refine (Finset.mem_insert.1 ((hC' (t + 2) (by omega) (by omega)).2 (by omega))
              ).resolve_right fun m => ?_
            have := (hC (t + 2) (by omega) (by omega)).1 m; omega
          have := congrArg Prod.snd (e1.trans e2.symm)
          simp only [ch] at this; omega
        have m1 := Nat.log_mono_right (b := 2) (show t ≤ t' + 1 by omega)
        have m2 := Nat.log_mono_right (b := 2) (show t' ≤ t + 1 by omega)
        rcases lev_bounds j h ht hC z with m | m <;>
          rcases lev_bounds j h' ht' hC' z' with m' | m'
        · exact near (by omega) (by omega)
        · obtain rfl : t' = 1 := by omega
          simp at m'
          exact near (by omega) (by omega)
        · omega
        · exact near (by omega) (by omega)
      disjoint := fun v hv w hw C z z' a b vx wx vw h h' _ _ D ha hb => by
        obtain ⟨j, rfl⟩ := two v hv vx
        obtain ⟨j', rfl⟩ := two w hw wx
        have a1 := cls_level ha rfl
        have b1 := cls_level hb rfl
        have D' : (dr L).Dj C (0, j') z' (0, j) z :=
          { arcs := fun _ _ k => k.elim
            left := D.right
            right := D.left
            caps := fun c c' hc hc' k => (not_link h' h hc.1 hc.2.1 hc'.1 hc'.2.1 k).elim }
        have := disj_aux j j' h h' D
        have := disj_aux j' j h' h D'
        exact near (by omega) (by omega)
      off := fun v hv C z a h _ f ha => by
        by_cases vx : v = gu L
        · subst vx
          rw [cls_other ha (by simp [gu])]; exact Or.inl rfl
        obtain ⟨j, rfl⟩ := two v hv vx
        obtain ⟨t, ht, hC⟩ := segment j h
        obtain ⟨s, h1, h2, h3, h4, -⟩ := level j h ht hC z
        have a1 := cls_level ha rfl
        have hj := j.2
        have big : 2 ^ L ≤ s := by
          by_contra k
          have hs : s < 2 ^ L := by omega
          have a := hit_ch (L := L) j (n := s) (by omega) hs
          refine f (ch L (3 * (s - 1) + j)).1
            ⟨show _ < 2 * Q L by simp only [ch]; omega, a.2.2⟩ ?_ (h4 hs)
          intro c hc e
          have f := chord_form h hc ((show cu L c.1 = _ from e).trans a.2.2)
          constructor <;> intro m
          · have : c = ch L (3 * (s - 1) + j) := by rw [f.2.2.2.2.2, ← m, a.2.1]
            have := (hC s (by omega) hs).1 (this ▸ hc)
            omega
          · have : c = ch L (3 * (s - 1) + j) := by
              rw [f.2.2.2.2.2, ← f.2.2.2.1, ← m, a.2.1]
            have := (hC s (by omega) hs).1 (this ▸ hc)
            omega
        have g1 : L ≤ Nat.log 2 s := by
          rw [← Nat.log_pow (b := 2) (by norm_num) L]; exact Nat.log_mono_right big
        have g2 : Nat.log 2 s < L + 1 := by
          refine Nat.log_lt_of_lt_pow (by omega) ?_
          rw [pow_succ]; omega
        have : (gu L).1 = L + 1 := rfl
        exact near (by omega) (by omega)
      guide_pair := fun v C u h hu hs => ⟨_, partner h hu hs⟩
      guide_between := fun v w C p q u _ h' hp hq hu _ _ su _ e pu uq _ => by
        have m := mates hp hq (by omega) e
        have k := partner h' hu su
        exact ⟨_, k.1, by omega, by omega, k.2⟩
      cross_pair := fun _ _ _ _ _ _ _ h h' _ _ _ _ q => (no_mid h h' q).elim
      arc_between := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => c.elim
      dehn := fun _ _ _ _ _ _ _ c => c.elim
      disk := fun _ _ _ _ _ h => by cases h }

/-! ### All cuts -/

/-- The cuts at the first `n` chords. -/
def cuts (L n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).image (ch L)

/-- The cuts are made in the order of the numbers of the chords. -/
theorem hist : ∀ n ≤ Q L, Hist (dr L) (cuts L n) := by
  intro n
  induction n with
  | zero => intro _; exact Hist.nil
  | succ n ih =>
    intro hn
    have H := ih (by omega)
    have e : cuts L (n + 1) = insert (ch L n) (cuts L n) := by
      unfold cuts; rw [Finset.range_add_one, Finset.image_insert]
    rw [e]
    have rk1 : rk L (Q L - 1 - n) = n := by unfold rk; split_ifs <;> omega
    have rk2 : rk L (Q L + n) = n := by unfold rk; split_ifs <;> omega
    have ok : ∀ v, (dr L).Ok (cuts L n) v := by
      by_cases L1 : 1 ≤ L
      · exact (H.inv (picture L1)).ok
      · have : Q L = 0 := by unfold Q; rw [show L = 0 by omega]; rfl
        omega
    have su : ∀ u, u < 2 * Q L → rk L u = n → (dr L).Surv (cuts L n) u := by
      intro u hu hr c hc _
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
      have := Finset.mem_range.1 hm
      unfold rk at hr
      simp only [ch]; split_ifs at hr <;> omega
    have cu2 : cu L (Q L + n) = cu L (Q L - 1 - n) := by unfold cu; simp only [rk1, rk2]
    have nd2 : nd L (Q L + n) = nd L (Q L - 1 - n) := by unfold nd; rw [rk1, rk2]
    refine Hist.cut H ⟨⟨by simp only [ch]; omega, ⟨show _ < 2 * Q L by simp only [ch]; omega, rfl⟩,
      ⟨show _ < 2 * Q L by simp only [ch]; omega, cu2⟩, su _ (by simp only [ch]; omega) rk1,
      su _ (by simp only [ch]; omega) rk2, ends_same (ok _) (by simp only [ch]; omega) nd2, ?_⟩, ?_⟩
    · change Multiplicative.ofAdd (nodeAt L (place L (Q L - 1 - n)) : ℤ) =
        Multiplicative.ofAdd (nodeAt L (place L (Q L + n)) : ℤ)
      rw [nodeAt_place (by omega), nodeAt_place (by omega), nd2]
    · intro v p q r h1 h2
      have m := mates r.hitp r.hitq r.lt.ne r.lift
      have lt := r.lt
      simp only [ch] at h1 h2 ⊢
      have hp : p < 2 * Q L := r.hitp.1
      -- an earlier chord is used
      by_contra k
      have r1 : rk L p < n := by unfold rk; split_ifs <;> omega
      have := r.survp (ch L (rk L p)) (Finset.mem_image.2 ⟨_, Finset.mem_range.2 r1, rfl⟩) (by
        change cu L _ = cu L p
        have : rk L (ch L (rk L p)).1 = rk L p := by
          simp only [ch]; unfold rk; split_ifs <;> omega
        unfold cu; simp only [this])
      apply this.1
      simp only [ch]; unfold rk; split_ifs <;> omega

theorem connected : Gr.Connected := by
  have step : ∀ n (j : Fin 3), Gr.Reachable (n, j) (0, 0) := by
    intro n
    induction n with
    | zero =>
      intro j
      by_cases e : ((0, j) : Vert) = (0, 0)
      · rw [e]
      · exact SimpleGraph.Adj.reachable ⟨e, by simp, by simp⟩
    | succ n ih =>
      intro j
      have : Gr.Adj (n + 1, j) (n, 0) := ⟨by simp, le_rfl, by simp only; omega⟩
      exact this.reachable.trans (ih 0)
  exact (SimpleGraph.connected_iff _).2
    ⟨fun a b => (step a.1 a.2).trans (step b.1 b.2).symm, ⟨(0, 0)⟩⟩

theorem level_le_dist (a b : Vert) : b.1 ≤ a.1 + Gr.dist a b := by
  obtain ⟨w, hw⟩ := connected.exists_walk_length_eq_dist a b
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | cons h w ih => have := h.2.2; simp only [SimpleGraph.Walk.length_cons]; omega

/-- **The hypotheses of Proposition 8 can be met**, for any distance `L ≥ 1` in place of ten. The
guide `x` is a member, all cuts have been made, and the curve of the member `M` through the place
`1` is at distance at least `L` from `M`. -/
theorem moved (hL : 1 ≤ L) :
    gu L ∈ mem L ∧ Picture Gr (gu L) (mem L) (dr L) ∧ Gr.Connected ∧
      ((0, 0) : Vert) ∈ mem L ∧ ((0, 1) : Vert) ∈ mem L ∧ ((0, 2) : Vert) ∈ mem L ∧
      Gr.Adj (0, 2) (0, 0) ∧ Gr.Adj (0, 2) (0, 1) ∧ Hist (dr L) (cuts L (Q L)) ∧
      ∃ m, (dr L).cls (0, 2) (cuts L (Q L)) 1 = some m ∧ L ≤ Gr.dist (0, 2) m := by
  have P := picture hL
  have H := hist (L := L) (Q L) le_rfl
  refine ⟨by simp [mem], P, connected, by simp [mem], by simp [mem], by simp [mem],
    ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, H, _, rfl, ?_⟩
  have h := (H.inv P).ok (0, 2)
  obtain ⟨t, ht, hC⟩ := segment 2 h
  have p : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have full : 2 ^ L - 1 ≤ t := (hC _ (by omega) (by omega)).1
    (Finset.mem_image.2 ⟨_, Finset.mem_range.2 (hit_ch 2 (by omega) (by omega)).1, rfl⟩)
  obtain ⟨s, h1, -, h3, -⟩ := level 2 h ht hC 1
  have g : L ≤ Nat.log 2 s := by
    rw [← Nat.log_pow (b := 2) (by norm_num) L]; exact Nat.log_mono_right (by omega)
  rw [ite_eq_right (by omega)]
  have := level_le_dist (0, 2) (lev L (0, 2) (cuts L (Q L)) 1, 0)
  simp only at this
  omega

/-- The last cut is a cut of the member `M`, and all cuts are in its interval. -/
theorem last (hL : 1 ≤ L) : ∃ a ∈ cuts L (Q L), (dr L).own a.1 = (0, 2) ∧
    inside (cuts L (Q L)) a = cuts L (Q L) := by
  have p : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have a := hit_ch (L := L) 2 (n := 2 ^ L - 1) (by omega) (by omega)
  refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_range.2 a.1, rfl⟩, a.2.2, ?_⟩
  refine Finset.filter_true_of_mem fun c hc => ?_
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
  have := Finset.mem_range.1 hr
  have e : ((2 : Fin 3) : ℕ) = 2 := rfl
  have q : Q L = 3 * (2 ^ L - 1) := rfl
  simp only [ch, e]; omega

/-- **The hypotheses of Lemma 6 can be met**, with the members `E` and `B`. -/
theorem persists (hL : 10 ≤ L) : ∃ a ∈ cuts L (Q L),
    Pair (dr L) (inside (cuts L (Q L)) a) (0, 0) (0, 1) := by
  obtain ⟨h1, P, hG, hE, hB, hM, hME, hMB, H, m, hm, hd⟩ := moved (L := L) (by omega)
  obtain ⟨a, ha, -, e⟩ := last (L := L) (by omega)
  refine ⟨a, ha, ?_⟩
  rw [e]
  exact stage_pair h1 P hG hM hE hB (by simp) hME hMB H (by norm_num) hm (hL.trans hd)

/-- **The hypotheses of Lemma 7 can be met**, for any distance `L ≥ 1` in place of three. -/
theorem leaves (hL : 1 ≤ L) : ∃ a ∈ cuts L (Q L), (dr L).own a.1 = (0, 2) ∧
    (∃ k, (dr L).cls (0, 2) (inside (cuts L (Q L)) a) 1 = some k ∧ L ≤ Gr.edist (0, 2) k) ∧
    (∃ e, Inner (dr L) (inside (cuts L (Q L)) a) (0, 0) e) ∧
    ∃ b, Inner (dr L) (inside (cuts L (Q L)) a) (0, 1) b := by
  obtain ⟨h1, P, hG, hE, hB, hM, hME, hMB, H, m, hm, hd⟩ := moved hL
  obtain ⟨a, ha, o, e⟩ := last hL
  refine ⟨a, ha, o, ?_⟩
  rw [e]
  have p : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have inn : ∀ j : Fin 3, ∃ c, Inner (dr L) (cuts L (Q L)) (0, j) c := fun j => by
    have a := hit_ch (L := L) j (n := 1) le_rfl (by omega)
    obtain ⟨c, hc, -⟩ := exists_inner P ((H.inv P).ok (0, j)) _ _
      (Finset.mem_image.2 ⟨_, Finset.mem_range.2 a.1, rfl⟩) a.2.2 le_rfl
    exact ⟨c, hc⟩
  refine ⟨⟨m, hm, ?_⟩, inn 0, inn 1⟩
  rw [← (connected.preconnected (0, 2) m).coe_dist_eq_edist]
  exact_mod_cast hd

end DiskGraphs.Deep
