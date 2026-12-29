import Balancing

/-!
# Levels with entering vertices (Lemma GL), finite form

The set-up is that of `Balancing.lean`, with two changes. Each claim is on a free pair whose weight
is within `2` of the largest weight of a free pair. This is what "a light end counts 0" gives, since
a light vertex has level at most `0` and so height at most `1`. And the claims may stop as soon as
no free pair weighs more than `2`.

There is no lower bound on the number `s` of claims in a turn, and a turn may lower `D` anywhere.

* `HeavySlack.level_le`: if `n = |V|`, the run has at most `n ^ 2` turns and
  `(2 log (2n) / (ε n)) q ≤ η ^ 3 / 2560`, then `D v ≤ ε n` at every alive `v` after every turn.
-/

namespace HeavySlack

open Finset Balancing Balancing.Position

/-- `Claims l s P Q`: from `P` to `Q` by `s` claims in a row, each on a pair `uv` that is free at that
moment and weighs at least the weight of every free pair minus `2`. If no free pair weighs more than
`2`, the remaining claims may be skipped. -/
inductive Claims {V : Type*} (l : ℝ) : ℕ → Position V → Position V → Prop
  | done (P : Position V) : Claims l 0 P P
  | low (s : ℕ) (P : Position V) (hP : ∀ x y, P.free.Adj x y → P.weight l x y ≤ 2) : Claims l s P P
  | step {s : ℕ} {P Q : Position V} (u v : V) (huv : P.free.Adj u v)
      (heavy : ∀ x y, P.free.Adj x y → P.weight l x y ≤ P.weight l u v + 2)
      (rest : Claims l s (P.claim u v) Q) : Claims l (s + 1) P Q

/-- One turn from `P` to `Q`: Maker's move and a first phase as in `Balancing.lean`, where the ends of
Maker's pair rise by at most `(1 - η) s`, then `s ≤ q` claims. -/
def LevelTurn {V : Type*} (l η : ℝ) (q : ℕ) (P Q : Position V) : Prop :=
  ∃ (a b : V) (s : ℕ) (P' : Position V),
    s ≤ q ∧ FirstPhase ((1 - η) * s) a b P P' ∧ Claims l s P' Q

/-- `T` turns, with `D ≤ 0` at every alive vertex at the start. -/
structure LevelRun {V : Type*} (l η : ℝ) (q T : ℕ) (P : ℕ → Position V) : Prop where
  start : ∀ v, (P 0).Alive v → (P 0).D v ≤ 0
  turn : ∀ t < T, LevelTurn l η q (P t) (P (t + 1))

variable {V : Type*} [Fintype V] {l η : ℝ}

lemma Claims.facts (hl : 0 ≤ l) {s : ℕ} {P Q : Position V} (H : Claims l s P Q) :
    Q.free ≤ P.free ∧ (∀ v, Q.h l v ≤ P.h l v) ∧
    ∀ x y, Q.free.Adj x y →
      Q.total l + s * (1 - Real.exp (-l)) * (Q.weight l x y - 2) ≤ P.total l := by
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  induction H with
  | done P => exact ⟨le_rfl, fun _ => le_rfl, fun x y _ => by simp⟩
  | low s P hP =>
    refine ⟨le_rfl, fun _ => le_rfl, fun x y hxy => ?_⟩
    have := mul_nonneg (mul_nonneg s.cast_nonneg hc) (sub_nonneg.2 (hP x y hxy))
    linarith
  | @step s P Q u v huv heavy rest ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have j1 := i1.trans (P.claim_free_le u v)
    have j2 : ∀ w, Q.h l w ≤ P.h l w := fun w => (i2 w).trans (P.claim_h_le hl u v w)
    refine ⟨j1, j2, fun x y hxy => ?_⟩
    have k1 := i3 x y hxy
    have k2 := P.claim_total hl huv
    have k3 := heavy x y (j1 hxy)
    have k4 : Q.weight l x y ≤ P.weight l x y := add_le_add (j2 x) (j2 y)
    have k6 := mul_le_mul_of_nonneg_left (show Q.weight l x y - 2 ≤ P.weight l u v by linarith) hc
    push_cast
    linarith

/-- The arithmetic behind "a critical turn leaves only light free pairs". -/
lemma critical_numbers {η X M W : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hX0 : 0 ≤ X)
    (hX : X ≤ η / 16) (hW : 0 ≤ W)
    (H : (1 - η / 2) * (1 - X) * M < (1 - η) * (1 + X) * W) :
    M ≤ (1 - 3 * η / 8) * W := by
  have p1 : 0 < (1 - η / 2) * (1 - X) := mul_pos (by linarith) (by linarith)
  have p2 : 1 - 9 * η / 16 ≤ (1 - η / 2) * (1 - X) := by nlinarith
  have p3 : (1 - η) * (1 + X) ≤ 1 - 15 * η / 16 := by nlinarith
  have p4 : 1 - 15 * η / 16 ≤ (1 - 3 * η / 8) * (1 - 9 * η / 16) := by nlinarith
  have p5 : (1 - η) * (1 + X) ≤ (1 - 3 * η / 8) * ((1 - η / 2) * (1 - X)) :=
    p3.trans (p4.trans (mul_le_mul_of_nonneg_left p2 (by linarith)))
  have p6 := mul_le_mul_of_nonneg_right p5 hW
  have p7 : (1 - η / 2) * (1 - X) * M ≤ (1 - η / 2) * (1 - X) * ((1 - 3 * η / 8) * W) := by
    linarith
  exact le_of_mul_le_mul_left p7 p1

/-- The most by which `Φ` can rise in a turn in which Maker's pair weighs at most `24 / η`. -/
noncomputable def small (l η : ℝ) (q : ℕ) : ℝ := 2 * (l * q) * (24 / η)

lemma small_nonneg (hl : 0 < l) (hη0 : 0 < η) (q : ℕ) : 0 ≤ small l η q := by
  unfold small; positivity

/-- `B` is the sum of all falls, `J` the rise if the turn is critical and Maker's pair weighs more than
`24 / η`, else `0`. -/
lemma LevelTurn.facts {q : ℕ} (hl : 0 < l) (hη0 : 0 < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ η / 16) {P Q : Position V} (H : LevelTurn l η q P Q) :
    Q.free ≤ P.free ∧ ∃ (a b : V) (s : ℕ) (J B : ℝ), P.free.Adj a b ∧ 0 ≤ B ∧
      Q.total l ≤ P.total l + small l η q + J - η / 2 * B ∧
      (∀ v, P.h l v - Q.h l v ≤ B) ∧
      (∀ v, Q.h l v ≤ Real.exp (l * s) * P.h l v) ∧
      (∀ x y, Q.free.Adj x y →
        s * (1 - Real.exp (-l)) * (Q.weight l x y - 2) ≤ B) ∧
      (J = 0 ∨ (24 / η < P.weight l a b ∧ J ≤ 2 * (l * q) * P.weight l a b ∧
        ∀ x y, Q.free.Adj x y → Q.weight l x y ≤ (1 - η / 4) * P.weight l a b)) := by
  obtain ⟨a, b, s, P', hs, F, C⟩ := H
  obtain ⟨c1, c2, c3⟩ := C.facts hl.le
  have hsm := small_nonneg hl hη0 q
  have hsR : (s : ℝ) ≤ q := by exact_mod_cast hs
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hη1 : 0 ≤ 1 - η := by linarith
  have hW : 0 ≤ P.weight l a b := add_nonneg (P.h_nonneg a) (P.h_nonneg b)
  have hsmall : small l η q = 2 * (l * q) * (24 / η) := rfl
  set W := P.weight l a b
  set X := l * q with hXdef
  have hlX : l ≤ X := by rw [hXdef]; nlinarith
  have hlsX : l * s ≤ X := mul_le_mul_of_nonneg_left hsR hl.le
  have hls0 : 0 ≤ l * s := by positivity
  set I := ∑ v, max (P'.h l v - P.h l v) 0
  set O := ∑ v, max (P.h l v - P'.h l v) 0
  set R := P'.total l - Q.total l with hR
  have hO : 0 ≤ O := sum_nonneg fun _ _ => le_max_right _ _
  have hR0 : 0 ≤ R := sub_nonneg.2 (sum_le_sum fun v _ => c2 v)
  have hIO : I - O = P'.total l - P.total l := by
    simp only [I, O, total, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases le_total (P'.h l v) (P.h l v) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hI : I ≤ (1 - η) * (l * s) * (1 + X) * W := by
    refine (F.rises hl.le (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hW)
    set y := l * ((1 - η) * s) with hy
    have hy' : y = (1 - η) * (l * s) := by rw [hy]; ring
    have y0 : 0 ≤ y := by positivity
    have yX : y ≤ X := by rw [hy']; nlinarith
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := y)
      (abs_le.2 ⟨by linarith, by linarith⟩))).2
    rw [← hy']
    nlinarith
  have hI2 : I ≤ 2 * X * W := by
    refine hI.trans (mul_le_mul_of_nonneg_right ?_ hW)
    have : (1 - η) * (l * s) ≤ X := by nlinarith
    nlinarith
  have hc : l * (1 - X) ≤ 1 - Real.exp (-l) := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -l)
      (abs_le.2 ⟨by linarith, by linarith⟩))).2
    nlinarith
  have hc0 : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hRM : ∀ x y, Q.free.Adj x y →
      s * (1 - Real.exp (-l)) * (Q.weight l x y - 2) ≤ R := fun x y hxy => by
    linarith [c3 x y hxy]
  refine ⟨c1.trans F.shrink, a, b, s,
    if I ≤ (1 - η / 2) * R ∨ W ≤ 24 / η then 0 else I, O + R,
    F.maker_free, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · rcases h with h | h
      · nlinarith
      · have : I ≤ small l η q := hI2.trans (by
          rw [hsmall]; exact mul_le_mul_of_nonneg_left h (by linarith))
        nlinarith
    · nlinarith
  · intro v
    have h1 : P.h l v - P'.h l v ≤ O := (le_max_left _ 0).trans
      (single_le_sum (f := fun v => max (P.h l v - P'.h l v) 0)
        (fun _ _ => le_max_right _ _) (mem_univ v))
    have h2 : P'.h l v - Q.h l v ≤ R := by
      rw [hR]; unfold total; rw [← sum_sub_distrib]
      exact single_le_sum (f := fun v => P'.h l v - Q.h l v)
        (fun w _ => sub_nonneg.2 (c2 w)) (mem_univ v)
    linarith
  · intro v
    refine (c2 v).trans (h_le_exp_mul hl.le F.shrink fun hv => ?_)
    by_cases h : v = a ∨ v = b
    · have := F.rise_end v h hv
      nlinarith
    · rw [not_or] at h
      linarith [F.rise_other v h.1 h.2 hv]
  · intro x y hxy
    linarith [hRM x y hxy]
  · split_ifs with h
    · exact .inl rfl
    · right
      rw [not_or, not_le, not_le] at h
      obtain ⟨h, hbig⟩ := h
      have hs1 : 0 < l * s := by
        rcases hls0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hI
          have : 0 ≤ (1 - η / 2) * R := mul_nonneg (by linarith) hR0
          linarith
      refine ⟨hbig, hI2, fun x y hxy => ?_⟩
      set M := Q.weight l x y - 2 with hM
      have hW3 : 3 ≤ η / 8 * W := by
        rw [div_lt_iff₀ hη0] at hbig; linarith
      suffices M ≤ (1 - 3 * η / 8) * W by linarith
      rcases le_or_gt M 0 with hM0 | hM0
      · exact hM0.trans (mul_nonneg (by linarith) hW)
      have e1 := hRM x y hxy
      have e2 : (l * s) * ((1 - X) * M) ≤ R := by
        refine le_trans ?_ e1
        have := mul_le_mul_of_nonneg_right hc (mul_nonneg hs0 hM0.le)
        linarith
      have e3 : (l * s) * ((1 - η / 2) * (1 - X) * M) < (l * s) * ((1 - η) * (1 + X) * W) := by
        have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 - η / 2 by linarith)
        linarith
      exact critical_numbers hη0 hη (by linarith) hX hW (lt_of_mul_lt_mul_left e3 hs1.le)

/-- The bookkeeping carried from turn `t₀` to the stopping time (`Balancing.Stop`). -/
def Inv (l η : ℝ) (q : ℕ) (P : ℕ → Position V) (t₀ : ℕ) (u : V) (W : ℝ) (j : ℕ) : Prop :=
  ∃ A B S m : ℝ, 0 ≤ S ∧ 0 ≤ m ∧
    (P j).total l ≤ (P t₀).total l + ((j : ℝ) - t₀) * small l η q + 2 * (l * q) * A - η / 2 * B ∧
    A * (η / 8) ≤ W - (1 + η / 8) * m ∧
    (∃ r, t₀ + 1 ≤ r ∧ r ≤ j ∧ (P j).free ≤ (P r).free ∧
      ∀ x y, (P r).free.Adj x y → (P r).weight l x y ≤ m) ∧
    (P t₀).h l u - (P j).h l u ≤ B ∧
    (∀ r v, t₀ + 1 ≤ r → r ≤ j → (P j).h l v ≤ Real.exp (l * S) * (P r).h l v) ∧
    ((P t₀).h l u / 2 < (P j).h l u →
      S * (1 - Real.exp (-l)) * ((P t₀).h l u / 4) ≤ B)

variable {q T : ℕ} {P : ℕ → Position V}

lemma inv_base (hl : 0 < l) (hη0 : 0 < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ η / 16) {t₀ : ℕ} (H : LevelTurn l η q (P t₀) (P (t₀ + 1)))
    (hup : (P t₀).total l + small l η q < (P (t₀ + 1)).total l) :
    ∃ u W, 8 ≤ (P t₀).h l u ∧ W ≤ 2 * (P t₀).h l u ∧ W ≤ (P t₀).total l ∧
      (P (t₀ + 1)).total l ≤ (P t₀).total l + small l η q + 2 * (l * q) * W ∧
      Inv l η q P t₀ u W (t₀ + 1) := by
  obtain ⟨-, a, b, s, J, B, hab, hB, f1, f2, f3, f4, f5⟩ := H.facts hl hη0 hη hq hX
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hκB : 0 ≤ η / 2 * B := mul_nonneg (by linarith) hB
  rcases f5 with rfl | ⟨g0, g1, g2⟩
  · linarith
  set W := (P t₀).weight l a b with hWdef
  have hW24 : 24 < W := by
    refine lt_of_le_of_lt ?_ g0
    rw [le_div_iff₀ hη0]; linarith
  have hWt : W ≤ (P t₀).total l := pair_le_sum (fun v => (P t₀).h_nonneg v) hab.ne
  have main : ∀ u, W ≤ 2 * (P t₀).h l u →
      ∃ u W, 8 ≤ (P t₀).h l u ∧ W ≤ 2 * (P t₀).h l u ∧ W ≤ (P t₀).total l ∧
      (P (t₀ + 1)).total l ≤ (P t₀).total l + small l η q + 2 * (l * q) * W ∧
      Inv l η q P t₀ u W (t₀ + 1) := by
    intro u hW
    refine ⟨u, W, by linarith, hW, hWt, by linarith, W, B, s, (1 - η / 4) * W, s.cast_nonneg,
      mul_nonneg (by linarith) (by linarith), by push_cast; linarith, ?_,
      ⟨t₀ + 1, le_rfl, le_rfl, le_rfl, g2⟩, f2 u, ?_, ?_⟩
    · nlinarith [mul_nonneg (show 0 ≤ W by linarith) (sq_nonneg η)]
    · intro r v h1 h2
      obtain rfl : r = t₀ + 1 := le_antisymm h2 h1
      have := Real.one_le_exp (show 0 ≤ l * s by positivity)
      nlinarith [(P (t₀ + 1)).h_nonneg (l := l) v]
    · intro hh
      obtain ⟨y, hy, hy'⟩ := alive_weight (by linarith) hh
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg s.cast_nonneg hc)) (f4 u y hy)
      linarith
  rcases le_total ((P t₀).h l a) ((P t₀).h l b) with h | h
  · exact main b (by rw [hWdef]; unfold weight; linarith)
  · exact main a (by rw [hWdef]; unfold weight; linarith)

lemma inv_step (hl : 0 < l) (hη0 : 0 < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ η / 16) {t₀ j : ℕ} {u : V} {W : ℝ} (hu8 : 8 ≤ (P t₀).h l u)
    (H : LevelTurn l η q (P j) (P (j + 1))) (hj : t₀ + 1 ≤ j) (hns : ¬ Stop l η P t₀ u j)
    (I : Inv l η q P t₀ u W j) : Inv l η q P t₀ u W (j + 1) := by
  obtain ⟨f0, a, b, s, J, B', hab, hB, f1, f2, f3, f4, f5⟩ := H.facts hl hη0 hη hq hX
  obtain ⟨A, B, S, m, hS, hm, i1, i2, ⟨r, r1, r2, r3, r4⟩, i4, i5, i6⟩ := I
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hX0 : 0 ≤ l * q := by positivity
  have hhalf : (P t₀).h l u / 2 < (P j).h l u := not_le.1 fun h => hns (.inl h)
  have k4 : (P t₀).h l u - (P (j + 1)).h l u ≤ B + B' := by linarith [f2 u]
  have k5 : ∀ r v, t₀ + 1 ≤ r → r ≤ j + 1 →
      (P (j + 1)).h l v ≤ Real.exp (l * (S + s)) * (P r).h l v := by
    intro r v h1 h2
    rcases h2.lt_or_eq with h | rfl
    · have e1 := i5 r v h1 (by omega)
      have e2 := mul_le_mul_of_nonneg_left e1 (Real.exp_pos (l * s)).le
      calc _ ≤ _ := f3 v
        _ ≤ _ := e2
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
    · have := Real.one_le_exp (show 0 ≤ l * (S + s) by positivity)
      nlinarith [(P (j + 1)).h_nonneg (l := l) v]
  have k6 : (P t₀).h l u / 2 < (P (j + 1)).h l u →
      (S + s) * (1 - Real.exp (-l)) * ((P t₀).h l u / 4) ≤ B + B' := by
    intro hh
    obtain ⟨y, hy, hy'⟩ := alive_weight (by linarith) hh
    have e1 := (mul_le_mul_of_nonneg_left
      (show (P t₀).h l u / 4 ≤ (P (j + 1)).weight l u y - 2 by linarith)
      (mul_nonneg hs0 hc)).trans (f4 u y hy)
    linarith [i6 hhalf]
  rcases f5 with rfl | ⟨-, g1, g2⟩
  · exact ⟨A, B + B', S + s, m, by positivity, hm, by push_cast; linarith, i2,
      ⟨r, r1, by omega, f0.trans r3, r4⟩, k4, k5, k6⟩
  · set w := (P j).weight l a b with hw
    have hw0 : 0 ≤ w := add_nonneg ((P j).h_nonneg a) ((P j).h_nonneg b)
    have hwm : w ≤ (1 + η / 8) * m := by
      have ea := not_stop_le hη0.le hns (i5 r a r1 r2) r1 r2
      have eb := not_stop_le hη0.le hns (i5 r b r1 r2) r1 r2
      have em := mul_le_mul_of_nonneg_left (r4 a b (r3 hab))
        (show 0 ≤ 1 + η / 8 by linarith)
      rw [hw]; unfold weight at em ⊢; linarith
    refine ⟨A + w, B + B', S + s, (1 - η / 4) * w, by positivity,
      mul_nonneg (by linarith) hw0, by push_cast; linarith, ?_,
      ⟨j + 1, by omega, le_rfl, le_rfl, g2⟩, k4, k5, k6⟩
    nlinarith [mul_nonneg hw0 (sq_nonneg η)]

/-- At the stopping time the total height is back at its value before turn `t₀`, up to the rises of
the turns with a pair of small weight. -/
lemma total_at_stop (hl : 0 < l) (hη0 : 0 < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ η ^ 3 / 2560) {t₀ j : ℕ} {u : V} {W : ℝ}
    (hW : W ≤ 2 * (P t₀).h l u) (hs : Stop l η P t₀ u j)
    (I : Inv l η q P t₀ u W j) :
    (P j).total l ≤ (P t₀).total l + ((j : ℝ) - t₀) * small l η q := by
  obtain ⟨A, B, S, m, hS, hm, i1, i2, -, i4, i5, i6⟩ := I
  have hu0 := (P t₀).h_nonneg (l := l) u
  set h0 := (P t₀).h l u
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX0 : 0 < l * q := by positivity
  have hlX : l ≤ l * q := by nlinarith
  have g3 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη
  have hA : A * η ≤ 16 * h0 := by nlinarith
  have hXA : 2 * (l * q) * A ≤ η ^ 2 * h0 / 80 := by
    have e1 : (l * q) * (A * η) ≤ (η ^ 3 / 2560) * (16 * h0) :=
      (mul_le_mul_of_nonneg_left hA hX0.le).trans
        (mul_le_mul_of_nonneg_right hX (by linarith))
    have e2 : (2 * (l * q) * A) * η ≤ (η ^ 2 * h0 / 80) * η := by linarith
    exact le_of_mul_le_mul_right e2 hη0
  have hBig : η * h0 / 40 ≤ B := by
    have hsmall : η * h0 / 40 ≤ h0 / 2 := by nlinarith
    by_cases h1 : (P j).h l u ≤ h0 / 2
    · linarith
    · rcases hs with h | ⟨w, r, r1, r2, r3, r4⟩
      · exact absurd h h1
      have e1 := i6 (not_le.1 h1)
      have e2 : 1 + η / 8 ≤ Real.exp (l * S) :=
        le_of_mul_le_mul_right (r4.trans (i5 r w r1 r2.le)) r3
      have e3 : η / 9 ≤ l * S := by
        have a2 : Real.log (1 + η / 8) ≤ l * S := (Real.log_le_iff_le_exp (by linarith)).2 e2
        have a3 := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 + η / 8)
        have a4 : η / 9 ≤ 1 - (1 + η / 8)⁻¹ := by
          have : 1 - (1 + η / 8)⁻¹ = η / (8 + η) := by field_simp; ring
          rw [this]
          exact div_le_div_of_nonneg_left hη0.le (by linarith) (by linarith)
        linarith
      have e4 : 15 / 16 * l ≤ 1 - Real.exp (-l) := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -l)
          (abs_le.2 ⟨by linarith, by linarith⟩))).2
        nlinarith
      have e5 : η / 10 ≤ S * (1 - Real.exp (-l)) := by
        have := mul_le_mul_of_nonneg_left e4 hS
        linarith
      have := mul_le_mul_of_nonneg_right e5 (show 0 ≤ h0 / 4 by linarith)
      linarith
  have := mul_le_mul_of_nonneg_left hBig (show 0 ≤ η / 2 by linarith)
  linarith

/-- The total height stays below `2 (N + j a)` after `j` turns, where `a = small l η q`. -/
lemma total_lt (hl : 0 < l) (hη0 : 0 < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ η ^ 3 / 2560) {N : ℝ} (hN : 0 < N)
    (H : ∀ t < T, LevelTurn l η q (P t) (P (t + 1))) :
    ∀ k t, T - t = k → t ≤ T → (P t).total l ≤ N + t * small l η q → ∀ j, t ≤ j → j ≤ T →
      (P j).total l < 2 * (N + j * small l η q) := by
  have hX1 : l * q ≤ η / 16 := by
    have : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη
    nlinarith
  have hX2 : l * q ≤ 1 / 16 := by linarith
  have hX0 : 0 ≤ l * q := by positivity
  have ha := small_nonneg hl hη0 q
  set a := small l η q
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk htT ht j htj hjT
  have hta : 0 ≤ t * a := mul_nonneg t.cast_nonneg ha
  rcases htj.eq_or_lt with rfl | htj
  · linarith
  by_cases hup : (P (t + 1)).total l ≤ N + (t + 1 : ℕ) * a
  · exact ih (T - (t + 1)) (by omega) (t + 1) rfl (by omega) hup j htj hjT
  push Not at hup
  push_cast at hup
  obtain ⟨u, W, hu, hW, hWt, h1, hinv⟩ :=
    inv_base hl hη0 hη hq hX1 (H t (by omega)) (by linarith)
  have inv : ∀ i, t + 1 ≤ i → i ≤ T → (∀ i', t + 1 ≤ i' → i' < i → ¬ Stop l η P t u i') →
      Inv l η q P t u W i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ _ => hinv
    | succ i hi ih' =>
      intro hiT hno
      exact inv_step hl hη0 hη hq hX1 hu (H i (by omega)) hi (hno i hi (by omega))
        (ih' (by omega) fun i' a b => hno i' a (by omega))
  have before : ∀ i, t + 1 ≤ i → i ≤ T → (∀ i', t + 1 ≤ i' → i' ≤ i → ¬ Stop l η P t u i') →
      (P i).total l < 2 * (N + i * a) := by
    intro i hi hiT hno
    obtain ⟨A, B, S, m, -, -, -, -, -, -, i5, -⟩ := inv i hi hiT fun i' a b => hno i' a b.le
    have e1 : (P i).total l ≤ (1 + η / 8) * (P (t + 1)).total l := by
      unfold total
      rw [mul_sum]
      exact sum_le_sum fun v _ =>
        not_stop_le hη0.le (hno i hi le_rfl) (i5 (t + 1) v le_rfl hi) le_rfl hi
    have e0 : ((t : ℝ) + 1) * a ≤ i * a := by
      refine mul_le_mul_of_nonneg_right ?_ ha
      exact_mod_cast hi
    have e2 : (P (t + 1)).total l ≤ 9 / 8 * (N + i * a) := by nlinarith
    have e3 : 0 < N + i * a := by linarith
    nlinarith
  by_cases hst : ∃ i, t + 1 ≤ i ∧ i ≤ j ∧ Stop l η P t u i
  · classical
    obtain ⟨s1, s2, s3⟩ := Nat.find_spec hst
    have hmin : ∀ i', t + 1 ≤ i' → i' < Nat.find hst → ¬ Stop l η P t u i' :=
      fun i' a b c => Nat.find_min hst b ⟨a, by omega, c⟩
    have e1 := total_at_stop hl hη0 hη hq hX hW s3 (inv _ s1 (by omega) hmin)
    exact ih (T - Nat.find hst) (by omega) _ rfl (by omega) (by linarith) j s2 hjT
  · exact before j htj hjT fun i' a b c => hst ⟨i', a, b, c⟩

/-- The exponent `λ = 2 log (2n) / (ε n)`. -/
noncomputable def lam (n : ℕ) (ε : ℝ) : ℝ := 2 * Balancing.lam n ε

/-- **Lemma GL, finite form.** Let `0 < η ≤ 1`, `ε > 0`, `q ≥ 1`, `n = |V|`, `λ = 2 log (2n) / (ε n)`
and `λ q ≤ η ^ 3 / 2560`. Then in every run of at most `n ^ 2` turns, after every turn, `D v ≤ ε n` at
every alive vertex `v`. -/
theorem level_le {ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hε : 0 < ε) (hq : 1 ≤ q)
    (hsmall : lam (Fintype.card V) ε * q ≤ η ^ 3 / 2560) (hT : T ≤ Fintype.card V ^ 2)
    (H : LevelRun (lam (Fintype.card V) ε) η q T P) :
    ∀ t ≤ T, ∀ v, (P t).Alive v → (P t).D v ≤ ε * Fintype.card V := by
  intro t ht v hv
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  set n := Fintype.card V
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hl : 0 < lam n ε := by unfold lam Balancing.lam; positivity
  have h0 : (P 0).total (lam n ε) ≤ n := by
    have : ∀ v ∈ (univ : Finset V), (P 0).h (lam n ε) v ≤ 1 := by
      intro v _
      by_cases h : (P 0).Alive v
      · rw [h_alive h]
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.le (H.start v h))
      · rw [h_dead h]; exact zero_le_one
    simpa [total, n] using sum_le_card_nsmul _ _ _ this
  have h1 := total_lt (N := n) hl hη0 hη hq hsmall (by linarith) H.turn (T - 0) 0 rfl (Nat.zero_le _)
    (by simpa using h0) t (Nat.zero_le _) ht
  have h2 : (P t).h (lam n ε) v ≤ (P t).total _ :=
    single_le_sum (fun w _ => (P t).h_nonneg w) (mem_univ v)
  rw [h_alive hv] at h2
  have ha : small (lam n ε) η q ≤ 1 := by
    unfold small
    rw [mul_div_assoc', div_le_one hη0]
    have : η ^ 3 ≤ η := by
      have : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη
      nlinarith
    linarith
  have htn : (t : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast ht.trans hT
  have h4 : Real.exp (lam n ε * (P t).D v) < (2 * n) ^ 2 := by
    have := small_nonneg hl hη0 q
    have : t * small (lam n ε) η q ≤ (n : ℝ) ^ 2 := by nlinarith [t.cast_nonneg (α := ℝ)]
    nlinarith
  have h3 := (Real.lt_log_iff_exp_lt (by positivity)).2 h4
  have h5 : lam n ε * (ε * n) = Real.log ((2 * (n : ℝ)) ^ 2) := by
    rw [Real.log_pow]; unfold lam Balancing.lam; field_simp; norm_num
  rw [← h5] at h3
  exact (lt_of_mul_lt_mul_left h3 hl.le).le

end HeavySlack
