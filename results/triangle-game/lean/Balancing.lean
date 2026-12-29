import Mathlib

/-!
# Vertex balancing (Lemma 1), approximate-greedy form

A finite vertex set `V` carries a shrinking graph of *free pairs* and a real number `D v` at each
vertex. In each turn Maker takes a free pair `ab`; a *first phase* may remove free pairs and change
`D`, where only `a` and `b` may rise, each by at most `(1 - η) s` if it is still alive; then Breaker
makes `s ≤ q` balancing claims, each on a free pair whose weight is at least `1 - ρ` times the
largest weight of a free pair, and each lowering `D` by one at both ends.

Main results, for `0 ≤ ρ < η ≤ 1`, `n = |V|` and `lam = log (2n) / (ε n)`:

* `vertex_balancing_explicit`: if `1 ≤ q` and `lam * q ≤ (η - ρ)^4 / 1280`, then `D v ≤ ε n` for
  every alive `v` after every turn of every legal run;
* `vertex_balancing`: the same for all large `n` and all `1 ≤ q ≤ C √n`.
-/

namespace Balancing

open Finset

/-- A position: the graph of free pairs, and the real number `D v` at each vertex. -/
structure Position (V : Type*) where
  /-- `free.Adj u v` says that the pair `uv` is still free. -/
  free : SimpleGraph V
  /-- The number `D v` that Breaker wants to keep small. -/
  D : V → ℝ

namespace Position

variable {V : Type*}

/-- A vertex is alive if it lies in some free pair. -/
def Alive (P : Position V) (v : V) : Prop := ∃ w, P.free.Adj v w

open Classical in
/-- The height `h v`: `exp (l * D v)` if `v` is alive, and `0` if it is dead. -/
noncomputable def h (l : ℝ) (P : Position V) (v : V) : ℝ :=
  if P.Alive v then Real.exp (l * P.D v) else 0

/-- The weight `h u + h v` of a pair `uv`. -/
noncomputable def weight (l : ℝ) (P : Position V) (u v : V) : ℝ := P.h l u + P.h l v

open Classical in
/-- The position after Breaker claims `uv`: this pair is no longer free, `D u` and `D v` drop by
one, and nothing else changes. -/
noncomputable def claim (P : Position V) (u v : V) : Position V where
  free := P.free.deleteEdges {s(u, v)}
  D := fun w => if w = u ∨ w = v then P.D w - 1 else P.D w

/-- The total height `Φ`. -/
noncomputable def total [Fintype V] (l : ℝ) (P : Position V) : ℝ := ∑ v, P.h l v

end Position

/-- `Claims l ρ s P Q`: Breaker can get from `P` to `Q` by `s` balancing claims in a row. Each claim
is on a pair `uv` that is free at that moment and has weight at least `1 - ρ` times the weight of
every pair free at that moment. If no free pair is left, the remaining claims are skipped. -/
inductive Claims {V : Type*} (l ρ : ℝ) : ℕ → Position V → Position V → Prop
  | done (P : Position V) : Claims l ρ 0 P P
  | exhausted (s : ℕ) (P : Position V) (hP : P.free = ⊥) : Claims l ρ s P P
  | step {s : ℕ} {P Q : Position V} (u v : V) (huv : P.free.Adj u v)
      (heavy : ∀ x y, P.free.Adj x y → (1 - ρ) * P.weight l x y ≤ P.weight l u v)
      (rest : Claims l ρ s (P.claim u v) Q) : Claims l ρ (s + 1) P Q

/-- `FirstPhase r a b P P'`: Maker takes the free pair `ab` in `P`, and the position when Breaker's
balancing claims begin is `P'`. Free pairs are only lost. Every vertex still alive in `P'` has not
risen, except that `a` and `b` may have risen by at most `r`. Nothing is asked of dead vertices, and
`D` may fall by any amount anywhere. -/
structure FirstPhase {V : Type*} (r : ℝ) (a b : V) (P P' : Position V) : Prop where
  maker_free : P.free.Adj a b
  shrink : P'.free ≤ P.free
  taken : ¬ P'.free.Adj a b
  rise_end : ∀ v, v = a ∨ v = b → P'.Alive v → P'.D v ≤ P.D v + r
  rise_other : ∀ v, v ≠ a → v ≠ b → P'.Alive v → P'.D v ≤ P.D v

/-- One turn from `P` to `Q`: Maker's move and the first phase, then `s ≤ q` balancing claims,
where the ends of Maker's pair rose by at most `(1 - η) s` in the first phase. -/
def Turn {V : Type*} (l ρ η : ℝ) (q : ℕ) (P Q : Position V) : Prop :=
  ∃ (a b : V) (s : ℕ) (P' : Position V),
    s ≤ q ∧ FirstPhase ((1 - η) * s) a b P P' ∧ Claims l ρ s P' Q

/-- A legal run of `T` turns. `P t` is the position after `t` turns, and `D ≤ 0` at every alive
vertex at the start. Nothing says how the players choose, so every strategy is covered. -/
structure Run {V : Type*} (l ρ η : ℝ) (q T : ℕ) (P : ℕ → Position V) : Prop where
  start : ∀ v, (P 0).Alive v → (P 0).D v ≤ 0
  turn : ∀ t < T, Turn l ρ η q (P t) (P (t + 1))

/-- The exponent `log (2n) / (ε n)`. -/
noncomputable def lam (n : ℕ) (ε : ℝ) : ℝ := Real.log (2 * n) / (ε * n)

/-! ### Heights -/

namespace Position

variable {V : Type*} {l : ℝ}

lemma h_nonneg (P : Position V) (v : V) : 0 ≤ P.h l v := by
  unfold h; split_ifs <;> positivity

lemma h_alive {P : Position V} {v : V} (hv : P.Alive v) : P.h l v = Real.exp (l * P.D v) :=
  ite_eq_left hv

lemma h_dead {P : Position V} {v : V} (hv : ¬ P.Alive v) : P.h l v = 0 := ite_eq_right hv

lemma Alive.mono {P Q : Position V} (hPQ : Q.free ≤ P.free) {v : V} (hv : Q.Alive v) :
    P.Alive v := hv.imp fun _ hw => hPQ hw

/-- If `D v` rises by at most `r` whenever `v` survives, then `h v` grows by at most `exp (l r)`. -/
lemma h_le_exp_mul (hl : 0 ≤ l) {P Q : Position V} (hPQ : Q.free ≤ P.free) {v : V} {r : ℝ}
    (hr : Q.Alive v → Q.D v ≤ P.D v + r) : Q.h l v ≤ Real.exp (l * r) * P.h l v := by
  by_cases hv : Q.Alive v
  · rw [h_alive hv, h_alive (hv.mono hPQ), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [hr hv])
  · rw [h_dead hv]
    exact mul_nonneg (Real.exp_pos _).le (h_nonneg _ _)

lemma h_le (hl : 0 ≤ l) {P Q : Position V} (hPQ : Q.free ≤ P.free) {v : V}
    (hr : Q.Alive v → Q.D v ≤ P.D v) : Q.h l v ≤ P.h l v := by
  simpa using h_le_exp_mul (r := 0) hl hPQ (by simpa using hr)

lemma claim_free_le (P : Position V) (u v : V) : (P.claim u v).free ≤ P.free :=
  SimpleGraph.deleteEdges_le _

lemma claim_h_le (hl : 0 ≤ l) (P : Position V) (u v w : V) : (P.claim u v).h l w ≤ P.h l w :=
  h_le hl (P.claim_free_le u v) fun _ => by
    simp only [claim]; split_ifs <;> linarith

lemma claim_h_end (hl : 0 ≤ l) (P : Position V) (u v w : V) (hw : w = u ∨ w = v) :
    (P.claim u v).h l w ≤ Real.exp (-l) * P.h l w := by
  have := h_le_exp_mul (r := -1) (v := w) hl (P.claim_free_le u v) fun _ => by
    simp only [claim]; rw [ite_eq_left hw]; linarith
  simpa using this

variable [Fintype V]

lemma pair_le_sum {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) {a b : V} (hab : a ≠ b) :
    f a + f b ≤ ∑ v, f v := by
  classical
  rw [← sum_pair hab]
  exact sum_le_univ_sum_of_nonneg hf

lemma claim_total (hl : 0 ≤ l) (P : Position V) {u v : V} (huv : P.free.Adj u v) :
    (P.claim u v).total l + (1 - Real.exp (-l)) * P.weight l u v ≤ P.total l := by
  have h1 := pair_le_sum (f := fun w => P.h l w - (P.claim u v).h l w)
    (fun w => sub_nonneg.2 (P.claim_h_le hl u v w)) huv.ne
  have h2 := P.claim_h_end hl u v u (.inl rfl)
  have h3 := P.claim_h_end hl u v v (.inr rfl)
  simp only [sum_sub_distrib] at h1
  unfold total weight
  linarith

end Position

open Position

variable {V : Type*} [Fintype V] {l ρ η : ℝ}

/-- What `s` balancing claims do. -/
lemma Claims.facts (hl : 0 ≤ l) (hρ : ρ ≤ 1) {s : ℕ} {P Q : Position V} (H : Claims l ρ s P Q) :
    Q.free ≤ P.free ∧ (∀ v, Q.h l v ≤ P.h l v) ∧
    ∀ x y, Q.free.Adj x y →
      Q.total l + s * ((1 - Real.exp (-l)) * (1 - ρ)) * Q.weight l x y ≤ P.total l := by
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  induction H with
  | done P => exact ⟨le_rfl, fun _ => le_rfl, fun x y _ => by simp⟩
  | exhausted s P hP =>
    exact ⟨le_rfl, fun _ => le_rfl, fun x y hxy => by simp [hP] at hxy⟩
  | @step s P Q u v huv heavy rest ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have j1 := i1.trans (P.claim_free_le u v)
    have j2 : ∀ w, Q.h l w ≤ P.h l w := fun w => (i2 w).trans (P.claim_h_le hl u v w)
    refine ⟨j1, j2, fun x y hxy => ?_⟩
    have k1 := i3 x y hxy
    have k2 := P.claim_total hl huv
    have k3 := heavy x y (j1 hxy)
    have k4 : Q.weight l x y ≤ P.weight l x y := add_le_add (j2 x) (j2 y)
    have k5 : (1 - ρ) * Q.weight l x y ≤ P.weight l u v :=
      (mul_le_mul_of_nonneg_left k4 (by linarith)).trans k3
    have k6 := mul_le_mul_of_nonneg_left k5 hc
    push_cast
    linarith

/-- The sum of the rises in the first phase comes only from the ends of Maker's pair. -/
lemma FirstPhase.rises {a b : V} {r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) {P P' : Position V}
    (H : FirstPhase r a b P P') :
    ∑ v, max (P'.h l v - P.h l v) 0 ≤ (Real.exp (l * r) - 1) * P.weight l a b := by
  classical
  have he : 0 ≤ Real.exp (l * r) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have h0 : ∑ v, max (P'.h l v - P.h l v) 0
      = ∑ v ∈ ({a, b} : Finset V), max (P'.h l v - P.h l v) 0 := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    exact max_eq_right (sub_nonpos.2 (h_le hl H.shrink (H.rise_other v hv.1 hv.2)))
  have h1 : ∀ v, v = a ∨ v = b →
      max (P'.h l v - P.h l v) 0 ≤ (Real.exp (l * r) - 1) * P.h l v := fun v hv =>
    max_le (by linarith [h_le_exp_mul hl H.shrink (H.rise_end v hv)])
      (mul_nonneg he (P.h_nonneg v))
  rw [h0, sum_pair H.maker_free.ne]
  unfold weight
  linarith [h1 a (.inl rfl), h1 b (.inr rfl)]

/-- The arithmetic behind "a critical turn leaves only light free pairs". -/
lemma critical_numbers {ρ η X M W : ℝ} (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hX0 : 0 ≤ X)
    (hX : X ≤ (η - ρ) / 16) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (H : (1 - (η - ρ) / 2) * ((1 - X) * (1 - ρ)) * M < (1 - η) * (1 + X) * W) :
    M ≤ (1 - (η - ρ) / 4) * W := by
  obtain ⟨g, rfl⟩ : ∃ g, ρ = η - g := ⟨η - ρ, by ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, η = 1 - e := ⟨1 - η, by ring⟩
  simp only [sub_sub_cancel] at *
  have g0 : 0 < g := by linarith
  have e0 : 0 ≤ e := by linarith
  have a1 : e + g / 2 ≤ (1 - g / 2) * (e + g) := by
    nlinarith [mul_nonneg g0.le (show 0 ≤ 1 - e - g by linarith)]
  have a2 : (1 - g / 2) * (e + g) ≤ 1 := by
    nlinarith [mul_nonneg g0.le (show 0 ≤ e + g by linarith)]
  have a3 := mul_le_mul_of_nonneg_right a2 hX0
  have n1 : e + 7 * g / 16 ≤ (1 - g / 2) * ((1 - X) * (e + g)) := by linarith
  have n2 : e * (1 + X) ≤ e + g / 16 := by nlinarith
  have n3 : e + g / 16 ≤ (1 - g / 4) * (e + 7 * g / 16) := by
    nlinarith [mul_nonneg g0.le (show 0 ≤ 1 - e - g by linarith), mul_pos g0 g0]
  have b1 := mul_le_mul_of_nonneg_right n1 hM
  have b2 := mul_le_mul_of_nonneg_right n2 hW
  have b3 := mul_le_mul_of_nonneg_right n3 hW
  have hr : 1 - (1 - e - g) = e + g := by ring
  rw [hr] at H
  have n4 : (e + 7 * g / 16) * M ≤ (e + 7 * g / 16) * ((1 - g / 4) * W) := by linarith
  exact le_of_mul_le_mul_left n4 (by linarith)

/-- `B` is the sum of all falls (`O + R` in the note), `J` the rise if the turn is critical, else 0.
Here `κ = (η - ρ)/2` and `θ = 1 - (η - ρ)/4`. -/
lemma Turn.facts {q : ℕ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ (η - ρ) / 16) {P Q : Position V} (H : Turn l ρ η q P Q) :
    Q.free ≤ P.free ∧ ∃ (a b : V) (s : ℕ) (J B : ℝ), P.free.Adj a b ∧ 0 ≤ B ∧
      Q.total l ≤ P.total l + J - (η - ρ) / 2 * B ∧
      (∀ v, P.h l v - Q.h l v ≤ B) ∧
      (∀ v, Q.h l v ≤ Real.exp (l * s) * P.h l v) ∧
      (∀ x y, Q.free.Adj x y →
        s * ((1 - Real.exp (-l)) * (1 - ρ)) * Q.weight l x y ≤ B) ∧
      (J = 0 ∨ (J ≤ 2 * (l * q) * P.weight l a b ∧
        ∀ x y, Q.free.Adj x y → Q.weight l x y ≤ (1 - (η - ρ) / 4) * P.weight l a b)) := by
  obtain ⟨a, b, s, P', hs, F, C⟩ := H
  obtain ⟨c1, c2, c3⟩ := C.facts hl.le (by linarith)
  have hsR : (s : ℝ) ≤ q := by exact_mod_cast hs
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hη0 : 0 ≤ 1 - η := by linarith
  have hW : 0 ≤ P.weight l a b := add_nonneg (P.h_nonneg a) (P.h_nonneg b)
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
  -- the rise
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
  have hc : l * (1 - X) ≤ 1 - Real.exp (-l) := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -l)
      (abs_le.2 ⟨by linarith, by linarith⟩))).2
    nlinarith
  have hRM : ∀ x y, Q.free.Adj x y →
      s * ((1 - Real.exp (-l)) * (1 - ρ)) * Q.weight l x y ≤ R := fun x y hxy => by
    linarith [c3 x y hxy]
  refine ⟨c1.trans F.shrink, a, b, s, if I ≤ (1 - (η - ρ) / 2) * R then 0 else I, O + R,
    F.maker_free, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with h <;> nlinarith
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
      push Not at h
      have hs1 : 0 < l * s := by
        rcases hls0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hI
          have : 0 ≤ (1 - (η - ρ) / 2) * R := mul_nonneg (by linarith) hR0
          linarith
      refine ⟨hI.trans (mul_le_mul_of_nonneg_right ?_ hW), fun x y hxy => ?_⟩
      · have : (1 - η) * (l * s) ≤ X := by nlinarith
        nlinarith
      · set M := Q.weight l x y
        have hM : 0 ≤ M := add_nonneg (Q.h_nonneg x) (Q.h_nonneg y)
        have e1 := hRM x y hxy
        have e2 : (l * s) * ((1 - X) * (1 - ρ) * M) ≤ R := by
          refine le_trans ?_ e1
          have := mul_le_mul_of_nonneg_right hc
            (show 0 ≤ s * (1 - ρ) * M from mul_nonneg (mul_nonneg hs0 (by linarith)) hM)
          linarith
        have e3 : (l * s) * ((1 - (η - ρ) / 2) * ((1 - X) * (1 - ρ)) * M)
            < (l * s) * ((1 - η) * (1 + X) * W) := by
          have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 - (η - ρ) / 2 by linarith)
          linarith
        have e4 := lt_of_mul_lt_mul_left e3 hs1.le
        exact critical_numbers hρ hρη hη (by linarith) hX hM hW e4

/-- The stopping event of the note: `h u` has halved, or some height has grown by the factor
`1 + (η - ρ)/8` between two turns after turn `t₀`. -/
def Stop (l g : ℝ) (P : ℕ → Position V) (t₀ : ℕ) (u : V) (j : ℕ) : Prop :=
  (P j).h l u ≤ (P t₀).h l u / 2 ∨
  ∃ w r, t₀ + 1 ≤ r ∧ r < j ∧ 0 < (P r).h l w ∧ (1 + g / 8) * (P r).h l w ≤ (P j).h l w

/-- The bookkeeping carried from turn `t₀` to the stopping time. `A` is the sum of the weights of
Maker's pairs over critical turns, `B` the sum of all falls, `S` the number of balancing claims. -/
def Inv (l ρ η : ℝ) (q : ℕ) (P : ℕ → Position V) (t₀ : ℕ) (u : V) (W : ℝ) (j : ℕ) : Prop :=
  ∃ A B S m : ℝ, 0 ≤ S ∧ 0 ≤ m ∧
    (P j).total l ≤ (P t₀).total l + 2 * (l * q) * A - (η - ρ) / 2 * B ∧
    A * ((η - ρ) / 8) ≤ W - (1 + (η - ρ) / 8) * m ∧
    (∃ r, t₀ + 1 ≤ r ∧ r ≤ j ∧ (P j).free ≤ (P r).free ∧
      ∀ x y, (P r).free.Adj x y → (P r).weight l x y ≤ m) ∧
    (P t₀).h l u - (P j).h l u ≤ B ∧
    (∀ r v, t₀ + 1 ≤ r → r ≤ j → (P j).h l v ≤ Real.exp (l * S) * (P r).h l v) ∧
    ((P t₀).h l u / 2 < (P j).h l u →
      S * ((1 - Real.exp (-l)) * (1 - ρ)) * ((P t₀).h l u / 2) ≤ B)

omit [Fintype V] in
lemma alive_weight {P : Position V} {u : V} {c : ℝ} (hc : 0 ≤ c) (h : c < P.h l u) :
    ∃ y, P.free.Adj u y ∧ c ≤ P.weight l u y := by
  by_cases hu : P.Alive u
  · obtain ⟨y, hy⟩ := hu
    exact ⟨y, hy, by unfold weight; linarith [P.h_nonneg (l := l) y]⟩
  · rw [h_dead hu] at h; linarith

omit [Fintype V] in
lemma not_stop_le {g : ℝ} (hg : 0 ≤ g) {P : ℕ → Position V} {t₀ : ℕ} {u : V} {j : ℕ}
    (hs : ¬ Stop l g P t₀ u j) {c : ℝ} {r : ℕ} {v : V}
    (hc : (P j).h l v ≤ c * (P r).h l v) (hr : t₀ + 1 ≤ r) (hrj : r ≤ j) :
    (P j).h l v ≤ (1 + g / 8) * (P r).h l v := by
  have h0 := (P r).h_nonneg (l := l) v
  rcases hrj.lt_or_eq with h | rfl
  · rcases h0.lt_or_eq with h' | h'
    · by_contra hcon
      exact hs (.inr ⟨v, r, hr, h, h', (not_le.1 hcon).le⟩)
    · rw [← h'] at hc ⊢; simpa using hc
  · nlinarith

section Core

variable {q T : ℕ} {P : ℕ → Position V}

lemma inv_base (hl : 0 < l) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ (η - ρ) / 16) {t₀ : ℕ} (H : Turn l ρ η q (P t₀) (P (t₀ + 1)))
    (hup : (P t₀).total l < (P (t₀ + 1)).total l) :
    ∃ u W, 0 < (P t₀).h l u ∧ W ≤ 2 * (P t₀).h l u ∧ W ≤ (P t₀).total l ∧
      (P (t₀ + 1)).total l ≤ (P t₀).total l + 2 * (l * q) * W ∧
      Inv l ρ η q P t₀ u W (t₀ + 1) := by
  obtain ⟨-, a, b, s, J, B, hab, hB, f1, f2, f3, f4, f5⟩ := H.facts hl hρ hρη hη hq hX
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hκB : 0 ≤ (η - ρ) / 2 * B := mul_nonneg (by linarith) hB
  rcases f5 with rfl | ⟨g1, g2⟩
  · linarith
  set W := (P t₀).weight l a b with hWdef
  have hWt : W ≤ (P t₀).total l := pair_le_sum (fun v => (P t₀).h_nonneg v) hab.ne
  have main : ∀ u, 0 < (P t₀).h l u → W ≤ 2 * (P t₀).h l u →
      ∃ u W, 0 < (P t₀).h l u ∧ W ≤ 2 * (P t₀).h l u ∧ W ≤ (P t₀).total l ∧
      (P (t₀ + 1)).total l ≤ (P t₀).total l + 2 * (l * q) * W ∧
      Inv l ρ η q P t₀ u W (t₀ + 1) := by
    intro u hu hW
    have hW0 : 0 ≤ W := add_nonneg ((P t₀).h_nonneg a) ((P t₀).h_nonneg b)
    refine ⟨u, W, hu, hW, hWt, by linarith, W, B, s, (1 - (η - ρ) / 4) * W, s.cast_nonneg,
      mul_nonneg (by linarith) hW0, by linarith, ?_, ⟨t₀ + 1, le_rfl, le_rfl, le_rfl, g2⟩,
      f2 u, ?_, ?_⟩
    · nlinarith [mul_nonneg hW0 (sq_nonneg (η - ρ))]
    · intro r v h1 h2
      obtain rfl : r = t₀ + 1 := le_antisymm h2 h1
      have := Real.one_le_exp (show 0 ≤ l * s by positivity)
      nlinarith [(P (t₀ + 1)).h_nonneg (l := l) v]
    · intro hh
      obtain ⟨y, hy, hy'⟩ := alive_weight (by linarith) hh
      refine le_trans (mul_le_mul_of_nonneg_left hy' ?_) (f4 u y hy)
      exact mul_nonneg s.cast_nonneg (mul_nonneg hc (by linarith))
  have ha : 0 < (P t₀).h l a := by rw [h_alive ⟨b, hab⟩]; exact Real.exp_pos _
  have hb : 0 < (P t₀).h l b := by rw [h_alive ⟨a, hab.symm⟩]; exact Real.exp_pos _
  rcases le_total ((P t₀).h l a) ((P t₀).h l b) with h | h
  · exact main b hb (by rw [hWdef]; unfold weight; linarith)
  · exact main a ha (by rw [hWdef]; unfold weight; linarith)

lemma inv_step (hl : 0 < l) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ (η - ρ) / 16) {t₀ j : ℕ} {u : V} {W : ℝ}
    (H : Turn l ρ η q (P j) (P (j + 1))) (hj : t₀ + 1 ≤ j) (hns : ¬ Stop l (η - ρ) P t₀ u j)
    (I : Inv l ρ η q P t₀ u W j) : Inv l ρ η q P t₀ u W (j + 1) := by
  obtain ⟨f0, a, b, s, J, B', hab, hB, f1, f2, f3, f4, f5⟩ := H.facts hl hρ hρη hη hq hX
  obtain ⟨A, B, S, m, hS, hm, i1, i2, ⟨r, r1, r2, r3, r4⟩, i4, i5, i6⟩ := I
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hX0 : 0 ≤ l * q := by positivity
  have hu0 := (P t₀).h_nonneg (l := l) u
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
      (S + s) * ((1 - Real.exp (-l)) * (1 - ρ)) * ((P t₀).h l u / 2) ≤ B + B' := by
    intro hh
    obtain ⟨y, hy, hy'⟩ := alive_weight (by linarith) hh
    have e1 := (mul_le_mul_of_nonneg_left hy'
      (mul_nonneg hs0 (mul_nonneg hc (show 0 ≤ 1 - ρ by linarith)))).trans (f4 u y hy)
    linarith [i6 hhalf]
  rcases f5 with rfl | ⟨g1, g2⟩
  · exact ⟨A, B + B', S + s, m, by positivity, hm, by linarith, i2,
      ⟨r, r1, by omega, f0.trans r3, r4⟩, k4, k5, k6⟩
  · set w := (P j).weight l a b with hw
    have hw0 : 0 ≤ w := add_nonneg ((P j).h_nonneg a) ((P j).h_nonneg b)
    have hwm : w ≤ (1 + (η - ρ) / 8) * m := by
      have ea := not_stop_le (by linarith) hns (i5 r a r1 r2) r1 r2
      have eb := not_stop_le (by linarith) hns (i5 r b r1 r2) r1 r2
      have em := mul_le_mul_of_nonneg_left (r4 a b (r3 hab))
        (show 0 ≤ 1 + (η - ρ) / 8 by linarith)
      rw [hw]; unfold weight at em ⊢; linarith
    refine ⟨A + w, B + B', S + s, (1 - (η - ρ) / 4) * w, by positivity,
      mul_nonneg (by linarith) hw0, by linarith, ?_,
      ⟨j + 1, by omega, le_rfl, le_rfl, g2⟩, k4, k5, k6⟩
    nlinarith [mul_nonneg hw0 (sq_nonneg (η - ρ))]

/-- At the stopping time the total height is back below its value before turn `t₀`. -/
lemma total_at_stop (hl : 0 < l) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ (η - ρ) ^ 4 / 1280) {t₀ j : ℕ} {u : V} {W : ℝ}
    (hW : W ≤ 2 * (P t₀).h l u) (hs : Stop l (η - ρ) P t₀ u j)
    (I : Inv l ρ η q P t₀ u W j) : (P j).total l ≤ (P t₀).total l := by
  obtain ⟨A, B, S, m, hS, hm, i1, i2, -, i4, i5, i6⟩ := I
  set g := η - ρ with hg
  have g0 : 0 < g := by linarith
  have g1 : g ≤ 1 := by linarith
  have hu0 := (P t₀).h_nonneg (l := l) u
  set h0 := (P t₀).h l u
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX0 : 0 < l * q := by positivity
  have hlX : l ≤ l * q := by nlinarith
  have g3 : g ^ 3 ≤ 1 := pow_le_one₀ g0.le g1
  have g4 : g ^ 4 ≤ 1 := pow_le_one₀ g0.le g1
  have hA : A * g ≤ 16 * h0 := by nlinarith
  have hXA : 2 * (l * q) * A ≤ g ^ 3 * h0 / 40 := by
    have e1 : (l * q) * (A * g) ≤ (g ^ 4 / 1280) * (16 * h0) :=
      (mul_le_mul_of_nonneg_left hA hX0.le).trans
        (mul_le_mul_of_nonneg_right hX (by linarith))
    have e2 : (2 * (l * q) * A) * g ≤ (g ^ 3 * h0 / 40) * g := by linarith
    exact le_of_mul_le_mul_right e2 g0
  have hBig : g ^ 2 * h0 / 20 ≤ B := by
    have g2 : g ^ 2 ≤ 1 := pow_le_one₀ g0.le g1
    have hsmall : g ^ 2 * h0 / 20 ≤ h0 / 2 := by nlinarith
    by_cases h1 : (P j).h l u ≤ h0 / 2
    · linarith
    · rcases hs with h | ⟨w, r, r1, r2, r3, r4⟩
      · exact absurd h h1
      have e1 := i6 (not_le.1 h1)
      have e2 : 1 + g / 8 ≤ Real.exp (l * S) :=
        le_of_mul_le_mul_right (r4.trans (i5 r w r1 r2.le)) r3
      have e3 : g / 9 ≤ l * S := by
        have a2 : Real.log (1 + g / 8) ≤ l * S := (Real.log_le_iff_le_exp (by linarith)).2 e2
        have a3 := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 + g / 8)
        have a4 : g / 9 ≤ 1 - (1 + g / 8)⁻¹ := by
          have : 1 - (1 + g / 8)⁻¹ = g / (8 + g) := by field_simp; ring
          rw [this]
          exact div_le_div_of_nonneg_left g0.le (by linarith) (by linarith)
        linarith
      have e4 : 15 / 16 * l ≤ 1 - Real.exp (-l) := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -l)
          (abs_le.2 ⟨by linarith, by linarith⟩))).2
        nlinarith
      have e5 : g ^ 2 / 10 ≤ S * ((1 - Real.exp (-l)) * (1 - ρ)) := by
        have b1 : 15 / 16 * (g / 9) ≤ S * (1 - Real.exp (-l)) := by
          have := mul_le_mul_of_nonneg_left e4 hS
          linarith
        have b2 : g ≤ 1 - ρ := by linarith
        have b3 := mul_le_mul b1 b2 g0.le (le_trans (by positivity) b1)
        nlinarith
      have := mul_le_mul_of_nonneg_right e5 (show 0 ≤ h0 / 2 by linarith)
      linarith
  have := mul_le_mul_of_nonneg_left hBig (show 0 ≤ g / 2 by linarith)
  linarith

/-- The total height stays below `2N` if it starts at most `N`. -/
lemma total_lt (hl : 0 < l) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1) (hq : 1 ≤ q)
    (hX : l * q ≤ (η - ρ) ^ 4 / 1280) {N : ℝ} (hN : 0 < N)
    (H : ∀ t < T, Turn l ρ η q (P t) (P (t + 1))) :
    ∀ k t, T - t = k → t ≤ T → (P t).total l ≤ N → ∀ j, t ≤ j → j ≤ T → (P j).total l < 2 * N := by
  have g0 : 0 < η - ρ := by linarith
  have g1 : η - ρ ≤ 1 := by linarith
  have hX1 : l * q ≤ (η - ρ) / 16 := by
    have : (η - ρ) ^ 3 ≤ 1 := pow_le_one₀ g0.le g1
    nlinarith
  have hX2 : l * q ≤ 1 / 16 := by linarith
  have hX0 : 0 ≤ l * q := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk htT ht j htj hjT
  rcases htj.eq_or_lt with rfl | htj
  · linarith
  by_cases hup : (P (t + 1)).total l ≤ N
  · exact ih (T - (t + 1)) (by omega) (t + 1) rfl (by omega) hup j htj hjT
  push Not at hup
  obtain ⟨u, W, hu, hW, hWt, h1, hinv⟩ :=
    inv_base hl hρ hρη hη hq hX1 (H t (by omega)) (by linarith)
  -- the bookkeeping holds up to and including the first stopping time
  have inv : ∀ i, t + 1 ≤ i → i ≤ T → (∀ i', t + 1 ≤ i' → i' < i → ¬ Stop l (η - ρ) P t u i') →
      Inv l ρ η q P t u W i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ _ => hinv
    | succ i hi ih' =>
      intro hiT hno
      exact inv_step hl hρ hρη hη hq hX1 (H i (by omega)) hi (hno i hi (by omega))
        (ih' (by omega) fun i' a b => hno i' a (by omega))
  -- before the stopping time every height is at most `1 + g/8` times its value after turn `t`
  have before : ∀ i, t + 1 ≤ i → i ≤ T → (∀ i', t + 1 ≤ i' → i' ≤ i → ¬ Stop l (η - ρ) P t u i') →
      (P i).total l < 2 * N := by
    intro i hi hiT hno
    obtain ⟨A, B, S, m, -, -, -, -, -, -, i5, -⟩ := inv i hi hiT fun i' a b => hno i' a b.le
    have e1 : (P i).total l ≤ (1 + (η - ρ) / 8) * (P (t + 1)).total l := by
      unfold total
      rw [mul_sum]
      exact sum_le_sum fun v _ =>
        not_stop_le g0.le (hno i hi le_rfl) (i5 (t + 1) v le_rfl hi) le_rfl hi
    have e2 : (P (t + 1)).total l ≤ 9 / 8 * N := by nlinarith
    nlinarith
  by_cases hst : ∃ i, t + 1 ≤ i ∧ i ≤ j ∧ Stop l (η - ρ) P t u i
  · classical
    obtain ⟨s1, s2, s3⟩ := Nat.find_spec hst
    have hmin : ∀ i', t + 1 ≤ i' → i' < Nat.find hst → ¬ Stop l (η - ρ) P t u i' :=
      fun i' a b c => Nat.find_min hst b ⟨a, by omega, c⟩
    have e1 := total_at_stop hl hρ hρη hη hq hX hW s3 (inv _ s1 (by omega) hmin)
    exact ih (T - Nat.find hst) (by omega) _ rfl (by omega) (e1.trans ht) j s2 hjT
  · exact before j htj hjT fun i' a b c => hst ⟨i', a, b, c⟩

end Core

/-! ### The lemma -/

/-- **Vertex balancing, explicit form.** Let `0 ≤ ρ < η ≤ 1`, `ε > 0` and `q ≥ 1`, let `n = |V|`,
and suppose `log (2n) / (ε n) * q ≤ (η - ρ)^4 / 1280`. Then in every legal run, after every turn,
`D v ≤ ε n` at every alive vertex `v`. -/
theorem vertex_balancing_explicit {V : Type*} [Fintype V] {η ρ ε : ℝ} (hρ : 0 ≤ ρ) (hρη : ρ < η)
    (hη : η ≤ 1) (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : lam (Fintype.card V) ε * q ≤ (η - ρ) ^ 4 / 1280)
    {T : ℕ} {P : ℕ → Position V} (H : Run (lam (Fintype.card V) ε) ρ η q T P) :
    ∀ t ≤ T, ∀ v, (P t).Alive v → (P t).D v ≤ ε * Fintype.card V := by
  intro t ht v hv
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 * (Fintype.card V : ℝ)) := Real.log_pos (by linarith)
  have hl : 0 < lam (Fintype.card V) ε := by unfold lam; positivity
  have h0 : (P 0).total (lam (Fintype.card V) ε) ≤ Fintype.card V := by
    have : ∀ v ∈ (univ : Finset V), (P 0).h (lam (Fintype.card V) ε) v ≤ 1 := by
      intro v _
      by_cases h : (P 0).Alive v
      · rw [h_alive h]
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.le (H.start v h))
      · rw [h_dead h]; exact zero_le_one
    simpa [total] using sum_le_card_nsmul _ _ _ this
  have h1 := total_lt hl hρ hρη hη hq hsmall (by linarith) H.turn (T - 0) 0 rfl (Nat.zero_le _) h0
    t (Nat.zero_le _) ht
  have h2 : (P t).h (lam (Fintype.card V) ε) v ≤ (P t).total _ :=
    single_le_sum (fun w _ => (P t).h_nonneg w) (mem_univ v)
  rw [h_alive hv] at h2
  have h3 := (Real.lt_log_iff_exp_lt (by linarith)).2 (h2.trans_lt h1)
  have h4 : lam (Fintype.card V) ε * (ε * Fintype.card V)
      = Real.log (2 * (Fintype.card V : ℝ)) := by
    unfold lam; field_simp
  rw [← h4] at h3
  exact (lt_of_mul_lt_mul_left h3 hl.le).le

/-- For fixed `ε, C` and any `ξ > 0`, the smallness condition holds for all large `n` and all
`q ≤ C √n`. -/
theorem smallness_eventually {ε C ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ C * √n → lam n ε * q ≤ ξ := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log (2 * x) / √x) Filter.atTop (nhds 0) := by
    have a := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have b : Filter.Tendsto (fun x : ℝ => Real.log 2 / √x) Filter.atTop (nhds 0) :=
      Real.tendsto_sqrt_atTop.const_div_atTop _
    have c := b.add a
    rw [add_zero] at c
    refine c.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.log_mul two_ne_zero hx.ne', Real.sqrt_eq_rpow]; ring
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (|C| / ε)
  rw [mul_zero] at h2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h2.eventually (ge_mem_nhds hξ))
  refine ⟨max n₀ 1, fun n hn q hq => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have h3 := hn₀ n ((le_max_left _ _).trans hn)
  simp only [Function.comp] at h3
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt (by linarith)
  have hl : 0 ≤ lam n ε := by
    unfold lam; have := Real.log_nonneg (show (1:ℝ) ≤ 2 * n by linarith); positivity
  refine le_trans ?_ h3
  calc lam n ε * q ≤ lam n ε * (|C| * √n) :=
        mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hs.le)) hl
    _ = |C| / ε * (Real.log (2 * n) / √n) := by
        unfold lam
        rw [show ε * (n : ℝ) = ε * (√n * √n) by rw [hsq]]
        field_simp

/-- **Vertex balancing, for large `n`.** Fix `0 ≤ ρ < η ≤ 1`, `ε > 0` and `C`. There is `n₀` such
that for every vertex set of size `n ≥ n₀`, every `1 ≤ q ≤ C √n` and every legal run, `D v ≤ ε n`
at every alive vertex `v` after every turn. -/
theorem vertex_balancing {η ρ ε : ℝ} (C : ℝ) (hρ : 0 ≤ ρ) (hρη : ρ < η) (hη : η ≤ 1)
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * √(Fintype.card V) →
      ∀ (T : ℕ) (P : ℕ → Position V), Run (lam (Fintype.card V) ε) ρ η q T P →
      ∀ t ≤ T, ∀ v, (P t).Alive v → (P t).D v ≤ ε * Fintype.card V := by
  have hξ : 0 < (η - ρ) ^ 4 / 1280 := by have := sub_pos.2 hρη; positivity
  obtain ⟨n₀, h⟩ := smallness_eventually (C := C) hε hξ
  exact ⟨n₀, fun V _ hV q hq hqC T P H =>
    vertex_balancing_explicit hρ hρη hη hε hq (h _ hV q hqC) H⟩

/-- The condition first proposed, `(1 - η) / ((1 - η/2) (1 - ρ)) < 1`, implies `ρ < η`. -/
theorem lt_of_ratio {η ρ : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hρ1 : ρ < 1)
    (h : (1 - η) / ((1 - η / 2) * (1 - ρ)) < 1) : ρ < η := by
  rw [div_lt_one (mul_pos (by linarith) (by linarith))] at h
  nlinarith

/-! ### The hypotheses can be met -/

/-- Breaker can always make his claims: from every position there is a legal sequence of `s`
claims, even exactly greedy ones, so a rule with any `ρ ≥ 0` can be followed. -/
theorem exists_claims {V : Type*} [Finite V] (l : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ)
    (P : Position V) : ∃ Q, Claims l ρ s P Q := by
  induction s generalizing P with
  | zero => exact ⟨P, .done P⟩
  | succ s ih =>
    by_cases hP : P.free = ⊥
    · exact ⟨P, .exhausted _ P hP⟩
    · obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hP
      have : Nonempty {p : V × V // P.free.Adj p.1 p.2} := ⟨⟨(a, b), hab⟩⟩
      obtain ⟨⟨⟨u, v⟩, huv⟩, hmax⟩ := Finite.exists_max
        fun p : {p : V × V // P.free.Adj p.1 p.2} => P.weight l p.1.1 p.1.2
      obtain ⟨Q, hQ⟩ := ih (P.claim u v)
      refine ⟨Q, .step u v huv (fun x y hxy => ?_) hQ⟩
      have h1 := hmax ⟨(x, y), hxy⟩
      have h2 : 0 ≤ P.weight l x y := add_nonneg (P.h_nonneg x) (P.h_nonneg y)
      simp only at h1
      nlinarith

/-- From every position with a free pair there is some legal turn. The statement does not say which
pair Maker takes or how far `D` rises. The proof builds the turn in which Maker takes `ab`, Breaker
makes up to `s` claims, and both `D a` and `D b` first rise by the full allowance `(1 - η) s`. -/
theorem exists_turn {V : Type*} [Finite V] (l : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (η : ℝ) {q s : ℕ}
    (hs : s ≤ q) (P : Position V) {a b : V} (hab : P.free.Adj a b) : ∃ Q, Turn l ρ η q P Q := by
  classical
  let P' : Position V := ⟨P.free.deleteEdges {s(a, b)},
    fun v => if v = a ∨ v = b then P.D v + (1 - η) * s else P.D v⟩
  obtain ⟨Q, hQ⟩ := exists_claims l hρ s P'
  refine ⟨Q, a, b, s, P', hs, ⟨hab, SimpleGraph.deleteEdges_le _, by simp [P'], ?_, ?_⟩, hQ⟩
  · intro v hv _; simp only [P', ite_eq_left hv]; exact le_rfl
  · intro v h1 h2 _; simp only [P', h1, h2, or_self, ite_false]; exact le_rfl

/-- A small explicit run: four vertices, all six pairs free, `D = 0`, `q = 1`, `η = 1/2`, `ρ = 0`.
Maker takes `01`, so `D 0 = D 1 = 1/2`; Breaker then claims `02`. -/
noncomputable def exampleRun : ℕ → Position (Fin 4)
  | 0 => ⟨⊤, fun _ => 0⟩
  | _ + 1 => (⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}, ![1 / 2, 1 / 2, 0, 0]⟩ :
      Position (Fin 4)).claim 0 2

/-- The explicit run is legal, all hypotheses of `vertex_balancing_explicit` hold for it (with
`ε = 20480`), and after its turn vertex `1` is alive with `D 1 = 1/2 > 0`. -/
theorem exampleRun_legal :
    Run (lam (Fintype.card (Fin 4)) 20480) 0 (1 / 2) 1 1 exampleRun ∧
    lam (Fintype.card (Fin 4)) 20480 * (1 : ℕ) ≤ ((1 / 2 : ℝ) - 0) ^ 4 / 1280 ∧
    (exampleRun 1).Alive 1 ∧ (exampleRun 1).D 1 = 1 / 2 := by
  have hlog0 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hl0 : 0 ≤ lam (Fintype.card (Fin 4)) 20480 := by
    simp only [lam, Fintype.card_fin]; norm_num; positivity
  refine ⟨⟨fun v _ => le_rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain rfl : t = 0 := by omega
    refine ⟨0, 1, 1, ⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}, ![1 / 2, 1 / 2, 0, 0]⟩,
      le_rfl, ⟨?_, SimpleGraph.deleteEdges_le _, ?_, ?_, ?_⟩, .step 0 2 ?_ ?_ (.done _)⟩
    · simp [exampleRun]
    · simp
    · rintro v (rfl | rfl) _ <;> norm_num [exampleRun]
    · intro v h0 h1 _
      fin_cases v <;> simp_all [exampleRun]
    · simp
    · generalize lam (Fintype.card (Fin 4)) 20480 = l at hl0
      set P : Position (Fin 4) :=
        ⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}, ![1 / 2, 1 / 2, 0, 0]⟩ with hP
      have a0 : P.Alive 0 := ⟨2, by simp [hP]⟩
      have a1 : P.Alive 1 := ⟨2, by simp [hP]⟩
      have a2 : P.Alive 2 := ⟨0, by simp [hP]⟩
      have a3 : P.Alive 3 := ⟨0, by simp [hP]⟩
      have e : 1 ≤ Real.exp (l * 2⁻¹) := Real.one_le_exp (by positivity)
      have h0 : P.h l 0 = Real.exp (l * 2⁻¹) := by rw [h_alive a0]; simp [hP]
      have h1 : P.h l 1 = Real.exp (l * 2⁻¹) := by rw [h_alive a1]; simp [hP]
      have h2 : P.h l 2 = 1 := by rw [h_alive a2]; simp [hP]
      have h3 : P.h l 3 = 1 := by rw [h_alive a3]; simp [hP]
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        first
        | (exfalso; revert hxy; simp [hP]; done)
        | (simp only [weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3]
           linarith)
  · have : Real.log 8 ≤ 4 := by
      have := Real.log_two_lt_d9
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
    simp only [lam, Fintype.card_fin]; norm_num
    linarith
  · exact ⟨2, by simp [exampleRun, claim]⟩
  · simp [exampleRun, claim]

end Balancing
