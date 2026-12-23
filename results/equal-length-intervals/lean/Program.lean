import Lower

/-! Finite linear programs, each a lower bound for the best ratio. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

/-- A word lists jobs, the newest first, as pairs `(d, m)`: at its release the first `d` jobs
have ended, and `m` is its weight. -/
abbrev Word := List (ℕ × ℕ)

def ended : Word → ℕ
  | [] => 0
  | x :: _ => x.1

/-- `d` never falls and never exceeds the number of earlier jobs. Weights are from 1 to `B`. -/
def Legal (B : ℕ) : Word → Prop
  | [] => True
  | x :: u => Legal B u ∧ ended u ≤ x.1 ∧ x.1 ≤ u.length ∧ 1 ≤ x.2 ∧ x.2 ≤ B

/-- The largest weight of a schedule: without the newest job, or with it after the first `d`. -/
def opt : Word → ℕ
  | [] => 0
  | x :: u => max (opt u) (opt (u.drop (u.length - x.1)) + x.2)
termination_by u => u.length
decreasing_by all_goals simp

/-- Weight of job `p`, counted from the oldest. -/
def wt : Word → ℕ → ℕ
  | [], _ => 0
  | x :: u, p => if p < u.length then wt u p else x.2

/-- A solution of value `s` of the linear program for legal words of length at most `N`.
After the word `u`, job `p` runs or has been completed with probability `H u p / s`. -/
def Solvable (B N : ℕ) (s : ℝ) : Prop :=
  ∃ H : Word → ℕ → ℝ, (∀ u p, 0 ≤ H u p) ∧
    ∀ x u, Legal B (x :: u) → (x :: u).length ≤ N →
      (∀ p < u.length, H (x :: u) p ≤ H u p) ∧
      (∀ p < x.1, H (x :: u) p = H u p) ∧
      ∑ p ∈ Finset.Ico x.1 (u.length + 1), H (x :: u) p ≤ s ∧
      (opt (x :: u) : ℝ) ≤ ∑ p ∈ Finset.range (u.length + 1), wt (x :: u) p * H (x :: u) p

/-- Release times that realize a word. -/
def newTime (t : ℕ → ℝ) (n d : ℕ) : ℝ :=
  let lo := max (if 0 < n then t (n-1) else 0) (if 0 < d then t (d-1) + 1 else 0)
  if d < n then (lo + (t d + 1))/2 else lo + 1

def times : Word → ℕ → ℝ
  | [], _ => 0
  | x :: u, p => if p < u.length then times u p else newTime (times u) u.length x.1

theorem times_old {x : ℕ × ℕ} {u : Word} {p : ℕ} (h : p < u.length) :
    times (x :: u) p = times u p := by simp [times, h]
theorem times_new {x : ℕ × ℕ} {u : Word} :
    times (x :: u) u.length = newTime (times u) u.length x.1 := by simp [times]
theorem wt_old {x : ℕ × ℕ} {u : Word} {p : ℕ} (h : p < u.length) :
    wt (x :: u) p = wt u p := by simp [wt, h]
theorem wt_new {x : ℕ × ℕ} {u : Word} : wt (x :: u) u.length = x.2 := by simp [wt]

/-- What the release times satisfy. -/
theorem times_spec {B : ℕ} : ∀ u : Word, Legal B u →
    (∀ p, 0 ≤ times u p) ∧ (∀ p q, p < q → q < u.length → times u p < times u q) ∧
    ∀ p < u.length, (p < ended u → times u p + 1 ≤ times u (u.length - 1)) ∧
      (ended u ≤ p → times u (u.length - 1) < times u p + 1)
  | [], _ => ⟨fun _ => le_rfl, fun p q _ h => absurd h (Nat.not_lt_zero q),
      fun p h => absurd h (Nat.not_lt_zero p)⟩
  | x :: u, h => by
    obtain ⟨hu, hd, hl, -, -⟩ := h
    obtain ⟨h0, h1, h2⟩ := times_spec u hu
    set n := u.length with hn
    set t := times u
    set T := newTime t n x.1 with hT
    -- the new time follows every earlier release and the end of the first `d` jobs
    have lohi : x.1 < n → max (if 0 < n then t (n-1) else 0)
        (if 0 < x.1 then t (x.1-1) + 1 else 0) < t x.1 + 1 := by
      intro hx
      refine max_lt ?_ ?_
      · rw [ite_eq_left (by omega)]; exact (h2 x.1 hx).2 hd
      · split_ifs with c
        · linarith [h1 (x.1-1) x.1 (by omega) hx]
        · linarith [h0 x.1]
    have key : max (if 0 < n then t (n-1) else 0) (if 0 < x.1 then t (x.1-1) + 1 else 0) < T ∧
        (x.1 < n → T < t x.1 + 1) := by
      rw [hT]; unfold newTime
      by_cases hx : x.1 < n
      · have := lohi hx
        simp only [hx, ite_true]
        constructor
        · linarith
        · intro _; linarith
      · simp only [hx, ite_false]
        exact ⟨by linarith, fun h => absurd h (not_false)⟩
    obtain ⟨k1, k2⟩ := key
    have l1 : ∀ p < n, t p < T := by
      intro p hp
      have a : t p ≤ t (n-1) := by
        rcases Nat.lt_or_ge p (n-1) with c | c
        · exact (h1 p (n-1) c (by omega)).le
        · rw [show p = n-1 by omega]
      have := lt_of_le_of_lt (le_max_left _ _) k1
      rw [ite_eq_left (by omega)] at this; linarith
    have l2 : ∀ p < x.1, t p + 1 ≤ T := by
      intro p hp
      have a : t p ≤ t (x.1-1) := by
        rcases Nat.lt_or_ge p (x.1-1) with c | c
        · exact (h1 p (x.1-1) c (by omega)).le
        · rw [show p = x.1-1 by omega]
      have := lt_of_le_of_lt (le_max_right _ _) k1
      rw [ite_eq_left (by omega)] at this; linarith
    have T0 : 0 ≤ T := by
      rcases Nat.eq_zero_or_pos n with c | c
      · have := lt_of_le_of_lt (le_max_left _ _) k1
        rw [ite_eq_right (by omega)] at this; exact this.le
      · linarith [l1 0 c, h0 0]
    have e : ∀ p, times (x :: u) p = if p < n then t p else T := fun p => by
      simp only [times]; rfl
    have len : (x :: u).length = n + 1 := rfl
    refine ⟨fun p => ?_, fun p q hpq hq => ?_, fun p hp => ?_⟩
    · rw [e]; split_ifs
      · exact h0 p
      · exact T0
    · rw [len] at hq
      rw [e, e, ite_eq_left (by omega : p < n)]
      split_ifs with c
      · exact h1 p q hpq c
      · exact l1 p (by omega)
    · rw [len] at hp ⊢
      rw [e, e, Nat.add_sub_cancel, ite_eq_right (lt_irrefl n)]
      constructor
      · intro hp'
        have hp' : p < x.1 := hp'
        rw [ite_eq_left (by omega : p < n)]; exact l2 p hp'
      · intro hp'
        have hp' : x.1 ≤ p := hp'
        split_ifs with c
        · have : t x.1 ≤ t p := by
            rcases hp'.eq_or_lt with c' | c'
            · rw [c']
            · exact (h1 x.1 p c' c).le
          linarith [k2 (by omega)]
        · linarith

theorem drop_len {u : Word} {d : ℕ} (h : d ≤ u.length) : (u.drop (u.length - d)).length = d := by
  rw [List.length_drop]; omega

theorem legal_drop {B : ℕ} : ∀ (u : Word) (k : ℕ), Legal B u → Legal B (u.drop k)
  | _, 0, h => h
  | [], _+1, _ => trivial
  | _ :: u, k+1, h => legal_drop u k h.1

theorem old_drop {α : Type} (f : Word → ℕ → α)
    (hf : ∀ x u p, p < u.length → f (x :: u) p = f u p) :
    ∀ (u : Word) (k p : ℕ), p < (u.drop k).length → f (u.drop k) p = f u p
  | _, 0, _, _ => rfl
  | [], _+1, _, _ => by simp
  | x :: u, k+1, p, h => by
    rw [List.drop_succ_cons] at h ⊢
    rw [old_drop f hf u k p h, hf]
    rw [List.length_drop] at h; omega

theorem wt_pos {B : ℕ} : ∀ (u : Word), Legal B u → ∀ p, 0 ≤ (wt u p : ℝ) := fun _ _ _ =>
  Nat.cast_nonneg _

/-- The number `opt u` is the weight of a schedule. -/
theorem opt_schedule {B : ℕ} : ∀ (n : ℕ) (u : Word), u.length = n → Legal B u →
    ∃ I : Finset ℕ, (∀ i ∈ I, i < u.length) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → times u i + 1 ≤ times u j) ∧ ∑ i ∈ I, wt u i = opt u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    match u with
    | [] => exact ⟨∅, by simp, by simp, by simp [opt]⟩
    | x :: u =>
      have hu' := hu
      obtain ⟨h1, -, h3, -, -⟩ := hu'
      rw [opt]
      rcases le_total (opt (u.drop (u.length - x.1)) + x.2) (opt u) with c | c
      · rw [max_eq_left c]
        obtain ⟨I, a1, a2, a3⟩ := ih u.length (by simp at hn; omega) u rfl h1
        refine ⟨I, fun i hi => by have := a1 i hi; simp; omega, fun i hi j hj hij => ?_, ?_⟩
        · rw [times_old (a1 i hi), times_old (a1 j hj)]; exact a2 i hi j hj hij
        · rw [← a3]; exact Finset.sum_congr rfl fun i hi => wt_old (a1 i hi)
      · rw [max_eq_right c]
        have hlen := drop_len h3
        obtain ⟨I, a1, a2, a3⟩ := ih x.1 (by simp at hn; omega) _ hlen (legal_drop u _ h1)
        rw [hlen] at a1
        have ou : ∀ i ∈ I, i < u.length := fun i hi => (a1 i hi).trans_le h3
        have ot : ∀ i ∈ I, times (u.drop (u.length - x.1)) i = times (x :: u) i := fun i hi => by
          rw [old_drop times (fun _ _ _ h => times_old h) u _ i (by rw [hlen]; exact a1 i hi),
            times_old (ou i hi)]
        have ow : ∀ i ∈ I, wt (u.drop (u.length - x.1)) i = wt (x :: u) i := fun i hi => by
          rw [old_drop wt (fun _ _ _ h => wt_old h) u _ i (by rw [hlen]; exact a1 i hi),
            wt_old (ou i hi)]
        have nm : u.length ∉ I := fun h => lt_irrefl _ (ou _ h)
        have spec := (times_spec (x :: u) hu).2.2
        refine ⟨insert u.length I, fun i hi => ?_, fun i hi j hj hij => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · simp
          · have := ou i hi; simp; omega
        · rcases Finset.mem_insert.1 hi with hi' | hi' <;>
            rcases Finset.mem_insert.1 hj with hj' | hj'
          · omega
          · have := ou j hj'; omega
          · have := (spec i (by have := ou i hi'; simp; omega)).1 (a1 i hi')
            rw [hj']; simpa using this
          · rw [← ot i hi', ← ot j hj']; exact a2 i hi' j hj' hij
        · rw [Finset.sum_insert nm, wt_new, ← Finset.sum_congr rfl ow, a3, add_comm]

/-- The number `d` of job `q`, counted from the oldest. -/
def gap : Word → ℕ → ℕ
  | [], _ => 0
  | x :: u, q => if q < u.length then gap u q else x.1

theorem gap_old {x : ℕ × ℕ} {u : Word} {q : ℕ} (h : q < u.length) :
    gap (x :: u) q = gap u q := by simp [gap, h]
theorem gap_new {x : ℕ × ℕ} {u : Word} : gap (x :: u) u.length = x.1 := by simp [gap]

/-- For the release times `times u`, exactly the first `gap u j` jobs have ended when job `j`
is released. -/
theorem times_gap {B : ℕ} : ∀ u : Word, Legal B u → ∀ i j, i < j → j < u.length →
    (times u i + 1 ≤ times u j ↔ i < gap u j)
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: u, hu, i, j, hij, hj => by
    rcases Nat.lt_or_ge j u.length with c | c
    · rw [times_old c, times_old (hij.trans c), gap_old c]
      exact times_gap u hu.1 i j hij c
    · have e : j = u.length := by simp at hj; omega
      subst e
      have s := (times_spec (x :: u) hu).2.2 i (by simp; omega)
      simp only [ended, List.length_cons, Nat.add_sub_cancel] at s
      rw [gap_new]
      exact ⟨fun h => by by_contra! c'; linarith [s.2 c'], s.1⟩

/-- No set of jobs without conflicts has a larger weight than `opt u`. -/
theorem opt_max {B : ℕ} : ∀ (n : ℕ) (u : Word), u.length = n → Legal B u →
    ∀ I : Finset ℕ, (∀ i ∈ I, i < u.length) → (∀ i ∈ I, ∀ j ∈ I, i < j → i < gap u j) →
      ∑ i ∈ I, wt u i ≤ opt u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu I a1 a2
    match u with
    | [] =>
      have : I = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using a1 i hi
      simp [this]
    | x :: u =>
      obtain ⟨h1, -, h3, -, -⟩ := hu
      rw [opt]
      by_cases c : u.length ∈ I
      · refine le_trans ?_ (le_max_right _ _)
        have hlen := drop_len h3
        have lt : ∀ i ∈ I.erase u.length, i < x.1 := fun i hi => by
          obtain ⟨h, h'⟩ := Finset.mem_erase.1 hi
          have := a1 i h'
          have := a2 i h' _ c (by simp at this; omega)
          rwa [gap_new] at this
        have ou : ∀ i ∈ I.erase u.length, i < u.length := fun i hi => (lt i hi).trans_le h3
        have := ih x.1 (by simp at hn; omega) (u.drop (u.length - x.1)) hlen (legal_drop u _ h1)
          (I.erase u.length) (fun i hi => by rw [hlen]; exact lt i hi) fun i hi j hj hij => by
            rw [old_drop gap (fun _ _ _ h => gap_old h) u _ j (by rw [hlen]; exact lt j hj),
              ← gap_old (x := x) (ou j hj)]
            exact a2 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
        rw [← Finset.sum_erase_add _ _ c, wt_new]
        refine Nat.add_le_add_right (le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) this) _
        rw [old_drop wt (fun _ _ _ h => wt_old h) u _ i (by rw [hlen]; exact lt i hi),
          wt_old (ou i hi)]
      · refine le_trans ?_ (le_max_left _ _)
        have ou : ∀ i ∈ I, i < u.length := fun i hi => by
          have := a1 i hi
          have : i ≠ u.length := fun e => c (e ▸ hi)
          simp at *; omega
        rw [Finset.sum_congr rfl fun i hi => wt_old (ou i hi)]
        refine ih u.length (by simp at hn; omega) u rfl h1 I ou fun i hi j hj hij => ?_
        rw [← gap_old (x := x) (ou j hj)]; exact a2 i hi j hj hij

/-- The number `opt u` is the optimum. Let `t` be any release times for which the word `u` stands:
job `i` has had time to end at the release of job `j` just if it is one of the first `gap u j`.
Then `opt u` is the largest weight of a set of jobs without conflicts. -/
theorem opt_greatest {B : ℕ} {u : Word} (hu : Legal B u) (t : ℕ → ℝ)
    (ht : ∀ i j, i < j → j < u.length → (t i + 1 ≤ t j ↔ i < gap u j)) :
    IsGreatest {m | ∃ I : Finset ℕ, (∀ i ∈ I, i < u.length) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → t i + 1 ≤ t j) ∧ ∑ i ∈ I, wt u i = m} (opt u) := by
  constructor
  · obtain ⟨I, a1, a2, a3⟩ := opt_schedule _ u rfl hu
    exact ⟨I, a1, fun i hi j hj hij => (ht i j hij (a1 j hj)).2
      ((times_gap u hu i j hij (a1 j hj)).1 (a2 i hi j hj hij)), a3⟩
  · rintro m ⟨I, a1, a2, rfl⟩
    exact opt_max _ u rfl hu I a1 fun i hi j hj hij => (ht i j hij (a1 j hj)).1 (a2 i hi j hj hij)

/-- Every algorithm that is competitive on inputs with distinct release times solves every program. -/
theorem Competitive.solvable {c : ℝ} (h : Competitive Distinct c) (B N : ℕ) : Solvable B N c := by
  obtain ⟨M, G⟩ := h.game
  let W : Word → ℕ → ℝ := fun u p => wt u p
  refine ⟨fun u p => M (times u) (W u) u.length p, fun u p => G.nonneg _ _ _ _, ?_⟩
  intro x u hu _
  have spec := times_spec (x :: u) hu
  have hl : x.1 ≤ u.length := hu.2.2.1
  have ag : ∀ k < u.length, times (x :: u) k = times u k ∧ W (x :: u) k = W u k :=
    fun k hk => ⟨times_old hk, by simp only [W, wt_old hk]⟩
  have O : Strict (times (x :: u)) (u.length + 1) := ⟨spec.1, spec.2.1⟩
  have s2 : ∀ p < u.length + 1, (p < x.1 → times (x :: u) p + 1 ≤ times (x :: u) u.length) ∧
      (x.1 ≤ p → times (x :: u) u.length < times (x :: u) p + 1) := spec.2.2
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, ?_⟩
  · change M _ _ (u.length + 1) p ≤ M (times u) (W u) u.length p
    rw [← G.congr ag]; exact G.anti hp (by omega)
  · change M _ _ (u.length + 1) p = M (times u) (W u) u.length p
    rw [← G.congr ag]
    refine G.frozen (by omega) (by omega) fun j h1 h2 => ?_
    rw [show j = u.length by omega]; exact (s2 p (by omega)).1 hp
  · refine G.cap (n := u.length + 1) _ (fun i hi => (Finset.mem_Ico.1 hi).2) fun i hi j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact (O.mono j u.length (by omega) (by omega)).trans_lt ((s2 i h2).2 h1)
  · obtain ⟨I, a1, a2, a3⟩ := opt_schedule _ (x :: u) rfl hu
    rw [← a3, Nat.cast_sum]
    exact G.cover O (fun i => Nat.cast_nonneg _) I a1 a2

end
end IntervalScheduling
