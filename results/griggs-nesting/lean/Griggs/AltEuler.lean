import Griggs.FiniteUtil

/-!
# Alternating-Path Decomposition & Balanced Eulerian Orientation

Pure Lean 4 core (zero external dependencies) formalizing the two combinatorial
building blocks for Theorems 5 and 6 (`thm:twoflow` and `thm:eulerian`):

1. **Alternating-path / cycle decomposition** of two injective matchings
   `M0, M1 : Fin r1 → Fin r2`, including path-start switching (`alternating_switch_paths`)
   and single-path suffix switching (`alternating_switch_suffix`).
2. **Balanced Eulerian orientation** (`balanced_eulerian_orientation`): every finite
   undirected multigraph (possibly with loops) admits an orientation with
   `|inDeg(v) - outDeg(v)| ≤ 1` at every vertex `v`.
-/

namespace Griggs

open Classical

/-! ## Part 1: Alternating-Path / Cycle Decomposition -/

section AltDecomp

variable {r1 r2 : Nat} (M0 M1 : Fin r1 → Fin r2)

/-- Forward alternating step: from `u ∈ L_1`, follow `M1 u` to the unique `u'` with `M0 u' = M1 u`. -/
noncomputable def altFwd (u : Fin r1) : Option (Fin r1) :=
  if h : ∃ u', M0 u' = M1 u then some (Classical.choose h) else none

/-- Backward alternating step: from `u ∈ L_1`, follow `M0 u` to the unique `u'` with `M1 u' = M0 u`. -/
noncomputable def altBwd (u : Fin r1) : Option (Fin r1) :=
  if h : ∃ u', M1 u' = M0 u then some (Classical.choose h) else none

/-- `n`-step forward iteration of `altFwd`. -/
noncomputable def altIterFwd : Nat → Fin r1 → Option (Fin r1)
  | 0, u => some u
  | n + 1, u => (altIterFwd n u).bind (altFwd M0 M1)

/-- `n`-step backward iteration of `altBwd`. -/
noncomputable def altIterBwd : Nat → Fin r1 → Option (Fin r1)
  | 0, u => some u
  | n + 1, u => (altIterBwd n u).bind (altBwd M0 M1)

theorem altFwd_eq_some_iff (hM0 : ∀ a b, M0 a = M0 b → a = b) (u u' : Fin r1) :
    altFwd M0 M1 u = some u' ↔ M0 u' = M1 u := by
  unfold altFwd
  constructor
  · intro h
    by_cases hex : ∃ w, M0 w = M1 u
    · simp only [hex, dite_true, Option.some.injEq] at h
      rw [← h]; exact Classical.choose_spec hex
    · simp only [hex, dite_false] at h; cases h
  · intro heq
    have hex : ∃ w, M0 w = M1 u := ⟨u', heq⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact hM0 _ _ ((Classical.choose_spec hex).trans heq.symm)

theorem altBwd_eq_some_iff (hM1 : ∀ a b, M1 a = M1 b → a = b) (u' u : Fin r1) :
    altBwd M0 M1 u' = some u ↔ M1 u = M0 u' := by
  unfold altBwd
  constructor
  · intro h
    by_cases hex : ∃ w, M1 w = M0 u'
    · simp only [hex, dite_true, Option.some.injEq] at h
      rw [← h]; exact Classical.choose_spec hex
    · simp only [hex, dite_false] at h; cases h
  · intro heq
    have hex : ∃ w, M1 w = M0 u' := ⟨u, heq⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact hM1 _ _ ((Classical.choose_spec hex).trans heq.symm)

theorem altFwd_iff_altBwd (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u u' : Fin r1) :
    altFwd M0 M1 u = some u' ↔ altBwd M0 M1 u' = some u := by
  rw [altFwd_eq_some_iff M0 M1 hM0, altBwd_eq_some_iff M0 M1 hM1, eq_comm]

theorem altFwd_eq_none_iff (u : Fin r1) :
    altFwd M0 M1 u = none ↔ ∀ u', M0 u' ≠ M1 u := by
  unfold altFwd
  by_cases hex : ∃ u', M0 u' = M1 u
  · simp only [hex, dite_true, reduceCtorEq, false_iff, not_forall, not_not]
  · simp only [hex, dite_false, true_iff]; intro u' h; exact hex ⟨u', h⟩

theorem altBwd_eq_none_iff (u : Fin r1) :
    altBwd M0 M1 u = none ↔ ∀ u', M1 u' ≠ M0 u := by
  unfold altBwd
  by_cases hex : ∃ u', M1 u' = M0 u
  · simp only [hex, dite_true, reduceCtorEq, false_iff, not_forall, not_not]
  · simp only [hex, dite_false, true_iff]; intro u' h; exact hex ⟨u', h⟩

theorem altIterFwd_add (a b : Nat) (u : Fin r1) :
    altIterFwd M0 M1 (a + b) u = (altIterFwd M0 M1 a u).bind (altIterFwd M0 M1 b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, altIterFwd]
    cases altIterFwd M0 M1 a u <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    change (altIterFwd M0 M1 (a + b) u).bind (altFwd M0 M1) = _
    rw [ih]
    cases altIterFwd M0 M1 a u <;> rfl

theorem altIterBwd_add (a b : Nat) (u : Fin r1) :
    altIterBwd M0 M1 (a + b) u = (altIterBwd M0 M1 a u).bind (altIterBwd M0 M1 b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, altIterBwd]
    cases altIterBwd M0 M1 a u <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    change (altIterBwd M0 M1 (a + b) u).bind (altBwd M0 M1) = _
    rw [ih]
    cases altIterBwd M0 M1 a u <;> rfl

theorem altIterFwd_iff_altIterBwd (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (n : Nat) (u v : Fin r1) :
    altIterFwd M0 M1 n u = some v ↔ altIterBwd M0 M1 n v = some u := by
  induction n generalizing u v with
  | zero => simp [altIterFwd, altIterBwd, eq_comm]
  | succ n ih =>
    constructor
    · intro h
      change (altIterFwd M0 M1 n u).bind (altFwd M0 M1) = some v at h
      cases hprev : altIterFwd M0 M1 n u with
      | none => rw [hprev] at h; cases h
      | some w =>
        rw [hprev] at h
        change altFwd M0 M1 w = some v at h
        have hb1 : altBwd M0 M1 v = some w := (altFwd_iff_altBwd M0 M1 hM0 hM1 w v).mp h
        have hbn : altIterBwd M0 M1 n w = some u := (ih u w).mp hprev
        have hstep : altIterBwd M0 M1 (1 + n) v = some u := by
          rw [altIterBwd_add, show altIterBwd M0 M1 1 v = some w from hb1]; exact hbn
        rwa [Nat.add_comm] at hstep
    · intro h
      have h' : altIterBwd M0 M1 (1 + n) v = some u := by rwa [Nat.add_comm]
      rw [altIterBwd_add] at h'
      cases hb1 : altBwd M0 M1 v with
      | none =>
        have : altIterBwd M0 M1 1 v = none := hb1
        rw [this] at h'; cases h'
      | some w =>
        have : altIterBwd M0 M1 1 v = some w := hb1
        rw [this] at h'
        have hf1 : altFwd M0 M1 w = some v := (altFwd_iff_altBwd M0 M1 hM0 hM1 w v).mpr hb1
        have hfn : altIterFwd M0 M1 n u = some w := (ih u w).mpr h'
        change (altIterFwd M0 M1 n u).bind (altFwd M0 M1) = some v
        rw [hfn]; exact hf1

theorem altIterFwd_none_mono {n m : Nat} (hnm : n ≤ m) (u : Fin r1)
    (hn : altIterFwd M0 M1 n u = none) :
    altIterFwd M0 M1 m u = none := by
  have heq : m = n + (m - n) := by omega
  rw [heq, altIterFwd_add, hn]; rfl

theorem altIterBwd_none_mono {n m : Nat} (hnm : n ≤ m) (u : Fin r1)
    (hn : altIterBwd M0 M1 n u = none) :
    altIterBwd M0 M1 m u = none := by
  have heq : m = n + (m - n) := by omega
  rw [heq, altIterBwd_add, hn]; rfl

/-- Any alternating path starting at `u0` (`altBwd u0 = none`) terminates strictly before `r1` steps. -/
theorem altIterFwd_r1_none_of_start (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (hstart : altBwd M0 M1 u0 = none) :
    altIterFwd M0 M1 r1 u0 = none := by
  apply Classical.byContradiction
  intro hne
  have hall_some : ∀ i : Fin (r1 + 1), ∃ w, altIterFwd M0 M1 i.val u0 = some w := by
    intro i
    cases hi : altIterFwd M0 M1 i.val u0 with
    | none => exact (hne (altIterFwd_none_mono M0 M1 (by omega) u0 hi)).elim
    | some w => exact ⟨w, rfl⟩
  let f : Fin (r1 + 1) → Fin r1 := fun i => Classical.choose (hall_some i)
  have hf : ∀ i, altIterFwd M0 M1 i.val u0 = some (f i) := fun i => Classical.choose_spec (hall_some i)
  rcases pigeonhole f (Nat.lt_succ_self r1) with ⟨i, j, hij, hfeq⟩
  -- WLOG `i.val < j.val`
  have hlt_case : ∀ a b : Fin (r1 + 1), a.val < b.val → f a = f b → False := by
    intro a b hab hfab
    let d := b.val - a.val
    have hd1 : 1 ≤ d := by omega
    have hb_eq : b.val = d + a.val := by omega
    have ha_s : altIterFwd M0 M1 a.val u0 = some (f a) := hf a
    have hb_s : altIterFwd M0 M1 (d + a.val) u0 = some (f a) := by rw [← hb_eq, hfab]; exact hf b
    rw [altIterFwd_add] at hb_s
    cases hd_s : altIterFwd M0 M1 d u0 with
    | none => rw [hd_s] at hb_s; cases hb_s
    | some w =>
      rw [hd_s] at hb_s
      have hba1 : altIterBwd M0 M1 a.val (f a) = some u0 :=
        (altIterFwd_iff_altIterBwd M0 M1 hM0 hM1 a.val u0 (f a)).mp ha_s
      have hba2 : altIterBwd M0 M1 a.val (f a) = some w :=
        (altIterFwd_iff_altIterBwd M0 M1 hM0 hM1 a.val w (f a)).mp hb_s
      have hwu : w = u0 := Option.some.inj (hba2.symm.trans hba1)
      rw [hwu] at hd_s
      have hd_eq : d = (d - 1) + 1 := by omega
      rw [hd_eq] at hd_s
      change (altIterFwd M0 M1 (d - 1) u0).bind (altFwd M0 M1) = some u0 at hd_s
      cases hdm : altIterFwd M0 M1 (d - 1) u0 with
      | none => rw [hdm] at hd_s; cases hd_s
      | some z =>
        rw [hdm] at hd_s
        have hbz : altBwd M0 M1 u0 = some z := (altFwd_iff_altBwd M0 M1 hM0 hM1 z u0).mp hd_s
        rw [hstart] at hbz; cases hbz
  by_cases h : i.val < j.val
  · exact hlt_case i j h hfeq
  · exact hlt_case j i (by
      have hne' : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      omega) hfeq.symm

/-- Dual: any alternating path ending at `u1` (`altFwd u1 = none`) starts strictly before `r1` backward steps. -/
theorem altIterBwd_r1_none_of_end (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u1 : Fin r1) (hend : altFwd M0 M1 u1 = none) :
    altIterBwd M0 M1 r1 u1 = none := by
  have h1 := altIterFwd_r1_none_of_start M1 M0 hM1 hM0 u1 (by
    rw [altBwd_eq_none_iff]; rw [altFwd_eq_none_iff] at hend; exact hend)
  have heq : ∀ n u, altIterBwd M0 M1 n u = altIterFwd M1 M0 n u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      change (altIterBwd M0 M1 n u).bind (altBwd M0 M1) = (altIterFwd M1 M0 n u).bind (altFwd M1 M0)
      rw [ih u]
      cases altIterFwd M1 M0 n u with
      | none => rfl
      | some w => rfl
  rw [heq]; exact h1

/-- Predicate: `u` lies on an alternating path (equivalently, reaches a path start backwards). -/
def altOnPath (u : Fin r1) : Prop :=
  ∃ n u0, altIterBwd M0 M1 n u = some u0 ∧ altBwd M0 M1 u0 = none

theorem altOnPath_unique_start (_hM0 : ∀ a b, M0 a = M0 b → a = b) (_hM1 : ∀ a b, M1 a = M1 b → a = b)
    {u u0 u0' : Fin r1} {n1 n2 : Nat}
    (h1 : altIterBwd M0 M1 n1 u = some u0) (hs1 : altBwd M0 M1 u0 = none)
    (h2 : altIterBwd M0 M1 n2 u = some u0') (hs2 : altBwd M0 M1 u0' = none) :
    n1 = n2 ∧ u0 = u0' := by
  have hle_case : ∀ {a b : Nat} {ua ub : Fin r1}, a ≤ b →
      altIterBwd M0 M1 a u = some ua → altBwd M0 M1 ua = none →
      altIterBwd M0 M1 b u = some ub → a = b ∧ ua = ub := by
    intro a b ua ub hab ha hsa hb
    have hbeq : b = a + (b - a) := by omega
    rw [hbeq, altIterBwd_add, ha] at hb
    by_cases h0 : b - a = 0
    · rw [h0] at hb
      have heq : ua = ub := Option.some.inj hb
      exact ⟨by omega, heq⟩
    · have hba : b - a = 1 + (b - a - 1) := by omega
      rw [hba] at hb
      change altIterBwd M0 M1 (1 + (b - a - 1)) ua = some ub at hb
      rw [altIterBwd_add] at hb
      have h1none : altIterBwd M0 M1 1 ua = none := hsa
      rw [h1none] at hb; cases hb
  by_cases h : n1 ≤ n2
  · exact hle_case h h1 hs1 h2
  · have := hle_case (by omega) h2 hs2 h1
    exact ⟨this.1.symm, this.2.symm⟩

theorem altOnPath_of_fwd (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    {u u' : Fin r1} (hf : altFwd M0 M1 u = some u') :
    altOnPath M0 M1 u ↔ altOnPath M0 M1 u' := by
  have hb : altBwd M0 M1 u' = some u := (altFwd_iff_altBwd M0 M1 hM0 hM1 u u').mp hf
  constructor
  · rintro ⟨n, u0, hn, hs⟩
    refine ⟨1 + n, u0, ?_, hs⟩
    rw [altIterBwd_add, show altIterBwd M0 M1 1 u' = some u from hb]; exact hn
  · rintro ⟨n, u0, hn, hs⟩
    cases n with
    | zero =>
      simp only [altIterBwd, Option.some.injEq] at hn
      rw [← hn, hb] at hs; cases hs
    | succ n' =>
      rw [Nat.add_comm, altIterBwd_add, show altIterBwd M0 M1 1 u' = some u from hb] at hn
      exact ⟨n', u0, hn, hs⟩

/-- Unique path start of any `u` with `altOnPath u` (arbitrary outside `altOnPath`). -/
noncomputable def altStartOf (u : Fin r1) : Fin r1 :=
  if h : altOnPath M0 M1 u then Classical.choose (Classical.choose_spec h) else u

theorem altStartOf_spec (u : Fin r1) (h : altOnPath M0 M1 u) :
    ∃ n, altIterBwd M0 M1 n u = some (altStartOf M0 M1 u) ∧ altBwd M0 M1 (altStartOf M0 M1 u) = none := by
  unfold altStartOf; simp only [h, dite_true]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h)⟩

theorem altStartOf_eq_of_bwd (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    {u u0 : Fin r1} {n : Nat}
    (hb : altIterBwd M0 M1 n u = some u0) (hs : altBwd M0 M1 u0 = none) :
    altStartOf M0 M1 u = u0 := by
  have hop : altOnPath M0 M1 u := ⟨n, u0, hb, hs⟩
  rcases altStartOf_spec M0 M1 u hop with ⟨m, hm, hms⟩
  exact (altOnPath_unique_start M0 M1 hM0 hM1 hm hms hb hs).2

theorem altStartOf_fwd_eq (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    {u u' : Fin r1} (hf : altFwd M0 M1 u = some u') (hu : altOnPath M0 M1 u) :
    altStartOf M0 M1 u' = altStartOf M0 M1 u := by
  have hb : altBwd M0 M1 u' = some u := (altFwd_iff_altBwd M0 M1 hM0 hM1 u u').mp hf
  rcases altStartOf_spec M0 M1 u hu with ⟨n, hn, hns⟩
  apply altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 1 + n) _ hns
  rw [altIterBwd_add, show altIterBwd M0 M1 1 u' = some u from hb]; exact hn

/-- Every path start `u0` has a unique endpoint `u1` with `altFwd u1 = none` and `altIterFwd m u0 = some u1`. -/
theorem altPath_exists_end (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (hstart : altBwd M0 M1 u0 = none) :
    ∃ m u1, altIterFwd M0 M1 m u0 = some u1 ∧ altFwd M0 M1 u1 = none := by
  have hr1 : altIterFwd M0 M1 r1 u0 = none := altIterFwd_r1_none_of_start M0 M1 hM0 hM1 u0 hstart
  have haux : ∀ k : Nat, altIterFwd M0 M1 k u0 = none →
      ∃ m u1, m < k ∧ altIterFwd M0 M1 m u0 = some u1 ∧ altFwd M0 M1 u1 = none := by
    intro k; induction k with
    | zero => intro h; cases h
    | succ k ih =>
      intro hk
      cases hprev : altIterFwd M0 M1 k u0 with
      | none =>
        rcases ih hprev with ⟨m, u1, hmk, hm, hend⟩
        exact ⟨m, u1, by omega, hm, hend⟩
      | some w =>
        change (altIterFwd M0 M1 k u0).bind (altFwd M0 M1) = none at hk
        rw [hprev] at hk
        exact ⟨k, w, Nat.lt_succ_self k, hprev, hk⟩
  rcases haux r1 hr1 with ⟨m, u1, _, hm, hend⟩
  exact ⟨m, u1, hm, hend⟩

/-- Dual: every path end `u1` (`altFwd u1 = none`) lies on a path (`altOnPath u1`). -/
theorem altOnPath_of_end (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u1 : Fin r1) (hend : altFwd M0 M1 u1 = none) :
    altOnPath M0 M1 u1 := by
  have hr1 := altIterBwd_r1_none_of_end M0 M1 hM0 hM1 u1 hend
  have haux : ∀ k : Nat, altIterBwd M0 M1 k u1 = none → altOnPath M0 M1 u1 := by
    intro k; induction k with
    | zero => intro h; cases h
    | succ k ih =>
      intro hk
      cases hprev : altIterBwd M0 M1 k u1 with
      | none => exact ih hprev
      | some w =>
        change (altIterBwd M0 M1 k u1).bind (altBwd M0 M1) = none at hk
        rw [hprev] at hk
        exact ⟨k, w, hprev, hk⟩
  exact haux r1 hr1

/-- Length `m` of the path starting at `u0` (when `altBwd u0 = none`). -/
noncomputable def altPathLen (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (hstart : altBwd M0 M1 u0 = none) : Nat :=
  Classical.choose (altPath_exists_end M0 M1 hM0 hM1 u0 hstart)

/-- Endpoint `u1` of the path starting at `u0` (when `altBwd u0 = none`). -/
noncomputable def altPathEnd (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (hstart : altBwd M0 M1 u0 = none) : Fin r1 :=
  Classical.choose (Classical.choose_spec (altPath_exists_end M0 M1 hM0 hM1 u0 hstart))

theorem altPathEnd_spec (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (hstart : altBwd M0 M1 u0 = none) :
    altIterFwd M0 M1 (altPathLen M0 M1 hM0 hM1 u0 hstart) u0 = some (altPathEnd M0 M1 hM0 hM1 u0 hstart) ∧
    altFwd M0 M1 (altPathEnd M0 M1 hM0 hM1 u0 hstart) = none :=
  Classical.choose_spec (Classical.choose_spec (altPath_exists_end M0 M1 hM0 hM1 u0 hstart))

/-- **Path-start switching (for `thm:eulerian`):**
    Choosing `M1` on all vertices of paths whose start satisfies `Flip`, and `M0` on all other
    vertices (cycles and unflipped paths), produces an injective matching `M : Fin r1 → Fin r2`. -/
theorem alternating_switch_paths (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (Flip : Fin r1 → Prop) :
    let M : Fin r1 → Fin r2 := fun u =>
      if altOnPath M0 M1 u ∧ Flip (altStartOf M0 M1 u) then M1 u else M0 u
    ∀ u v : Fin r1, M u = M v → u = v := by
  intro M u v huv
  by_cases hu : altOnPath M0 M1 u ∧ Flip (altStartOf M0 M1 u)
  · by_cases hv : altOnPath M0 M1 v ∧ Flip (altStartOf M0 M1 v)
    · simp only [M, hu, hv] at huv; exact hM1 u v huv
    · simp only [M, hu, hv, ite_false] at huv
      have hf : altFwd M0 M1 u = some v := (altFwd_eq_some_iff M0 M1 hM0 u v).mpr huv.symm
      have hop_v : altOnPath M0 M1 v := (altOnPath_of_fwd M0 M1 hM0 hM1 hf).mp hu.1
      have hst_v : altStartOf M0 M1 v = altStartOf M0 M1 u := altStartOf_fwd_eq M0 M1 hM0 hM1 hf hu.1
      exact (hv ⟨hop_v, hst_v ▸ hu.2⟩).elim
  · by_cases hv : altOnPath M0 M1 v ∧ Flip (altStartOf M0 M1 v)
    · simp only [M, hu, hv, ite_false] at huv
      have hf : altFwd M0 M1 v = some u := (altFwd_eq_some_iff M0 M1 hM0 v u).mpr huv
      have hop_u : altOnPath M0 M1 u := (altOnPath_of_fwd M0 M1 hM0 hM1 hf).mp hv.1
      have hst_u : altStartOf M0 M1 u = altStartOf M0 M1 v := altStartOf_fwd_eq M0 M1 hM0 hM1 hf hv.1
      exact (hu ⟨hop_u, hst_u ▸ hv.2⟩).elim
    · simp only [M, hu, hv, ite_false] at huv; exact hM0 u v huv

/-- **Single-path suffix switching (for `thm:twoflow`):**
    Given a path start `u0` and index `i`, switching `M0 → M1` on all vertices `u` at position
    `j ≥ i` along the path from `u0` produces an injective matching `M* : Fin r1 → Fin r2`. -/
theorem alternating_switch_suffix (hM0 : ∀ a b, M0 a = M0 b → a = b) (hM1 : ∀ a b, M1 a = M1 b → a = b)
    (u0 : Fin r1) (i : Nat) :
    let inSuf : Fin r1 → Prop := fun u => ∃ j, i ≤ j ∧ altIterFwd M0 M1 j u0 = some u
    let Ms : Fin r1 → Fin r2 := fun u => if inSuf u then M1 u else M0 u
    ∀ u v : Fin r1, Ms u = Ms v → u = v := by
  intro inSuf Ms u v huv
  by_cases hu : inSuf u
  · by_cases hv : inSuf v
    · simp only [Ms, hu, hv, ite_true] at huv; exact hM1 u v huv
    · simp only [Ms, hu, hv, ite_true, ite_false] at huv
      rcases hu with ⟨j, hji, hj⟩
      have hf : altFwd M0 M1 u = some v := (altFwd_eq_some_iff M0 M1 hM0 u v).mpr huv.symm
      have hj1 : altIterFwd M0 M1 (j + 1) u0 = some v := by
        change (altIterFwd M0 M1 j u0).bind (altFwd M0 M1) = some v
        rw [hj]; exact hf
      exact (hv ⟨j + 1, by omega, hj1⟩).elim
  · by_cases hv : inSuf v
    · simp only [Ms, hu, hv, ite_true, ite_false] at huv
      rcases hv with ⟨j, hji, hj⟩
      have hf : altFwd M0 M1 v = some u := (altFwd_eq_some_iff M0 M1 hM0 v u).mpr huv
      have hj1 : altIterFwd M0 M1 (j + 1) u0 = some u := by
        change (altIterFwd M0 M1 j u0).bind (altFwd M0 M1) = some u
        rw [hj]; exact hf
      exact (hu ⟨j + 1, by omega, hj1⟩).elim
    · simp only [Ms, hu, hv, ite_false] at huv; exact hM0 u v huv

end AltDecomp

/-! ## Part 2: Balanced Eulerian Orientation of Finite Multigraphs -/

section EulerianOrient

/-- Undirected degree of `v` among active edges. Loops `(v, v)` contribute `2`. -/
noncomputable def mgDeg {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop) (v : Fin n) : Nat :=
  sumFin (fun j : Fin s =>
    if active j then (if (edges j).1 = v then 1 else 0) + (if (edges j).2 = v then 1 else 0) else 0)

/-- Directed tail (`src`) and head (`dst`) of edge `j` under orientation bit `b`:
    `b = false` orients `(edges j).2 → (edges j).1`; `b = true` orients `(edges j).1 → (edges j).2`. -/
def mgSrc {n s : Nat} (edges : Fin s → Fin n × Fin n) (j : Fin s) (b : Bool) : Fin n :=
  if b then (edges j).1 else (edges j).2

def mgDst {n s : Nat} (edges : Fin s → Fin n × Fin n) (j : Fin s) (b : Bool) : Fin n :=
  if b then (edges j).2 else (edges j).1

noncomputable def mgInDeg {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop)
    (orient : Fin s → Bool) (v : Fin n) : Nat :=
  cardPred s (fun j => active j ∧ mgDst edges j (orient j) = v)

noncomputable def mgOutDeg {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop)
    (orient : Fin s → Bool) (v : Fin n) : Nat :=
  cardPred s (fun j => active j ∧ mgSrc edges j (orient j) = v)

theorem mgInDeg_add_outDeg {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop)
    (orient : Fin s → Bool) (v : Fin n) :
    mgInDeg edges active orient v + mgOutDeg edges active orient v = mgDeg edges active v := by
  unfold mgInDeg mgOutDeg mgDeg cardPred
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  by_cases ha : active j
  · simp only [ha, true_and, ite_true]
    cases hb : orient j <;> simp [mgSrc, mgDst, Nat.add_comm]
  · simp only [ha, false_and, ite_false]

/-- Edge-disjoint directed trail in `active` edges from `vs` to `ve`. -/
private def IsWalk {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop) :
    List (Fin s × Bool) → Fin n → Fin n → Prop
  | [], vs, ve => vs = ve
  | (j, b) :: rest, vs, ve =>
    active j ∧ mgSrc edges j b = vs ∧ IsWalk edges active rest (mgDst edges j b) ve

private def walkIn {n s : Nat} (edges : Fin s → Fin n × Fin n) : List (Fin s × Bool) → Fin n → Nat
  | [], _ => 0
  | (j, b) :: rest, v => (if mgDst edges j b = v then 1 else 0) + walkIn edges rest v

private def walkOut {n s : Nat} (edges : Fin s → Fin n × Fin n) : List (Fin s × Bool) → Fin n → Nat
  | [], _ => 0
  | (j, b) :: rest, v => (if mgSrc edges j b = v then 1 else 0) + walkOut edges rest v

private theorem walk_balance {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop) :
    ∀ (tr : List (Fin s × Bool)) (vs ve v : Fin n),
      IsWalk edges active tr vs ve →
      walkIn edges tr v + (if vs = v then 1 else 0) = walkOut edges tr v + (if ve = v then 1 else 0) := by
  intro tr; induction tr with
  | nil =>
    intro vs ve v h; dsimp [IsWalk] at h; subst h; simp [walkIn, walkOut]
  | cons p rest ih =>
    rcases p with ⟨j, b⟩
    intro vs ve v ⟨_, hsrc, hrest⟩
    have hih := ih (mgDst edges j b) ve v hrest
    dsimp [walkIn, walkOut]
    rw [hsrc]
    by_cases h1 : mgDst edges j b = v <;> by_cases h2 : vs = v <;> simp only [h1, h2, ite_true, ite_false] at hih ⊢ <;> omega

private theorem walk_append_edge {n s : Nat} (edges : Fin s → Fin n × Fin n) (active : Fin s → Prop) :
    ∀ (tr : List (Fin s × Bool)) (vs vm ve : Fin n) (j : Fin s) (b : Bool),
      IsWalk edges active tr vs vm → active j → mgSrc edges j b = vm → mgDst edges j b = ve →
      IsWalk edges active (tr ++ [(j, b)]) vs ve := by
  intro tr; induction tr with
  | nil =>
    intro vs vm ve j b hw haj hs hd
    dsimp [IsWalk] at hw; subst hw
    exact ⟨haj, hs, hd⟩
  | cons p rest ih =>
    rcases p with ⟨j0, b0⟩
    intro vs vm ve j b ⟨ha0, hs0, hrest⟩ haj hs hd
    exact ⟨ha0, hs0, ih (mgDst edges j0 b0) vm ve j b hrest haj hs hd⟩

private theorem list_nodup_append_single {α : Type} {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons a rest ih =>
    rw [List.cons_append, List.nodup_cons]
    have ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
    refine ⟨?_, ih hrest (fun h => hx (List.mem_cons_of_mem a h))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact ha hm
    · have : a = x := List.mem_singleton.mp hm
      exact hx (this ▸ List.Mem.head rest)

/-- For any `Nodup` list of indices `l : List (Fin s)`, `cardPred s (fun j => j ∈ l) = l.length`. -/
private theorem cardPred_mem_nodup {s : Nat} : ∀ (l : List (Fin s)), l.Nodup →
    cardPred s (fun j => j ∈ l) = l.length := by
  intro l; induction l with
  | nil =>
    intro _; exact (cardPred_eq_zero_iff _).mpr (fun _ h => by cases h)
  | cons a rest ih =>
    intro hnd
    have ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
    have hupd := sumFin_update (fun j : Fin s => if j ∈ rest then 1 else 0) a 1
    have hanot : (if a ∈ rest then 1 else 0) = 0 := by simp [ha]
    rw [hanot, Nat.add_zero] at hupd
    have hcon : cardPred s (fun j => j ∈ a :: rest) =
        sumFin (fun j : Fin s => if j = a then 1 else if j ∈ rest then 1 else 0) := by
      unfold cardPred; apply sumFin_congr; intro j
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]
    rw [hcon, hupd]
    have hih := ih hrest; unfold cardPred at hih; dsimp only at hih
    have hbr : (sumFin fun j : Fin s => if j ∈ rest then 1 else 0) =
        (sumFin fun x : Fin s => @ite _ (x ∈ rest) (Classical.propDecidable _) 1 0) :=
      sumFin_congr _ _ (fun x => by by_cases hx : x ∈ rest <;> simp [hx])
    rw [hbr, hih]; rfl

/-- Sum over a `Nodup` list of pairs `(j, b)` matches `sumFin` on `Fin s`. -/
private theorem sumFin_of_trail_prop {s : Nat} (P : Fin s → Bool → Prop) :
    ∀ (tr : List (Fin s × Bool)), (tr.map Prod.fst).Nodup →
      cardPred s (fun j => ∃ b, (j, b) ∈ tr ∧ P j b) =
        (tr.foldr (fun p acc => (if P p.1 p.2 then 1 else 0) + acc) 0) := by
  intro tr; induction tr with
  | nil =>
    intro _; exact (cardPred_eq_zero_iff _).mpr (fun _ ⟨_, h, _⟩ => by cases h)
  | cons p rest ih =>
    rcases p with ⟨a, ba⟩
    intro hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, hrest_nd⟩
    have hupd := sumFin_update
      (fun j : Fin s => if ∃ b, (j, b) ∈ rest ∧ P j b then 1 else 0) a (if P a ba then 1 else 0)
    have ha0 : (if ∃ b, (a, b) ∈ rest ∧ P a b then 1 else 0) = 0 := by
      have hno : ¬ ∃ b, (a, b) ∈ rest ∧ P a b := by
        rintro ⟨b, hmem, _⟩
        exact ha_not (List.mem_map.mpr ⟨(a, b), hmem, rfl⟩)
      simp [hno]
    rw [ha0, Nat.add_zero] at hupd
    have hcon : cardPred s (fun j => ∃ b, (j, b) ∈ (a, ba) :: rest ∧ P j b) =
        sumFin (fun j : Fin s => if j = a then (if P a ba then 1 else 0) else
          if ∃ b, (j, b) ∈ rest ∧ P j b then 1 else 0) := by
      unfold cardPred; apply sumFin_congr; intro j
      by_cases hj : j = a
      · subst hj
        have hno : ¬ ∃ b, (j, b) ∈ rest ∧ P j b := by
          rintro ⟨b, hmem, _⟩
          exact ha_not (List.mem_map.mpr ⟨(j, b), hmem, rfl⟩)
        by_cases hp : P j ba
        · have hex : ∃ b, (j, b) ∈ (j, ba) :: rest ∧ P j b := ⟨ba, List.Mem.head _, hp⟩
          simp only [hex, hp, ite_true]
        · have hnex : ¬ ∃ b, (j, b) ∈ (j, ba) :: rest ∧ P j b := by
            rintro ⟨b, hmem, hpb⟩
            cases hmem with
            | head => exact hp hpb
            | tail _ hm => exact hno ⟨b, hm, hpb⟩
          simp only [hnex, hp, ite_false, ite_true]
      · simp only [hj, ite_false]
        have hiff : (∃ b, (j, b) ∈ (a, ba) :: rest ∧ P j b) ↔ (∃ b, (j, b) ∈ rest ∧ P j b) := by
          constructor
          · rintro ⟨b, hmem, hp⟩
            cases hmem with
            | head => exact (hj rfl).elim
            | tail _ hm => exact ⟨b, hm, hp⟩
          · rintro ⟨b, hm, hp⟩; exact ⟨b, List.Mem.tail _ hm, hp⟩
        by_cases h : ∃ b, (j, b) ∈ rest ∧ P j b
        · simp only [h, hiff.mpr h, ite_true]
        · simp only [h, mt hiff.mp h, ite_false]
    rw [hcon, hupd]
    have hih := ih hrest_nd; unfold cardPred at hih; dsimp only at hih
    have hbr : (sumFin fun j : Fin s => if ∃ b, (j, b) ∈ rest ∧ P j b then 1 else 0) =
        (sumFin fun x : Fin s => @ite _ (∃ b, (x, b) ∈ rest ∧ P x b) (Classical.propDecidable _) 1 0) :=
      sumFin_congr _ _ (fun x => by by_cases hx : ∃ b, (x, b) ∈ rest ∧ P x b <;> simp [hx])
    rw [hbr, hih]
    dsimp [List.foldr]; omega

private theorem walkIn_eq_foldr {n s : Nat} (edges : Fin s → Fin n × Fin n) (v : Fin n) :
    ∀ tr : List (Fin s × Bool),
      walkIn edges tr v =
        tr.foldr (fun p acc => (@ite _ (mgDst edges p.1 p.2 = v) (Classical.propDecidable _) 1 0) + acc) 0 := by
  intro tr; induction tr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, b⟩; dsimp [walkIn, List.foldr]; rw [ih]
    by_cases h : mgDst edges j b = v <;> simp [h]

private theorem walkOut_eq_foldr {n s : Nat} (edges : Fin s → Fin n × Fin n) (v : Fin n) :
    ∀ tr : List (Fin s × Bool),
      walkOut edges tr v =
        tr.foldr (fun p acc => (@ite _ (mgSrc edges p.1 p.2 = v) (Classical.propDecidable _) 1 0) + acc) 0 := by
  intro tr; induction tr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, b⟩; dsimp [walkOut, List.foldr]; rw [ih]
    by_cases h : mgSrc edges j b = v <;> simp [h]

/-- Existence of a maximum in `{0..bound}` satisfying a nonempty predicate `P`. -/
theorem exists_max_nat (P : Nat → Prop) (bound : Nat)
    (h0 : ∃ k, k ≤ bound ∧ P k) :
    ∃ m, m ≤ bound ∧ P m ∧ ∀ k, k ≤ bound → P k → k ≤ m := by
  induction bound with
  | zero =>
    rcases h0 with ⟨k, hk, hpk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hpk, fun j hj _ => hj⟩
  | succ b ih =>
    by_cases htop : P (b + 1)
    · exact ⟨b + 1, Nat.le_refl _, htop, fun k hk _ => hk⟩
    · rcases h0 with ⟨k, hk, hpk⟩
      have hkb : k ≤ b := by
        by_cases heq : k = b + 1
        · subst heq; exact (htop hpk).elim
        · omega
      rcases ih ⟨k, hkb, hpk⟩ with ⟨m, hmb, hpm, hmax⟩
      refine ⟨m, by omega, hpm, fun j hj hpj => ?_⟩
      by_cases heq : j = b + 1
      · subst heq; exact (htop hpj).elim
      · exact hmax j (by omega) hpj

/-- Core strong-induction lemma for `balanced_eulerian_orientation`. -/
private theorem balanced_eulerian_orientation_aux {n s : Nat} (edges : Fin s → Fin n × Fin n) :
    ∀ (m : Nat) (active : Fin s → Prop), cardPred s active = m →
      ∃ orient : Fin s → Bool, ∀ v : Fin n,
        mgInDeg edges active orient v ≤ mgOutDeg edges active orient v + 1 ∧
        mgOutDeg edges active orient v ≤ mgInDeg edges active orient v + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro active hcard
    by_cases hm0 : m = 0
    · refine ⟨fun _ => false, fun v => ?_⟩
      have hno : ∀ j, ¬ active j := (cardPred_eq_zero_iff active).mp (hcard.trans hm0)
      have h1 : mgInDeg edges active (fun _ => false) v = 0 :=
        (cardPred_eq_zero_iff _).mpr (fun j ⟨ha, _⟩ => hno j ha)
      have h2 : mgOutDeg edges active (fun _ => false) v = 0 :=
        (cardPred_eq_zero_iff _).mpr (fun j ⟨ha, _⟩ => hno j ha)
      omega
    · -- Check for an active self-loop first
      by_cases hloop : ∃ j : Fin s, active j ∧ (edges j).1 = (edges j).2
      · rcases hloop with ⟨j0, haj0, heq0⟩
        let active' : Fin s → Prop := fun j => active j ∧ j ≠ j0
        have hcard' : cardPred s active' + 1 = cardPred s active := by
          have hupd := sumFin_update (fun j : Fin s => if active j then 1 else 0) j0 0
          simp only [haj0, ite_true, Nat.add_zero] at hupd
          unfold cardPred; rw [← hupd]
          apply congrArg (· + 1); apply sumFin_congr; intro j
          by_cases hj : j = j0
          · subst hj; simp [active']
          · simp [active', hj]
        rcases ih (cardPred s active') (by omega) active' rfl with ⟨orient, hor⟩
        refine ⟨orient, fun v => ?_⟩
        have hsplit : ∀ (f : Fin s → Fin n),
            cardPred s (fun j => active j ∧ f j = v) =
            cardPred s (fun j => active' j ∧ f j = v) + (if f j0 = v then 1 else 0) := by
          intro f
          have hupd := sumFin_update (fun j : Fin s => if active j ∧ f j = v then 1 else 0) j0 0
          simp only [haj0, true_and, Nat.add_zero] at hupd
          have hlhs : cardPred s (fun j => active j ∧ f j = v) =
              sumFin (fun j : Fin s => if active j ∧ f j = v then 1 else 0) :=
            sumFin_congr _ _ (fun j => by by_cases h : active j ∧ f j = v <;> simp [h])
          rw [hlhs, ← hupd]
          apply congrArg (· + _); unfold cardPred; apply sumFin_congr; intro j
          by_cases hj : j = j0
          · subst hj; simp [active']
          · simp [active', hj]
        have hin := hsplit (fun j => mgDst edges j (orient j))
        have hout := hsplit (fun j => mgSrc edges j (orient j))
        have hsd : mgDst edges j0 (orient j0) = mgSrc edges j0 (orient j0) := by
          cases orient j0 <;> simp [mgDst, mgSrc, heq0]
        have hv := hor v
        unfold mgInDeg mgOutDeg at hv ⊢
        rw [hin, hout, hsd]; omega
      · -- No active loops! Pick starting vertex `vs`: odd-degree if one exists, else any endpoint of an active edge.
        have hpos_act : ∃ j0 : Fin s, active j0 := (cardPred_pos_iff active).mp (by omega)
        rcases hpos_act with ⟨j_any, haj_any⟩
        let vs : Fin n :=
          if hodd : ∃ v : Fin n, mgDeg edges active v % 2 = 1 then Classical.choose hodd
          else (edges j_any).1
        have hvs_deg_pos : 0 < mgDeg edges active vs := by
          dsimp [vs]
          by_cases hodd : ∃ v : Fin n, mgDeg edges active v % 2 = 1
          · simp only [hodd, dite_true]; have := Classical.choose_spec hodd; omega
          · simp only [hodd, dite_false]
            have hle := sumFin_single_le (fun j : Fin s =>
              if active j then (if (edges j).1 = (edges j_any).1 then 1 else 0) +
                (if (edges j).2 = (edges j_any).1 then 1 else 0) else 0) j_any
            simp only [haj_any, ite_true] at hle
            unfold mgDeg; omega
        -- Choose a maximum-length edge-disjoint walk starting at `vs`
        let GoodLen : Nat → Prop := fun L =>
          ∃ (tr : List (Fin s × Bool)) (ve : Fin n),
            tr.length = L ∧ (tr.map Prod.fst).Nodup ∧ IsWalk edges active tr vs ve
        have hlen_bound : ∀ L, GoodLen L → L ≤ m := by
          rintro L ⟨tr, _, rfl, hnd, hw⟩
          have hall_act : ∀ j, j ∈ tr.map Prod.fst → active j := by
            have haux : ∀ (l : List (Fin s × Bool)) (a b : Fin n),
                IsWalk edges active l a b → ∀ p ∈ l, active p.1 := by
              intro l; induction l with
              | nil => intro _ _ _ _ hm; cases hm
              | cons p rest ihl =>
                rcases p with ⟨j, b⟩
                intro a c ⟨haj, _, hrest⟩ q hq
                cases hq with
                | head => exact haj
                | tail _ hqm => exact ihl _ c hrest q hqm
            intro j hj
            rcases List.mem_map.mp hj with ⟨p, hpm, rfl⟩
            exact haux tr vs _ hw p hpm
          have hsub : cardPred s (fun j => j ∈ tr.map Prod.fst) ≤ cardPred s active :=
            cardPred_mono _ _ hall_act
          rw [cardPred_mem_nodup (tr.map Prod.fst) hnd, List.length_map, hcard] at hsub
          exact hsub
        have h0 : ∃ L, L ≤ m ∧ GoodLen L := ⟨0, Nat.zero_le m, [], vs, rfl, List.nodup_nil, rfl⟩
        rcases exists_max_nat GoodLen m h0 with ⟨Lmax, _, ⟨tr, ve, htr_len, htr_nd, htr_walk⟩, hmax⟩
        -- Used / remaining active edges
        let used : Fin s → Prop := fun j => j ∈ tr.map Prod.fst
        let active' : Fin s → Prop := fun j => active j ∧ ¬ used j
        -- Maximality: NO remaining active edge is incident to `ve`!
        have hve_dead : mgDeg edges active' ve = 0 := by
          unfold mgDeg
          have hall0 : ∀ j : Fin s,
              (if active' j then (if (edges j).1 = ve then 1 else 0) + (if (edges j).2 = ve then 1 else 0) else 0) = 0 := by
            intro j
            by_cases ha' : active' j
            · simp only [ha', ite_true]
              have hne1 : (edges j).1 ≠ ve := by
                intro heq
                have hw' := walk_append_edge edges active tr vs ve (edges j).2 j true htr_walk ha'.1 heq rfl
                have hnd' : ((tr ++ [(j, true)]).map Prod.fst).Nodup := by
                  rw [List.map_append]; exact list_nodup_append_single htr_nd ha'.2
                have hgood : GoodLen (Lmax + 1) :=
                  ⟨tr ++ [(j, true)], (edges j).2, by simp [htr_len], hnd', hw'⟩
                have hle := hmax (Lmax + 1) (hlen_bound _ hgood) hgood
                omega
              have hne2 : (edges j).2 ≠ ve := by
                intro heq
                have hw' := walk_append_edge edges active tr vs ve (edges j).1 j false htr_walk ha'.1 heq rfl
                have hnd' : ((tr ++ [(j, false)]).map Prod.fst).Nodup := by
                  rw [List.map_append]; exact list_nodup_append_single htr_nd ha'.2
                have hgood : GoodLen (Lmax + 1) :=
                  ⟨tr ++ [(j, false)], (edges j).1, by simp [htr_len], hnd', hw'⟩
                have hle := hmax (Lmax + 1) (hlen_bound _ hgood) hgood
                omega
              simp [hne1, hne2]
            · simp only [ha', ite_false]
          refine (sumFin_congr _ (fun _ => 0) (fun j => ?_)).trans (sumFin_zero s)
          have h0j := hall0 j
          by_cases ha' : active' j
          · simp only [ha', ite_true] at h0j ⊢; exact h0j
          · simp only [ha', ite_false]
        -- `Lmax ≥ 1`: otherwise `tr = []`, `ve = vs`, `active' = active`, contradicting `mgDeg active vs > 0`!
        have hL_pos : 1 ≤ Lmax := by
          apply Classical.byContradiction; intro h0'
          have hL0 : Lmax = 0 := by omega
          have htr_nil : tr = [] := List.eq_nil_of_length_eq_zero (htr_len.trans hL0)
          subst htr_nil
          dsimp [IsWalk] at htr_walk; subst htr_walk
          have hdeg_eq : mgDeg edges active' vs = mgDeg edges active vs := by
            unfold mgDeg; apply sumFin_congr; intro j; simp [active', used]
          omega
        -- Split `cardPred s active = cardPred s active' + Lmax`
        have hcard_split : cardPred s active' + Lmax = m := by
          have hall_act : ∀ j, used j → active j := by
            have haux : ∀ (l : List (Fin s × Bool)) (a b : Fin n),
                IsWalk edges active l a b → ∀ p ∈ l, active p.1 := by
              intro l; induction l with
              | nil => intro _ _ _ _ hm; cases hm
              | cons p rest ihl =>
                rcases p with ⟨j, b⟩
                intro a c ⟨haj, _, hrest⟩ q hq
                cases hq with
                | head => exact haj
                | tail _ hqm => exact ihl _ c hrest q hqm
            intro j hj
            rcases List.mem_map.mp hj with ⟨p, hpm, rfl⟩
            exact haux tr vs ve htr_walk p hpm
          have hsum : cardPred s active' + cardPred s used = cardPred s active := by
            unfold cardPred; rw [← sumFin_add]; apply sumFin_congr; intro j
            by_cases hu : used j
            · simp [active', hu, hall_act j hu]
            · by_cases ha : active j <;> simp [active', hu, ha]
          have hused_eq : cardPred s used = Lmax := by
            dsimp [used]; rw [cardPred_mem_nodup _ htr_nd, List.length_map, htr_len]
          omega
        -- Apply IH to `active'`!
        rcases ih (cardPred s active') (by omega) active' rfl with ⟨orient', hor'⟩
        -- Define combined `orient`: use trail bit on `used` edges, `orient'` elsewhere
        let orient : Fin s → Bool := fun j =>
          if h : ∃ b, (j, b) ∈ tr then Classical.choose h else orient' j
        have hor_used : ∀ j b, (j, b) ∈ tr → orient j = b := by
          intro j b hmem
          have hex : ∃ b', (j, b') ∈ tr := ⟨b, hmem⟩
          simp only [orient, hex, dite_true]
          have hspec := Classical.choose_spec hex
          -- Uniqueness of `b` from `(tr.map Prod.fst).Nodup`!
          have huniq : ∀ (l : List (Fin s × Bool)), (l.map Prod.fst).Nodup →
              ∀ b1 b2, (j, b1) ∈ l → (j, b2) ∈ l → b1 = b2 := by
            intro l; induction l with
            | nil => intro _ _ _ h; cases h
            | cons p rest ihl =>
              intro hnd' b1 b2 hm1 hm2
              simp only [List.map_cons, List.nodup_cons] at hnd'
              cases hm1 with
              | head =>
                cases hm2 with
                | head => rfl
                | tail _ h2 => exact (hnd'.1 (List.mem_map.mpr ⟨(j, b2), h2, rfl⟩)).elim
              | tail _ h1 =>
                cases hm2 with
                | head => exact (hnd'.1 (List.mem_map.mpr ⟨(j, b1), h1, rfl⟩)).elim
                | tail _ h2 => exact ihl hnd'.2 b1 b2 h1 h2
          exact huniq tr htr_nd _ b hspec hmem
        have hor_unused : ∀ j, ¬ used j → orient j = orient' j := by
          intro j hnu
          have hnex : ¬ ∃ b, (j, b) ∈ tr := fun ⟨b, hm⟩ => hnu (List.mem_map.mpr ⟨(j, b), hm, rfl⟩)
          simp only [orient, hnex, dite_false]
        -- Decompose `mgInDeg` and `mgOutDeg` into `active'` + `walkIn`/`walkOut`
        have hall_act : ∀ j, used j → active j := by
          have haux : ∀ (l : List (Fin s × Bool)) (a b : Fin n),
              IsWalk edges active l a b → ∀ p ∈ l, active p.1 := by
            intro l; induction l with
            | nil => intro _ _ _ _ hm; cases hm
            | cons p rest ihl =>
              rcases p with ⟨j, b⟩
              intro a c ⟨haj, _, hrest⟩ q hq
              cases hq with
              | head => exact haj
              | tail _ hqm => exact ihl _ c hrest q hqm
          intro j hj
          rcases List.mem_map.mp hj with ⟨p, hpm, rfl⟩
          exact haux tr vs ve htr_walk p hpm
        have hin_split : ∀ v : Fin n,
            mgInDeg edges active orient v = mgInDeg edges active' orient' v + walkIn edges tr v := by
          intro v
          have htr_in : cardPred s (fun j => ∃ b, (j, b) ∈ tr ∧ mgDst edges j b = v) = walkIn edges tr v := by
            rw [sumFin_of_trail_prop (fun j b => mgDst edges j b = v) tr htr_nd, walkIn_eq_foldr]
          rw [← htr_in]; unfold mgInDeg cardPred; rw [← sumFin_add]
          apply sumFin_congr; intro j
          by_cases hu : used j
          · rcases List.mem_map.mp hu with ⟨⟨j', b⟩, hmem, heq⟩
            dsimp at heq; subst j'
            have hact := hall_act j hu
            have horj := hor_used j b hmem
            have hiff : (∃ b', (j, b') ∈ tr ∧ mgDst edges j b' = v) ↔ mgDst edges j b = v := by
              constructor
              · rintro ⟨b', hm', hd'⟩; rw [← hor_used j b' hm', horj] at hd'; exact hd'
              · intro hd; exact ⟨b, hmem, hd⟩
            by_cases hd : mgDst edges j b = v
            · simp only [active', hu, not_true_eq_false, and_false, false_and, ite_false, Nat.zero_add,
                hact, true_and, horj, hd, hiff.mpr hd, ite_true]
            · simp only [active', hu, not_true_eq_false, and_false, false_and, ite_false, Nat.zero_add,
                hact, horj, hd, mt hiff.mp hd]
          · have hnex : ¬ ∃ b, (j, b) ∈ tr ∧ mgDst edges j b = v :=
              fun ⟨b, hm, _⟩ => hu (List.mem_map.mpr ⟨(j, b), hm, rfl⟩)
            have horj := hor_unused j hu
            by_cases ha : active j <;> by_cases hd : mgDst edges j (orient' j) = v <;>
              simp [active', hu, hnex, horj, ha, hd]
        have hout_split : ∀ v : Fin n,
            mgOutDeg edges active orient v = mgOutDeg edges active' orient' v + walkOut edges tr v := by
          intro v
          have htr_out : cardPred s (fun j => ∃ b, (j, b) ∈ tr ∧ mgSrc edges j b = v) = walkOut edges tr v := by
            rw [sumFin_of_trail_prop (fun j b => mgSrc edges j b = v) tr htr_nd, walkOut_eq_foldr]
          rw [← htr_out]; unfold mgOutDeg cardPred; rw [← sumFin_add]
          apply sumFin_congr; intro j
          by_cases hu : used j
          · rcases List.mem_map.mp hu with ⟨⟨j', b⟩, hmem, heq⟩
            dsimp at heq; subst j'
            have hact := hall_act j hu
            have horj := hor_used j b hmem
            have hiff : (∃ b', (j, b') ∈ tr ∧ mgSrc edges j b' = v) ↔ mgSrc edges j b = v := by
              constructor
              · rintro ⟨b', hm', hs'⟩; rw [← hor_used j b' hm', horj] at hs'; exact hs'
              · intro hs; exact ⟨b, hmem, hs⟩
            by_cases hs : mgSrc edges j b = v
            · simp only [active', hu, not_true_eq_false, and_false, false_and, ite_false, Nat.zero_add,
                hact, true_and, horj, hs, hiff.mpr hs, ite_true]
            · simp only [active', hu, not_true_eq_false, and_false, false_and, ite_false, Nat.zero_add,
                hact, horj, hs, mt hiff.mp hs]
          · have hnex : ¬ ∃ b, (j, b) ∈ tr ∧ mgSrc edges j b = v :=
              fun ⟨b, hm, _⟩ => hu (List.mem_map.mpr ⟨(j, b), hm, rfl⟩)
            have horj := hor_unused j hu
            by_cases ha : active j <;> by_cases hs : mgSrc edges j (orient' j) = v <;>
              simp [active', hu, hnex, horj, ha, hs]
        -- Check `|mgInDeg - mgOutDeg| ≤ 1` at every vertex `v`!
        refine ⟨orient, fun v => ?_⟩
        have hbal := walk_balance edges active tr vs ve v htr_walk
        have hv' := hor' v
        rw [hin_split v, hout_split v]
        by_cases hloop_tr : vs = ve
        · subst hloop_tr; omega
        · -- `vs ≠ ve`! Then `ve` has `deg active' ve = 0`, AND `vs` must have been an ODD-degree vertex
          -- (else every vertex had even degree, so `deg active ve = 0 + walkIn ve + walkOut ve = 2*walkOut ve + 1` odd!).
          have hdeg_split : ∀ w : Fin n,
              mgDeg edges active w = mgDeg edges active' w + walkIn edges tr w + walkOut edges tr w := by
            intro w
            have h1 := mgInDeg_add_outDeg edges active orient w
            have h2 := mgInDeg_add_outDeg edges active' orient' w
            rw [hin_split w, hout_split w] at h1; omega
          have hve_odd : mgDeg edges active ve % 2 = 1 := by
            have hd := hdeg_split ve
            have hb := walk_balance edges active tr vs ve ve htr_walk
            simp only [hloop_tr, ite_false, ite_true] at hb
            omega
          have hvs_odd : mgDeg edges active vs % 2 = 1 := by
            have hodd : ∃ w : Fin n, mgDeg edges active w % 2 = 1 := ⟨ve, hve_odd⟩
            have : vs = Classical.choose hodd := by dsimp [vs]; simp only [hodd, dite_true]
            rw [this]; exact Classical.choose_spec hodd
          by_cases hvv : v = vs
          · subst hvv
            -- `deg active' vs` is EVEN, so `mgInDeg active' orient' vs = mgOutDeg active' orient' vs`!
            have hd := hdeg_split vs
            have h2 := mgInDeg_add_outDeg edges active' orient' vs
            simp only [ite_true, Ne.symm hloop_tr, ite_false] at hbal
            omega
          · by_cases hvve : v = ve
            · subst v
              -- `deg active' ve = 0`, so `mgInDeg active' = mgOutDeg active' = 0`!
              have h2 := mgInDeg_add_outDeg edges active' orient' ve
              simp only [hloop_tr, ite_false, ite_true] at hbal
              omega
            · simp only [Ne.symm hvv, Ne.symm hvve, ite_false] at hbal
              omega

/-- **Balanced Eulerian Orientation:**
    Every finite undirected multigraph `edges : Fin s → Fin n × Fin n` admits an orientation
    `orient : Fin s → Bool` such that `|inDeg v - outDeg v| ≤ 1` for every vertex `v : Fin n`,
    where `inDeg` counts edges with `mgDst = v` and `outDeg` counts edges with `mgSrc = v`. -/
theorem balanced_eulerian_orientation {n s : Nat} (edges : Fin s → Fin n × Fin n) :
    ∃ orient : Fin s → Bool, ∀ v : Fin n,
      mgInDeg edges (fun _ => True) orient v ≤ mgOutDeg edges (fun _ => True) orient v + 1 ∧
      mgOutDeg edges (fun _ => True) orient v ≤ mgInDeg edges (fun _ => True) orient v + 1 :=
  balanced_eulerian_orientation_aux edges (cardPred s (fun _ => True)) (fun _ => True) rfl

end EulerianOrient

end Griggs
