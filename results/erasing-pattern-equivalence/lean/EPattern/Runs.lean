import EPattern.Build

/-! Words over `{0,1}`: maximal runs, runs of zeros, separators. -/

namespace EPattern
open List

@[simp] theorem rep_zero (c : Fin 2) : rep c 0 = [] := rfl
theorem rep_succ (c : Fin 2) (n : ℕ) : rep c (n + 1) = c :: rep c n := rfl
theorem rep_succ' (c : Fin 2) (n : ℕ) : rep c (n + 1) = rep c n ++ [c] := replicate_succ'
@[simp] theorem rep_length (c : Fin 2) (n : ℕ) : (rep c n).length = n := length_replicate
theorem mem_rep {c a : Fin 2} {n : ℕ} (h : a ∈ rep c n) : a = c := (mem_replicate.mp h).2

/-- `w` does not begin with `c`. -/
def Off (c : Fin 2) (w : W) : Prop := ∀ u, w ≠ c :: u

theorem off_nil (c : Fin 2) : Off c [] := by intro u h; cases h
theorem off_cons {c a : Fin 2} (h : a ≠ c) (w : W) : Off c (a :: w) := by
  intro u e; exact h (cons.inj e).1

theorem run_inj {c : Fin 2} {i j : ℕ} {u v : W} (hu : Off c u) (hv : Off c v)
    (e : rep c i ++ u = rep c j ++ v) : i = j ∧ u = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, by simpa using e⟩
    | succ j => exact absurd (by simpa [rep_succ] using e) (hu _)
  | succ i ih =>
    cases j with
    | zero => exact absurd (by simpa [rep_succ] using e.symm) (hv _)
    | succ j =>
      rw [rep_succ, rep_succ, cons_append, cons_append] at e
      obtain ⟨a, b⟩ := ih (cons.inj e).2
      exact ⟨by omega, b⟩

theorem fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by omega

theorem runs_zero {Z : W} (h : ∃ u, Z = u ++ [1]) : ∃ i R, Z = rep 0 i ++ 1 :: R := by
  induction Z with
  | nil => obtain ⟨u, h⟩ := h; simp at h
  | cons a Z ih =>
    rcases fin2 a with rfl | rfl
    · obtain ⟨u, h⟩ := h
      cases u with
      | nil => simp at h
      | cons b u =>
        obtain ⟨i, R, e⟩ := ih ⟨u, (cons.inj h).2⟩
        exact ⟨i + 1, R, by rw [e, rep_succ]; rfl⟩
    · exact ⟨0, Z, rfl⟩

/-- Begins with `0` and ends with `1`. -/
def Zo (Z : W) : Prop := (∃ u, Z = 0 :: u) ∧ ∃ u, Z = u ++ [1]

theorem runs_one {R : W} (h : ∃ u, 1 :: R = u ++ [1]) :
    ∃ n R', 1 :: R = rep 1 (n + 1) ++ R' ∧ (R' = [] ∨ Zo R') := by
  induction R with
  | nil => exact ⟨0, [], rfl, .inl rfl⟩
  | cons a R ih =>
    obtain ⟨u, h⟩ := h
    cases u with
    | nil => simp at h
    | cons b u =>
      rcases fin2 a with rfl | rfl
      · exact ⟨0, 0 :: R, rfl, .inr ⟨⟨_, rfl⟩, u, (cons.inj h).2⟩⟩
      · obtain ⟨n, R', e, g⟩ := ih ⟨u, (cons.inj h).2⟩
        exact ⟨n + 1, R', by rw [e, rep_succ 1 (n + 1)]; rfl, g⟩

/-- A word from `0` to `1` splits off one zero run and one run of ones. -/
theorem cell {Z : W} (h : Zo Z) :
    ∃ i n R, Z = rep 0 (i + 1) ++ (rep 1 (n + 1) ++ R) ∧ (R = [] ∨ Zo R) := by
  obtain ⟨⟨u, rfl⟩, v, hv⟩ := h
  obtain ⟨i, R, e⟩ := runs_zero ⟨v, hv⟩
  cases i with
  | zero => simp at e
  | succ i =>
    have : ∃ u, 1 :: R = u ++ [1] := by
      rw [hv] at e
      rcases eq_nil_or_concat R with rfl | ⟨R', a, rfl⟩
      · exact ⟨[], rfl⟩
      · refine ⟨1 :: R', ?_⟩
        have := congrArg reverse e
        simp at this
        simp [← this.1]
    obtain ⟨n, R', e', g⟩ := runs_one this
    exact ⟨i, n, R', by rw [e, e'], g⟩

theorem Zo.off {R : W} (h : R = [] ∨ Zo R) : Off 1 R := by
  rcases h with rfl | ⟨⟨u, rfl⟩, -⟩
  · exact off_nil _
  · exact off_cons (by decide) _

/-! ### Bounded runs of zeros -/

/-- Every run of zeros in `w` has length at most `n`. -/
def Zle (n : ℕ) (w : W) : Prop := ∀ m, rep 0 m <:+: w → m ≤ n

theorem Zle.mono {m n : ℕ} {w : W} (h : Zle m w) (l : m ≤ n) : Zle n w :=
  fun k hk => (h k hk).trans l

theorem zle_length (w : W) : Zle w.length w := fun m h => by simpa using h.length_le

theorem split_rep {c : Fin 2} {m : ℕ} {u v : W} (h : rep c m <:+: u ++ v) :
    ∃ i j, m = i + j ∧ rep c i <:+: u ∧ rep c j <:+: v ∧
      (i = 0 ∨ j = 0 ∨ rep c j <+: v) := by
  obtain ⟨s, t, e⟩ := h
  rw [append_assoc] at e
  rcases append_eq_append_iff.mp e with ⟨a, hu, e'⟩ | ⟨a, hs, hv⟩
  · rcases append_eq_append_iff.mp e' with ⟨b, ha, -⟩ | ⟨b, hb, hv⟩
    · exact ⟨m, 0, rfl, ⟨s, b, by rw [hu, ha, append_assoc]⟩, ⟨[], v, by simp⟩, .inr (.inl rfl)⟩
    · have ha : a = rep c a.length := eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        mem_rep (n := m) (hb ▸ mem_append_left _ hx)⟩
      have hb' : b = rep c b.length := eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        mem_rep (n := m) (hb ▸ mem_append_right _ hx)⟩
      have p : rep c b.length <+: v := by rw [← hb', hv]; exact prefix_append b t
      refine ⟨a.length, b.length, by simpa using congrArg length hb, ?_, p.isInfix, .inr (.inr p)⟩
      rw [← ha, hu]; exact (suffix_append s a).isInfix
  · exact ⟨0, m, by simp, ⟨[], u, by simp⟩, ⟨a, t, by rw [hv, append_assoc]⟩, .inl rfl⟩

theorem Zle.append {m n : ℕ} {u v : W} (hu : Zle m u) (hv : Zle n v) : Zle (m + n) (u ++ v) := by
  intro k hk
  obtain ⟨i, j, rfl, a, b, -⟩ := split_rep hk
  exact add_le_add (hu i a) (hv j b)

/-- A letter `1` separates runs of zeros. -/
theorem Zle.sep {n : ℕ} {u v : W} (hu : Zle n u) (hv : Zle n v) : Zle n (u ++ 1 :: v) := by
  intro k hk
  obtain ⟨i, j, rfl, a, b, c⟩ := split_rep hk
  have key : ∀ j, rep 0 j <+: (1 :: v : W) → j = 0 := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j => rw [rep_succ, cons_prefix_cons] at hj; exact absurd hj.1 (by decide)
  have big : rep 0 j <:+: (1 :: v : W) → j ≤ n := by
    intro hj
    have hj' : rep 0 j <:+: ([1] : W) ++ v := hj
    obtain ⟨p, q, rfl, a', b', -⟩ := split_rep hj'
    have : p = 0 := by
      cases p with
      | zero => rfl
      | succ p =>
        have := a'.subset (show (0 : Fin 2) ∈ rep 0 (p + 1) from mem_replicate.mpr ⟨by omega, rfl⟩)
        simp at this
    subst this; simpa using hv q b'
  rcases c with rfl | rfl | c
  · simpa using big b
  · simpa using hu i a
  · rw [key j c]; simpa using hu i a

theorem zle_one {n : ℕ} {v : W} (hv : Zle n v) : Zle n (1 :: v) := by
  have : Zle n ([] : W) := fun m h => by have := h.length_le; simp at this; omega
  exact this.sep hv

theorem zle_ones (n k : ℕ) {v : W} (hv : Zle n v) : Zle n (rep 1 k ++ v) := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [rep_succ, cons_append]; exact zle_one ih

/-! ### Alignment of separators -/

theorem rep_eq_split {L : ℕ} {y R R' : W} (e : rep 0 L ++ 1 :: R = y ++ 1 :: R') :
    ∃ a, y = rep 0 L ++ a ∧ 1 :: R = a ++ 1 :: R' := by
  rcases append_eq_append_iff.mp e with ⟨a, h, h'⟩ | ⟨a, h, h'⟩
  · exact ⟨a, h, h'⟩
  · cases a with
    | nil => exact ⟨[], by simpa using h.symm, by simpa using h'.symm⟩
    | cons c a =>
      have h1 : c = 1 := by simpa using (cons.inj h').1.symm
      have : c = 0 := mem_rep (n := L) (h ▸ by simp)
      simp [h1] at this

def J (L : ℕ) (rs : List W) : W := rs.flatMap fun r => sep L ++ r

theorem J_cons (L : ℕ) (r : W) (rs : List W) :
    J L (r :: rs) = 1 :: (rep 0 L ++ 1 :: (r ++ J L rs)) := by simp [J, sep]

theorem J_cases (L : ℕ) (rs : List W) : J L rs = [] ∨ ∃ R, J L rs = 1 :: R := by
  cases rs with
  | nil => exact .inl rfl
  | cons r rs => exact .inr ⟨_, J_cons L r rs⟩

theorem not_start {L : ℕ} {p R : W} {rs : List W} (hp : ¬ rep 0 L <:+: p)
    (e : p ++ J L rs = rep 0 L ++ 1 :: R) : False := by
  rcases J_cases L rs with h | ⟨R', h⟩ <;> rw [h] at e
  · exact hp ⟨[], 1 :: R, by simpa using e.symm⟩
  · obtain ⟨a, h, -⟩ := rep_eq_split e.symm
    exact hp ⟨[], a, by simpa using h.symm⟩

/-- Equal numbers of separators must be aligned if the rows on one side avoid `0^L`. -/
theorem align {L : ℕ} (ps qs : List W) (hp : ∀ p ∈ ps, ¬ rep 0 L <:+: p)
    (len : ps.length ≤ qs.length) (e : J L ps = J L qs) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => rw [J_cons] at e; simp [J] at e
  | cons p ps ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      have hp0 := hp p mem_cons_self
      have hp' : ∀ r ∈ ps, ¬ rep 0 L <:+: r := fun r hr => hp r (mem_cons_of_mem _ hr)
      simp only [length_cons, add_le_add_iff_right] at len
      rw [J_cons, J_cons] at e
      have e1 : p ++ J L ps = q ++ J L qs := by
        have := append_cancel_left (cons.inj e).2
        exact (cons.inj this).2
      rcases append_eq_append_iff.mp e1 with ⟨y, hq, hy⟩ | ⟨y, hq, hy⟩
      · cases y with
        | nil => rw [ih qs hp' len (by simpa using hy)]; simp [hq]
        | cons c y =>
          exfalso
          cases ps with
          | nil => simp [J] at hy
          | cons p2 ps =>
            cases qs with
            | nil => simp at len
            | cons q2 qs =>
              have hy0 := hy
              rw [J_cons, J_cons, cons_append] at hy
              obtain ⟨a, -, ha⟩ := rep_eq_split (cons.inj hy).2
              cases a with
              | nil =>
                exact not_start (hp' p2 mem_cons_self) (cons.inj ha).2
              | cons c' a =>
                have := ih (a :: q2 :: qs) hp' (by simp at len ⊢; omega) (by
                  rw [J_cons, J_cons L a, (cons.inj ha).2, J_cons L q2]; rfl)
                have := congrArg length this
                simp at this len; omega
      · cases y with
        | nil => rw [ih qs hp' len (by simpa using hy.symm)]; simp [hq]
        | cons c y =>
          exfalso
          have hy' : ¬ rep 0 L <:+: y := fun h => hp0 (by
            rw [hq]; exact h.trans ((suffix_append (q ++ [c]) y).isInfix.trans (by simp)))
          cases qs with
          | nil => simp [J] at hy
          | cons q2 qs =>
            rw [J_cons, cons_append] at hy
            exact not_start hy' (cons.inj hy).2.symm

end EPattern
