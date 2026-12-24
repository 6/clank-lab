import Tour.Step

/-! Words with at most one change and with at most two changes. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

/-- `i` letters `a` followed by `j` letters `!a`. -/
def B (a : Bool) (i j : ℕ) : W := List.replicate i a ++ List.replicate j (!a)

theorem B_succ (a : Bool) (i j : ℕ) : B a (i+1) j = a :: B a i j := rfl
theorem B_zero (a : Bool) (j : ℕ) : B a 0 j = B (!a) j 0 := by simp [B]
theorem B_len (a : Bool) (i j : ℕ) : (B a i j).length = i + j := by simp [B]
theorem B_ne (a : Bool) {i j : ℕ} (h : 1 ≤ i) : B a i j ≠ [] := by
  intro e; have := congrArg List.length e; rw [B_len] at this; simp at this; omega
theorem chg_const (a : Bool) : ∀ i, chg (B a i 0) = 0
  | 0 => rfl
  | 1 => rfl
  | i+2 => by
    have := chg_const a (i+1)
    rw [B_succ] at this ⊢; rw [B_succ]; simp [chg, this]
theorem chg_B (a : Bool) : ∀ i j, chg (B a (i+1) (j+1)) = 1
  | 0, j => by
    rw [B_succ, B_zero, B_succ]
    have := chg_const (!a) (j+1)
    rw [B_succ] at this; cases a <;> simp_all [chg]
  | i+1, j => by
    have := chg_B a i j
    rw [B_succ] at this ⊢; rw [B_succ]; simp [chg, this]
theorem B_inj {a b : Bool} {i j i' j' : ℕ} (e : B a (i+1) j = B b (i'+1) j')  :
    a = b ∧ i = i' ∧ j = j' := by
  have h0 : a = b := by simpa [B_succ] using congrArg List.head? e
  subst h0
  have l := congrArg List.length e
  have c := congrArg (List.count a) e
  rw [B_len, B_len] at l
  have l' : i + 1 + j = i' + 1 + j' := l
  have c' : i = i' := by
    cases a <;> simpa [B, List.count_replicate] using c
  exact ⟨rfl, c', by omega⟩

theorem const_iff {x : W} (h : x ≠ []) : chg x = 0 ↔ ∃ a, x = B a x.length 0 := by
  constructor
  · intro c
    induction x with
    | nil => exact absurd rfl h
    | cons a l ih =>
      cases l with
      | nil => exact ⟨a, rfl⟩
      | cons b l =>
        simp only [chg, Nat.add_eq_zero_iff] at c
        have ab : a = b := by by_contra q; simp [q] at c
        subst ab
        obtain ⟨d, e⟩ := ih (by simp) c.2
        have : d = a := by
          rw [List.length_cons, B_succ] at e; exact (List.cons.inj e).1.symm
        subst this
        exact ⟨d, by rw [List.length_cons, B_succ, ← e]⟩
  · rintro ⟨a, e⟩; rw [e]; exact chg_const _ _

theorem T_zero {N : ℕ} (hN : 1 ≤ N) {x : W} : T N 0 x ↔ ∃ a, x = B a N 0 := by
  constructor
  · intro h
    obtain ⟨a, e⟩ := (const_iff (h.len hN)).mp (by have := h.2; omega)
    exact ⟨a, by rw [h.1] at e; exact e⟩
  · rintro ⟨a, rfl⟩; exact ⟨by simp [B_len], (chg_const _ _).le⟩

theorem T_one {N : ℕ} (hN : 1 ≤ N) {x : W} : T N 1 x ↔ ∃ a i j, i + 1 + j = N ∧ x = B a (i+1) j := by
  constructor
  · intro h
    have key : ∀ x : W, x ≠ [] → chg x ≤ 1 → ∃ a i j, i + 1 + j = x.length ∧ x = B a (i+1) j := by
      intro x
      induction x with
      | nil => intro h; exact absurd rfl h
      | cons a l ih =>
        intro _ c
        cases l with
        | nil => exact ⟨a, 0, 0, rfl, rfl⟩
        | cons b l =>
          by_cases ab : a = b
          · subst ab
            simp only [chg, ite_true, Nat.zero_add] at c
            obtain ⟨d, i, j, e, e'⟩ := ih (by simp) c
            have : d = a := by rw [B_succ] at e'; exact (List.cons.inj e').1.symm
            subst this
            exact ⟨d, i+1, j, by rw [List.length_cons]; omega, by rw [B_succ, ← e']⟩
          · simp only [chg, ab, ite_false] at c
            obtain ⟨d, e⟩ := (const_iff (x := b :: l) (by simp)).mp (by omega)
            have : d = !a := by
              rw [List.length_cons, B_succ] at e
              have := (List.cons.inj e).1; rw [← this]; clear * - ab; revert ab; cases a <;> cases b <;> simp
            subst this
            refine ⟨a, 0, (b :: l).length, by rw [List.length_cons (a := a)]; omega, ?_⟩
            rw [B_succ, B_zero, ← e]
    obtain ⟨a, i, j, e, e'⟩ := key x (h.len hN) h.2
    exact ⟨a, i, j, by rw [e, h.1], e'⟩
  · rintro ⟨a, i, j, e, rfl⟩
    refine ⟨by rw [B_len]; omega, ?_⟩
    cases j with
    | zero => rw [chg_const]; omega
    | succ j => rw [chg_B]

theorem T_B {N : ℕ} {a : Bool} {i j : ℕ} (h : i + 1 + j = N) : T N 1 (B a (i+1) j) :=
  (T_one (by omega)).mpr ⟨a, i, j, h, rfl⟩

/-- Flip the last letter of the first block. -/
def f1 : W → W
  | a :: b :: l => if a = b then a :: f1 (b :: l) else (!a) :: b :: l
  | [a] => [!a]
  | [] => []
def ext : W → W
  | a :: b :: l => if a = b then a :: ext (b :: l) else a :: a :: l
  | l => l
/-- The inverse: flip the first letter of the second block, or the first letter if there is none. -/
def g1 (x : W) : W := if chg x = 0 then fl x else ext x

theorem f1_one (a : Bool) (j : ℕ) : f1 (B a 1 j) = B (!a) (j+1) 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [B_succ, B_zero, B_succ, f1, ite_eq_right (by cases a <;> simp)]
    rfl
theorem f1_two (a : Bool) : ∀ i j, f1 (B a (i+2) j) = B a (i+1) (j+1)
  | 0, j => by
    rw [B_succ, B_succ, f1, ite_eq_left rfl, ← B_succ, f1_one, B_succ a 0, B_zero]
  | i+1, j => by
    have := f1_two a i j
    rw [B_succ, B_succ, f1, ite_eq_left rfl, ← B_succ, this]; rfl
theorem ext_B (a : Bool) : ∀ i j, ext (B a (i+1) (j+1)) = B a (i+2) j
  | 0, j => by
    rw [B_succ, B_zero, B_succ, ext, ite_eq_right (by cases a <;> simp), B_succ, B_succ, B_zero]
  | i+1, j => by
    have := ext_B a i j
    rw [B_succ, B_succ, ext, ite_eq_left rfl, ← B_succ, this]; rfl
theorem g1_B (a : Bool) (i j : ℕ) : g1 (B a (i+1) (j+1)) = B a (i+2) j := by
  rw [g1, chg_B, ite_eq_right (by omega), ext_B]
theorem g1_const (a : Bool) (i : ℕ) : g1 (B a (i+1) 0) = B (!a) 1 i := by
  rw [g1, chg_const, ite_eq_left rfl, B_succ, B_succ, B_zero, Bool.not_not]; rfl
theorem fl_B (a : Bool) (i j : ℕ) : fl (B a (i+2) j) = (!a) :: B a (i+1) j := by
  rw [B_succ]; rfl
theorem fl_B_one (a : Bool) (j : ℕ) : fl (B a 1 j) = B (!a) (j+1) 0 := by
  rw [B_succ, B_zero, B_succ]; rfl

theorem nb_f1 : ∀ {x : W}, x ≠ [] → Nb x (f1 x)
  | [a], _ => .head a []
  | a :: b :: l, _ => by
    rw [f1]; split_ifs with h
    · exact .tail a (nb_f1 (by simp))
    · exact .head a _

theorem f1_ne (a : Bool) (i j : ℕ) : f1 (B a (i+2) j) ≠ fl (B a (i+2) j) := by
  rw [f1_two, fl_B, B_succ]; intro e
  have := (List.cons.inj e).1; cases a <;> simp at this

theorem mv1 {N : ℕ} (hN : 1 ≤ N) : Mv (T N 1) f1 g1 := by
  refine ⟨?_, ?_, ?_, ?_, fun x s => nb_f1 (s.len hN)⟩
  · intro x s
    obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
    cases i with
    | zero => rw [f1_one]; exact T_B (by omega)
    | succ i => rw [f1_two]; exact T_B (by omega)
  · intro x s
    obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
    cases j with
    | zero => rw [g1_const]; exact T_B (i := 0) (by omega)
    | succ j => rw [g1_B]; exact T_B (by omega)
  · intro x s
    obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
    cases i with
    | zero => rw [f1_one, g1_const, Bool.not_not]
    | succ i => rw [f1_two, g1_B]
  · intro x s
    obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
    cases j with
    | zero => rw [g1_const, f1_one, Bool.not_not]
    | succ j => rw [g1_B, f1_two]

theorem conn1 {N : ℕ} (hN : 1 ≤ N) : Conn (T N 1) f1 := by
  intro p k
  have down : ∀ a j i, i + 1 + j = N → p (B a (i+1) j) = p (B a N 0) := by
    intro a j
    induction j with
    | zero => intro i e; rw [show i+1 = N by omega]
    | succ j ih =>
      intro i e
      have := k (T_B (a := a) (i := i+1) (j := j) (N := N) (by omega))
      rw [f1_two] at this
      rw [this]; exact ih (i+1) (by omega)
  have swap : ∀ a, p (B (!a) N 0) = p (B a N 0) := by
    intro a
    have := k (T_B (a := a) (i := 0) (j := N-1) (N := N) (by omega))
    rw [Nat.zero_add, f1_one, show N-1+1 = N by omega] at this
    rw [this]; exact down a (N-1) 0 (by omega)
  have all : ∀ x, T N 1 x → p x = p (B true N 0) := by
    intro x s
    obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
    rw [down a j i e]
    cases a
    · exact swap true
    · rfl
  intro x y sx sy; rw [all x sx, all y sy]

/-- For the reversed cycle the first-letter flips start at the two constant words. -/
theorem st1 {N : ℕ} (hN : 2 ≤ N) {x : W} : St (T N 1) g1 x ↔ T N 0 x := by
  constructor
  · rintro ⟨s, e⟩
    obtain ⟨a, i, j, h, rfl⟩ := (T_one (by omega)).mp s
    cases j with
    | zero => rw [T_zero (by omega)]; exact ⟨a, by rw [show i+1 = N by omega]⟩
    | succ j =>
      exfalso
      rw [g1_B] at e
      have := congrArg List.head? e
      rw [show B a (i+1) (j+1) = a :: B a i (j+1) from rfl,
        show B a (i+2) j = a :: B a (i+1) j from rfl] at this
      cases a <;> simp [fl] at this
  · intro h
    refine ⟨h.mono (by omega), ?_⟩
    obtain ⟨a, rfl⟩ := (T_zero (by omega)).mp h
    rw [g1, chg_const, ite_eq_left rfl]

/-! ### At most two changes -/

/-- Length of the first block. -/
def blk : W → ℕ
  | a :: b :: l => if a = b then blk (b :: l) + 1 else 1
  | [_] => 1
  | [] => 0
theorem blk_B (a : Bool) : ∀ i j, blk (B a (i+1) j) = i + 1
  | 0, 0 => rfl
  | 0, j+1 => by rw [B_succ, B_zero, B_succ, blk, ite_eq_right (by cases a <;> simp)]
  | i+1, j => by
    have := blk_B a i j
    rw [B_succ, B_succ, blk, ite_eq_left rfl, ← B_succ, this]

section
variable (RH : W → Prop) (hf hg : W → W)
def F2 (x : W) : W :=
  let v := x.drop 2
  match row x with
  | (true, true) => if RH (hf v) then oo (hf v) else ss (hf v)
  | (true, false) => oo v
  | (false, false) => if blk v % 2 = 1 then so v else oo (f1 v)
  | (false, true) => if blk v % 2 = 1 then (if blk v = 1 then os (fl v) else so (f1 v))
      else if RH v then ss v else oo v
def G2 (x : W) : W :=
  let w := x.drop 2
  match row x with
  | (true, true) => if RH w then so w else ss (hg w)
  | (true, false) => so (fl w)
  | (false, false) => if blk w % 2 = 1 then (if chg w = 0 then os w else oo (g1 w))
      else if RH w then ss (hg w) else so w
  | (false, true) => if blk w % 2 = 1 then oo w else so (g1 w)
end
section
variable {RH : W → Prop} {hf hg : W → W} {v : W}
theorem F2_ss (h : v ≠ []) : F2 RH hf (ss v) = if RH (hf v) then oo (hf v) else ss (hf v) := by
  simp [F2, h, drop_ss h]
theorem F2_os (h : v ≠ []) : F2 RH hf (os v) = oo v := by simp [F2, h, drop_os h]
theorem F2_oo (h : v ≠ []) : F2 RH hf (oo v) = if blk v % 2 = 1 then so v else oo (f1 v) := by
  simp [F2, h, drop_oo h]
theorem F2_so (h : v ≠ []) : F2 RH hf (so v) =
    if blk v % 2 = 1 then (if blk v = 1 then os (fl v) else so (f1 v))
      else if RH v then ss v else oo v := by simp [F2, h, drop_so h]
theorem G2_ss (h : v ≠ []) : G2 RH hg (ss v) = if RH v then so v else ss (hg v) := by
  simp [G2, h, drop_ss h]
theorem G2_os (h : v ≠ []) : G2 RH hg (os v) = so (fl v) := by simp [G2, h, drop_os h]
theorem G2_oo (h : v ≠ []) : G2 RH hg (oo v) =
    if blk v % 2 = 1 then (if chg v = 0 then os v else oo (g1 v))
      else if RH v then ss (hg v) else so v := by simp [G2, h, drop_oo h]
theorem G2_so (h : v ≠ []) : G2 RH hg (so v) = if blk v % 2 = 1 then oo v else so (g1 v) := by
  simp [G2, h, drop_so h]
end

/-- The first-letter flips, by their ends: an even first block and at least three more letters. -/
def Ends (N : ℕ) (r : W) : Prop := ∃ a i j, 2*i + 2 + (2*j + 3) = N ∧ r = B a (2*i+2) (2*j+3)

structure Two (N : ℕ) (hf hg : W → W) : Prop where
  odd : N % 2 = 1
  pos : 5 ≤ N
  mv : Mv (T N 2) hf hg
  ends : ∀ r, St (T N 2) hf (fl r) ↔ Ends N r

theorem Ends.low {N : ℕ} {r : W} (h : Ends N r) : T N 1 r ∧ blk r % 2 = 0 := by
  obtain ⟨a, i, j, e, rfl⟩ := h
  exact ⟨T_B (by omega), by rw [blk_B]; omega⟩

theorem ss_B (a : Bool) (i j : ℕ) : ss (B a (i+1) j) = B a (i+3) j := rfl
theorem oo_const (a : Bool) (i : ℕ) : oo (B a (i+1) 0) = B (!a) 2 (i+1) := by
  rw [B_succ, B_succ, B_succ, B_zero, Bool.not_not]; rfl

namespace Two
variable {N : ℕ} {hf hg : W → W} (d : Two N hf hg)
abbrev F (_ : Two N hf hg) := F2 (Ends N) hf
abbrev G (_ : Two N hf hg) := G2 (Ends N) hg
include d

theorem p1 : 1 ≤ N := by have := d.pos; omega

theorem rh_iff {v : W} (s : T N 2 v) : Ends N (hf v) ↔ hf v = fl v := by
  rw [← d.ends]
  constructor
  · rintro ⟨a, b⟩
    rw [fl_fl] at b
    have := d.mv.inj a s b
    conv_rhs => rw [← this, fl_fl]
  · intro e; rw [e, fl_fl]; exact ⟨s, e⟩
theorem rh_back {r : W} (h : Ends N r) : hf (fl r) = r ∧ hg r = fl r ∧ T N 2 (fl r) := by
  obtain ⟨a, b⟩ := (d.ends r).mpr h
  rw [fl_fl] at b
  exact ⟨b, by have := d.mv.gf a; rwa [b] at this, a⟩

theorem step_mv : Mv (T (N+2) 2) d.F d.G := by
  have hN := d.p1
  have od := d.odd
  have ne := fun {k v} (h : T N k v) => h.len hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · have s' := d.mv.fS s
      rw [F, F2_ss hv]; split_ifs with c
      · exact (T_oo (ne s')).mpr c.low.1
      · exact (T_ss (ne s')).mpr s'
    · have s' := (mv1 hN).fS s
      rw [F, F2_so hv]; split_ifs with c c' c'
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c'; obtain rfl : i = 0 := by omega
        rw [Nat.zero_add, fl_B_one]
        exact (T_os (B_ne _ (by omega))).mpr ((T_zero hN).mpr ⟨_, by rw [show j+1 = N by omega]⟩)
      · exact (T_so (ne s')).mpr s'
      · exact (T_ss hv).mpr (s.mono (by omega))
      · exact (T_oo hv).mpr s
    · have s' := (mv1 hN).fS s
      rw [F, F2_oo hv]; split_ifs with c
      · exact (T_so hv).mpr s
      · exact (T_oo (ne s')).mpr s'
    · rw [F, F2_os hv]; exact (T_oo hv).mpr (s.mono (by omega))
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · rw [G, G2_ss hv]; split_ifs with c
      · exact (T_so hv).mpr c.low.1
      · have := d.mv.gS s; exact (T_ss (ne this)).mpr this
    · have s' := (mv1 hN).gS s
      rw [G, G2_so hv]; split_ifs with c
      · exact (T_oo hv).mpr s
      · exact (T_so (ne s')).mpr s'
    · have s' := (mv1 hN).gS s
      rw [G, G2_oo hv]; split_ifs with c c' c'
      · exact (T_os hv).mpr ⟨s.1, c'.le⟩
      · exact (T_oo (ne s')).mpr s'
      · have := d.mv.gS (s.mono (show 1 ≤ 2 by omega)); exact (T_ss (ne this)).mpr this
      · exact (T_so hv).mpr s
    · obtain ⟨a, rfl⟩ := (T_zero hN).mp s
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      have t : T (M+1) 1 (fl (B a (M+1) 0)) := by
        have := (mv1 hN).gS (T_B (a := a) (i := M) (j := 0) (N := M+1) rfl)
        rwa [g1, chg_const, ite_eq_left rfl] at this
      rw [G, G2_os hv]; exact (T_so (ne t)).mpr t
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · have s' := d.mv.fS s
      rw [F, F2_ss hv]; split_ifs with c
      · rw [G, G2_oo (ne s'), ite_eq_right (by have := c.low.2; omega), ite_eq_left c, d.mv.gf s]
      · rw [G, G2_ss (ne s'), ite_eq_right c, d.mv.gf s]
    · have s' := (mv1 hN).fS s
      rw [F, F2_so hv]; split_ifs with c c' c'
      · have : fl v ≠ [] := by
          obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv; simp [fl]
        rw [G, G2_os this, fl_fl]
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c c'
        obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
        rw [f1_two, G, G2_so (B_ne _ (by omega)), blk_B, ite_eq_right (by omega), g1_B]
      · rw [G, G2_ss hv, ite_eq_left c']
      · rw [G, G2_oo hv, ite_eq_right c, ite_eq_right c']
    · rw [F, F2_oo hv]; split_ifs with c
      · rw [G, G2_so hv, ite_eq_left c]
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c
        obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
        rw [f1_two, G, G2_oo (B_ne _ (by omega)), blk_B, ite_eq_left (by omega), chg_B,
          ite_eq_right (by omega), g1_B]
    · obtain ⟨a, rfl⟩ := (T_zero hN).mp s
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      rw [F, F2_os hv, G, G2_oo hv, blk_B, ite_eq_left od, chg_const, ite_eq_left rfl]
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · rw [G, G2_ss hv]; split_ifs with c
      · rw [F, F2_so hv, ite_eq_right (by have := c.low.2; omega), ite_eq_left c]
      · have := d.mv.gS s
        rw [F, F2_ss (ne this), d.mv.fg s, ite_eq_right c]
    · rw [G, G2_so hv]; split_ifs with c
      · rw [F, F2_oo hv, ite_eq_left c]
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c
        obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
        rw [g1_B, F, F2_so (B_ne _ (by omega)), blk_B, ite_eq_left (by omega),
          ite_eq_right (by omega), f1_two]
    · rw [G, G2_oo hv]; split_ifs with c c' c'
      · rw [F, F2_os hv]
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c
        cases j with
        | zero => exact absurd (chg_const _ _) c'
        | succ j =>
          rw [g1_B, F, F2_oo (B_ne _ (by omega)), blk_B, ite_eq_right (by omega), f1_two]
      · have s2 := s.mono (show 1 ≤ 2 by omega)
        have := d.mv.gS s2
        rw [F, F2_ss (ne this), d.mv.fg s2, ite_eq_left c']
      · rw [F, F2_so hv, ite_eq_right c, ite_eq_right c']
    · obtain ⟨a, rfl⟩ := (T_zero hN).mp s
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      have e : fl (B a (M+1) 0) = B (!a) 1 M := by
        rw [← g1_const, g1, chg_const, ite_eq_left rfl]
      rw [G, G2_os hv, F, e, F2_so (B_ne _ le_rfl), blk_B, ite_eq_left (by omega),
        ite_eq_left rfl, ← e, fl_fl]
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · rw [F, F2_ss hv]; split_ifs with c
      · rw [(d.rh_iff s).mp c]; exact nb_ss_oo hv
      · exact nb_ss (d.mv.nb s) (fun e => c ((d.rh_iff s).mpr e))
    · rw [F, F2_so hv]; split_ifs with c c' c'
      · exact nb_so_os hv
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c c'
        obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
        exact nb_so (nb_f1 hv) (f1_ne _ _ _)
      · exact nb_so_ss hv
      · exact (nb_oo_so hv).symm
    · rw [F, F2_oo hv]; split_ifs with c
      · exact nb_oo_so hv
      · obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
        rw [blk_B] at c
        obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
        exact nb_oo (nb_f1 hv) (f1_ne _ _ _)
    · rw [F, F2_os hv]; exact nb_os_oo hv

theorem step_st {x : W} : St (T (N+2) 2) d.F x ↔
    (∃ r, Ends N r ∧ x = so r) ∨ (∃ v, T N 0 v ∧ x = os v) := by
  have hN := d.p1
  have ne := fun {k v} (h : T N k v) => h.len hN
  constructor
  · rintro ⟨hx, e⟩
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
    · exfalso
      have s' := d.mv.fS s
      rw [fl_ss, F, F2_ss hv] at e; split_ifs at e
      · have := congrArg row e; rw [row_oo (ne s'), row_so hv] at this; simp at this
      · have := congrArg row e; rw [row_ss (ne s'), row_so hv] at this; simp at this
    · have s' := (mv1 hN).fS s
      have fv : fl v ≠ [] := by
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv; simp [fl]
      rw [fl_so, F, F2_so hv] at e; split_ifs at e with c c' c'
      · have := congrArg row e; rw [row_os fv, row_ss hv] at this; simp at this
      · have := congrArg row e; rw [row_so (ne s'), row_ss hv] at this; simp at this
      · exact .inl ⟨v, c', rfl⟩
      · have := congrArg row e; rw [row_oo hv, row_ss hv] at this; simp at this
    · exfalso
      have s' := (mv1 hN).fS s
      rw [fl_oo, F, F2_oo hv] at e; split_ifs at e
      · have := congrArg row e; rw [row_so hv, row_os hv] at this; simp at this
      · have := congrArg row e; rw [row_oo (ne s'), row_os hv] at this; simp at this
    · exact .inr ⟨v, s, rfl⟩
  · rintro (⟨r, c, rfl⟩ | ⟨v, c, rfl⟩)
    · have := c.low
      refine ⟨(T_so (ne this.1)).mpr this.1, ?_⟩
      rw [F, F2_so (ne this.1), ite_eq_right (by omega), ite_eq_left c, fl_so]
    · refine ⟨(T_os (ne c)).mpr c, ?_⟩
      rw [F, F2_os (ne c), fl_os]

theorem step_ends (r : W) : St (T (N+2) 2) d.F (fl r) ↔ Ends (N+2) r := by
  have od := d.odd
  have pos := d.pos
  rw [d.step_st]
  constructor
  · rintro (⟨v, ⟨a, i, j, e, rfl⟩, h⟩ | ⟨v, s, h⟩)
    · rw [← fl_ss] at h; rw [fl_inj h]
      exact ⟨a, i+1, j, by omega, rfl⟩
    · rw [← fl_oo] at h; rw [fl_inj h]
      obtain ⟨a, rfl⟩ := (T_zero d.p1).mp s
      obtain ⟨M, rfl⟩ : ∃ M, N = 2*M+3 := ⟨(N-3)/2, by omega⟩
      exact ⟨!a, 0, M, by omega, oo_const a _⟩
  · rintro ⟨a, i, j, e, rfl⟩
    cases i with
    | succ i => exact .inl ⟨_, ⟨a, i, j, by omega, rfl⟩, by rw [← fl_ss]; rfl⟩
    | zero =>
      refine .inr ⟨B (!a) N 0, (T_zero d.p1).mpr ⟨_, rfl⟩, ?_⟩
      rw [← fl_oo]; congr 1
      have := oo_const (!a) (2*j+2)
      rw [Bool.not_not] at this
      rw [show N = 2*j+2+1 by omega, this]

theorem next : Two (N+2) d.F d.G :=
  ⟨by have := d.odd; omega, by have := d.pos; omega, d.step_mv, d.step_ends⟩

/-- A property that is inherited backwards along `f` except where the next word is constant. -/
def _root_.Rows.Flow (S : W → Prop) (f : W → W) (q : W → Prop) :=
  (∀ x, S x → f x = fl x → q x) ∧ ∀ x, S x → chg (f x) ≠ 0 → q (f x) → q x

theorem mids {q : W → Prop} (h : Flow (T (N+2) 2) d.F q) :
    (∀ v, T N 1 v → q (so v) ∧ q (oo v)) ∧ ∀ v, T N 0 v → q (os v) := by
  have hN := d.p1
  have od := d.odd
  have ne := fun {k v} (h : T N k v) => h.len hN
  have consts : ∀ v, T N 0 v → q (os v) := fun v s =>
    h.1 _ (d.step_st.mpr (.inr ⟨v, s, rfl⟩)).1 (d.step_st.mpr (.inr ⟨v, s, rfl⟩)).2
  refine ⟨?_, consts⟩
  have key : ∀ i a j, i + 1 + j = N → q (so (B a (i+1) j)) ∧ q (oo (B a (i+1) j)) := by
    intro i
    induction i with
    | zero =>
      intro a j e
      have hv := B_ne a (i := 1) (j := j) le_rfl
      have s : T N 1 (B a 1 j) := T_B (i := 0) (by omega)
      have q1 : q (so (B a 1 j)) := by
        refine h.2 _ ((T_so hv).mpr s) ?_ ?_ <;>
          rw [F, F2_so hv, blk_B, ite_eq_left (by omega), ite_eq_left rfl, fl_B_one]
        · rw [chg_os (B_ne _ (by omega))]; omega
        · exact consts _ ((T_zero hN).mpr ⟨_, by rw [show j+1 = N by omega]⟩)
      refine ⟨q1, h.2 _ ((T_oo hv).mpr s) ?_ ?_⟩ <;>
        rw [F, F2_oo hv, blk_B, ite_eq_left (by omega)]
      · rw [chg_so hv]; omega
      · exact q1
    | succ i ih =>
      intro a j e
      obtain ⟨i1, i2⟩ := ih a (j+1) (by omega)
      have hv := B_ne a (i := i+2) (j := j) (by omega)
      have hw := B_ne a (i := i+1) (j := j+1) (by omega)
      have s : T N 1 (B a (i+2) j) := T_B (by omega)
      by_cases c : (i+1+1) % 2 = 1
      · have q1 : q (so (B a (i+2) j)) := by
          refine h.2 _ ((T_so hv).mpr s) ?_ ?_ <;>
            rw [F, F2_so hv, blk_B, ite_eq_left c, ite_eq_right (by omega), f1_two]
          · rw [chg_so hw]; omega
          · exact i1
        refine ⟨q1, h.2 _ ((T_oo hv).mpr s) ?_ ?_⟩ <;> rw [F, F2_oo hv, blk_B, ite_eq_left c]
        · rw [chg_so hv]; omega
        · exact q1
      · have q2 : q (oo (B a (i+2) j)) := by
          refine h.2 _ ((T_oo hv).mpr s) ?_ ?_ <;> rw [F, F2_oo hv, blk_B, ite_eq_right c, f1_two]
          · rw [chg_oo hw]; omega
          · exact i2
        refine ⟨?_, q2⟩
        by_cases r : Ends N (B a (i+2) j)
        · have := d.step_st.mpr (.inl ⟨_, r, rfl⟩)
          exact h.1 _ this.1 this.2
        · refine h.2 _ ((T_so hv).mpr s) ?_ ?_ <;>
            rw [F, F2_so hv, blk_B, ite_eq_right c, ite_eq_right r]
          · rw [chg_oo hv]; omega
          · exact q2
  intro v s
  obtain ⟨a, i, j, e, rfl⟩ := (T_one hN).mp s
  exact key i a j e

/-- Every cycle flips the first letter somewhere. -/
theorem step_meets (m : Meets (T N 2) hf (Ends N)) : Meets (T (N+2) 2) d.F (Ends (N+2)) := by
  have hN := d.p1
  have ne := fun {k v} (h : T N k v) => h.len hN
  intro p k low x hx
  have fl' : Flow (T (N+2) 2) d.F p := by
    refine ⟨fun x s e => ?_, fun x s _ h => by rwa [k s] at h⟩
    rw [← k s]
    refine low _ (d.step_mv.fS s) ((d.step_ends _).mp ?_)
    rw [e, fl_fl]; exact ⟨s, e⟩
  obtain ⟨mid, con⟩ := d.mids fl'
  have top : ∀ v, T N 2 v → p (ss v) := by
    refine fun v s => m (fun v => p (ss v)) ?_ ?_ s
    · intro v s
      have h := k ((T_ss (ne s)).mpr s)
      rw [F, F2_ss (ne s)] at h
      split_ifs at h with c
      · have a := (mid _ c.low.1).2
        have b : p (ss (hf v)) := low _ ((T_ss (ne c.low.1)).mpr (c.low.1.mono (by omega)))
          ((d.step_ends _).mp (by rw [fl_ss]; exact d.step_st.mpr (.inl ⟨_, c, rfl⟩)))
        rw [h] at a; simp [a, b]
      · exact h
    · intro r s c
      exact low _ ((T_ss (ne s)).mpr s)
        ((d.step_ends _).mp (by rw [fl_ss]; exact d.step_st.mpr (.inl ⟨_, c, rfl⟩)))
  obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows hN hx
  · exact top v s
  · exact (mid v s).1
  · exact (mid v s).2
  · exact con v s

/-- Passing to the outer row `ss` keeps the flow property. -/
theorem flow_ss {q : W → Prop} (h : Flow (T (N+2) 2) d.F q) :
    Flow (T N 2) hf (fun v => q (ss v)) := by
  have hN := d.p1
  have ne := fun {k v} (h : T N k v) => h.len hN
  obtain ⟨mid, con⟩ := d.mids h
  have cr : ∀ x, T N 2 x → Ends N (hf x) → q (ss x) := by
    intro x s c
    refine h.2 _ ((T_ss (ne s)).mpr s) ?_ ?_ <;> rw [F, F2_ss (ne s), ite_eq_left c]
    · rw [chg_oo (ne c.low.1)]; omega
    · exact (mid _ c.low.1).2
  refine ⟨fun x s e => cr x s ((d.rh_iff s).mpr e), fun x s e a => ?_⟩
  by_cases c : Ends N (hf x)
  · exact cr x s c
  · refine h.2 _ ((T_ss (ne s)).mpr s) ?_ ?_ <;> rw [F, F2_ss (ne s), ite_eq_right c]
    · rwa [chg_ss]
    · exact a

/-- From the words `os (constant)` one reaches the last end of a first-letter flip. -/
theorem chain {p : W → Prop} (k : Pure (T (N+2) 2) d.F p) (a : Bool) :
    p (ss (B a (N-3) 3)) = p (os (B a N 0)) := by
  have hN := d.p1
  have od := d.odd
  have pos := d.pos
  obtain ⟨M, rfl⟩ : ∃ M, N = 2*M+5 := ⟨(N-5)/2, by omega⟩
  have s0 : T (2*M+5) 0 (B a (2*M+5) 0) := (T_zero hN).mpr ⟨_, rfl⟩
  have s1 : ∀ i j, i+1+j = 2*M+5 → T (2*M+5) 1 (B a (i+1) j) := fun i j e => T_B e
  have n : ∀ i j, B a (i+1) j ≠ [] := fun i j => B_ne _ (by omega)
  have e1 := k ((T_os (n (2*M+4) 0)).mpr s0)
  have e2 := k ((T_oo (n (2*M+4) 0)).mpr (s1 _ _ rfl))
  have e3 := k ((T_so (n (2*M+4) 0)).mpr (s1 _ _ rfl))
  have e4 := k ((T_so (n (2*M+3) 1)).mpr (s1 _ _ rfl))
  have e5 := k ((T_oo (n (2*M+3) 1)).mpr (s1 _ _ rfl))
  have e6 := k ((T_oo (n (2*M+2) 2)).mpr (s1 _ _ rfl))
  have e7 := k ((T_so (n (2*M+2) 2)).mpr (s1 _ _ rfl))
  have e8 := k ((T_so (n (2*M+1) 3)).mpr (s1 _ _ rfl))
  have r1 : ¬ Ends (2*M+5) (B a (2*M+3+1) 1) := by
    rintro ⟨b, i, j, e, h⟩; have := B_inj h; omega
  have r3 : Ends (2*M+5) (B a (2*M+1+1) 3) := ⟨a, M, 0, by omega, rfl⟩
  rw [F, F2_os (n _ _)] at e1
  rw [F, F2_oo (n _ _), blk_B, ite_eq_left (by omega)] at e2
  rw [F, F2_so (n _ _), blk_B, ite_eq_left (by omega), ite_eq_right (by omega), f1_two] at e3
  rw [F, F2_so (n _ _), blk_B, ite_eq_right (by omega), ite_eq_right r1] at e4
  rw [F, F2_oo (n _ _), blk_B, ite_eq_right (by omega), f1_two] at e5
  rw [F, F2_oo (n _ _), blk_B, ite_eq_left (by omega)] at e6
  rw [F, F2_so (n _ _), blk_B, ite_eq_left (by omega), ite_eq_right (by omega), f1_two] at e7
  rw [F, F2_so (n _ _), blk_B, ite_eq_right (by omega), ite_eq_left r3] at e8
  rw [show 2*M+5-3 = 2*M+1+1 by omega, e8, e7, e6, e5, e4, e3, e2, e1]
end Two
end
end Rows
