import Tour.Two

/-! The level structure and the generic part of the step. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

def Z (m : ℕ) (a : Bool) : W := B a (2*m+5) 0
def X : ℕ → Bool → W
  | 0, a => [a, !a, a, a, a]
  | m+1, a => ss (X m a)
theorem Z_succ (m : ℕ) (a : Bool) : Z (m+1) a = ss (Z m a) := rfl
theorem X_succ (m : ℕ) (a : Bool) : X (m+1) a = ss (X m a) := rfl

theorem X_head : ∀ m a, ∃ l, X m a = a :: l
  | 0, _ => ⟨_, rfl⟩
  | m+1, a => by obtain ⟨l, h⟩ := X_head m a; exact ⟨a :: a :: l, by rw [X_succ, h]; rfl⟩
theorem Z_head (m : ℕ) (a : Bool) : ∃ l, Z m a = a :: l := ⟨_, rfl⟩
theorem X_ne (m : ℕ) (a : Bool) : X m a ≠ [] := by obtain ⟨l, h⟩ := X_head m a; simp [h]
theorem Z_ne (m : ℕ) (a : Bool) : Z m a ≠ [] := by obtain ⟨l, h⟩ := Z_head m a; simp [h]
theorem X_len : ∀ m a, (X m a).length = 2*m+5
  | 0, _ => rfl
  | m+1, a => by rw [X_succ, len_ss (X_ne m a), X_len m a]; omega
theorem X_chg : ∀ m a, chg (X m a) = 2
  | 0, a => by cases a <;> rfl
  | m+1, a => by rw [X_succ, chg_ss, X_chg m a]
theorem Z_chg (m : ℕ) (a : Bool) : chg (Z m a) = 0 := chg_const _ _
theorem X_T (m : ℕ) (a : Bool) : T (2*m+5) 2 (X m a) := ⟨X_len m a, (X_chg m a).le⟩
theorem Z_T0 (m : ℕ) (a : Bool) : T (2*m+5) 0 (Z m a) := ⟨by simp [Z, B_len], (Z_chg m a).le⟩
theorem ZX_nb : ∀ m a, Nb (Z m a) (X m a)
  | 0, a => .tail a (by simpa [Z, X, B] using Nb.head a [a, a, a])
  | m+1, a => by
    have h := ZX_nb m a
    refine nb_ss h ?_
    obtain ⟨l, e⟩ := X_head m a
    obtain ⟨l', e'⟩ := Z_head m a
    rw [e, e']; intro z; have := (List.cons.inj z).1; cases a <;> simp at this
theorem X_ne_Z (m : ℕ) (a b : Bool) : X m a ≠ Z m b := by
  intro e; have := congrArg chg e; rw [X_chg, Z_chg] at this; omega
theorem Z_lo (m : ℕ) (a : Bool) : Lo (Z m a) := rfl
theorem X_lo (m : ℕ) (a : Bool) : Lo (X (m+1) a) := lo_ss (X_ne m a)
theorem X0_lo (a : Bool) : ¬ Lo (X 0 a) := by cases a <;> simp [X, Lo]
/-- Two words with the same first letter are not swapped by `fl`. -/
theorem ne_fl {a : Bool} {l m : W} : (a :: l) ≠ fl (a :: m) := by
  intro z; have := (List.cons.inj z).1; cases a <;> simp at this
theorem Z_ne_flX (m : ℕ) (a : Bool) : Z m a ≠ fl (X m a) := by
  obtain ⟨l, e⟩ := X_head m a; obtain ⟨l', e'⟩ := Z_head m a; rw [e, e']; exact ne_fl
theorem X_ne_flZ (m : ℕ) (a : Bool) : X m a ≠ fl (Z m a) := by
  obtain ⟨l, e⟩ := X_head m a; obtain ⟨l', e'⟩ := Z_head m a; rw [e, e']; exact ne_fl

theorem chg_fl_le (x : W) : chg (fl x) ≤ chg x + 1 := by
  match x with
  | [] => simp [fl]
  | [a] => simp [fl, chg]
  | a :: b :: l => cases a <;> cases b <;> simp [fl, chg] <;> omega
theorem T_fl {N k : ℕ} {x : W} (h : T N k x) : T N (k+1) (fl x) := by
  refine ⟨?_, (chg_fl_le x).trans (by have := h.2; omega)⟩
  rw [← h.1]; cases x <;> rfl
theorem T_fl' {N k j : ℕ} {x : W} (h : T N k x) (e : k + 1 ≤ j) : T N j (fl x) := (T_fl h).mono e

/-- Edges used with alternating direction. -/
def sgn (k : ℕ) : Prop := (k / 2) % 2 = 1
def Dir (b : Prop) (F : W → W) (x y : W) : Prop := (b → F x = y) ∧ (¬ b → F y = x)

theorem sgn_two (k : ℕ) : sgn (k+2) ↔ ¬ sgn k := by unfold sgn; omega
theorem sgn_odd {k : ℕ} (h : k % 2 = 0) : sgn (k+1) ↔ sgn k := by unfold sgn; omega
theorem sgn_even {k : ℕ} (h : k % 2 = 1) : sgn (k+1) ↔ ¬ sgn k := by unfold sgn; omega

theorem Dir.rev {S : W → Prop} {f g : W → W} (h : Mv S f g) {b c : Prop} {x y : W} (sx : S x)
    (sy : S y) (d : Dir b f x y) (e : c ↔ ¬ b) : Dir c g x y := by
  constructor
  · intro hc; have := h.gf sy; rwa [d.2 (e.mp hc)] at this
  · intro hc; have := h.gf sx; rwa [d.1 (by tauto)] at this
theorem Dir.congr {b c : Prop} {F : W → W} {x y : W} (d : Dir b F x y) (e : c ↔ b) :
    Dir c F x y := ⟨fun h => d.1 (e.mp h), fun h => d.2 (fun z => h (e.mpr z))⟩

/-- The set of starts coming from the inner permutation. -/
def Q0 (N : ℕ) (f : ℕ → W → W) (k : ℕ) (v : W) : Prop :=
  if k = 3 then T N 0 v else St (T N (k-2)) (f (k-2)) v

/-- What the step has to deliver for one value of `k`. -/
structure Out (m : ℕ) (f : ℕ → W → W) (u' v' : Bool → W) (k : ℕ) (F G : W → W) : Prop where
  mv : Mv (T (2*m+7) k) F G
  st : ∀ x, St (T (2*m+7) k) F x ↔
    (∃ r, St (T (2*m+5) k) (f k) (fl r) ∧ x = so r) ∨ (∃ v, Q0 (2*m+5) f k v ∧ x = os v)
  conn : Conn (T (2*m+7) k) F
  e : ∀ a, Dir (sgn k) F (Z (m+1) a) (X (m+1) a)
  eg : ∀ a, Dir (sgn k) F (fl (X (m+1) a)) (fl (Z (m+1) a))
  ret : 2*m+4 ≤ k → ∀ a, F (ss (u' a)) = ss (v' a)

/-- The special word of level `m`, never the source of an edge that is still needed. -/
def Wd (m : ℕ) (a : Bool) : W := a :: a :: (!a) :: B a (2*m+2) 0

/-- Words for the joins at the top. -/
structure Word (m : ℕ) (s : Bool → W) : Prop where
  head : ∀ a, ∃ l, s a = a :: l
  mem : ∀ a, T (2*m+5) 2 (s a)
  z : ∀ a b, s a ≠ Z m b
  x : ∀ a b, s a ≠ X m b
  w : ∀ a b, s a ≠ Wd m b

/-- All circuits for words of length `2m+5`. -/
structure Lev (m : ℕ) (f g : ℕ → W → W) (u v u' v' : Bool → W) : Prop where
  two : Two (2*m+5) (f 2) (g 2)
  meets : Meets (T (2*m+5) 2) (f 2) (Ends (2*m+5))
  flow : ∀ q, Flow (T (2*m+5) 2) (f 2) q → (∀ a, q (X m a)) ∧
    ∀ r, Ends (2*m+5) r → (∀ a, r ≠ B a (2*m+2) 3) → q r
  mv : ∀ k, 2 ≤ k → k ≤ 2*m+5 → Mv (T (2*m+5) k) (f k) (g k)
  lo : ∀ k, 2 ≤ k → k ≤ 2*m+5 → ∀ x, St (T (2*m+5) k) (f k) x → Lo (f k x)
  pair : ∀ k, 2 ≤ k → k % 2 = 0 → k + 1 ≤ 2*m+5 → ∀ x,
    St (T (2*m+5) k) (f k) x ↔ St (T (2*m+5) (k+1)) (f (k+1)) x
  conn : ∀ k, 2 ≤ k → k ≤ 2*m+3 → (k = 2 → m = 0) → Conn (T (2*m+5) k) (f k)
  ex : ∀ k, 2 ≤ k → k ≤ 2*m+3 → ∀ a, ∃ l, St (T (2*m+5) k) (f k) (a :: l)
  half : ∀ k, 2*m+4 ≤ k → k ≤ 2*m+5 → ∀ p, Pure (T (2*m+5) k) (f k) p → ∀ a l l',
    T (2*m+5) k (a :: l) → T (2*m+5) k (a :: l') → p (a :: l) = p (a :: l')
  none : ∀ k, 2*m+4 ≤ k → k ≤ 2*m+5 → ∀ x, ¬ St (T (2*m+5) k) (f k) x
  e : ∀ k, 2 ≤ k → k ≤ 2*m+5 → ∀ a, Dir (sgn k) (f k) (Z m a) (X m a)
  eg : ∀ k, 3 ≤ k → k ≤ 2*m+3 → ∀ a, Dir (sgn k) (f k) (fl (X m a)) (fl (Z m a))
  nx : ∀ k, 2 ≤ k → k ≤ 2*m+5 → ∀ a, ¬ St (T (2*m+5) k) (f k) (fl (X m a))
  nz : ∀ k, 2 ≤ k → k ≤ 2*m+5 → ∀ a, ¬ St (T (2*m+5) k) (f k) (fl (Z m a))
  wu : Word m u
  wv : Word m v
  wu' : Word m u'
  wv' : Word m v'
  uu : ∀ a b, u a ≠ u' b
  vv : ∀ a b, v a ≠ v' b
  top : ∀ k, 2*m+4 ≤ k → k ≤ 2*m+5 → ∀ a, f k (u a) = v a ∧ f k (u' a) = v' a
  opp : ∀ k, 2*m+2 ≤ k → k ≤ 2*m+3 → ∀ a, f k (v a) = u a

/-- The inner permutation. -/
def qF (f : ℕ → W → W) (j : ℕ) : W → W := if j = 1 then g1 else f j
def qG (g : ℕ → W → W) (j : ℕ) : W → W := if j = 1 then f1 else g j
def kF (f g : ℕ → W → W) (j : ℕ) : W → W := if j % 2 = 1 then f (j+1) else g (j+1)
def kG (f g : ℕ → W → W) (j : ℕ) : W → W := if j % 2 = 1 then g (j+1) else f (j+1)

namespace Lev
variable {m : ℕ} {f g : ℕ → W → W} {u v u' v' : Bool → W} (L : Lev m f g u v u' v')
include L

theorem start_not_lo {k : ℕ} (h : 2 ≤ k) (h' : k ≤ 2*m+5) {x : W}
    (s : St (T (2*m+5) k) (f k) x) : ¬ Lo x := by
  have := L.lo k h h' x s
  rw [s.2, lo_fl (by rw [s.1.1]; omega)] at this; exact this

omit L in
theorem q_iff {j : ℕ} (h : 1 ≤ j) (r : W) :
    St (T (2*m+5) j) (qF f j) r ↔ Q0 (2*m+5) f (j+2) r := by
  unfold qF Q0
  by_cases c : j = 1
  · subst c; simp [st1 (show 2 ≤ 2*m+5 by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl

theorem conn_q {j : ℕ} (h : 1 ≤ j) (h' : j ≤ 2*m+3) (c : j = 2 → m = 0) :
    Conn (T (2*m+5) j) (qF f j) := by
  unfold qF
  split_ifs with q
  · subst q
    exact fun p k => conn1 (by omega) p (k.symm (mv1 (by omega)).symm)
  · exact L.conn j (by omega) h' c

/-- The generic step data; the middle permutation may be exchanged. -/
theorem data {j : ℕ} (h : 1 ≤ j) (h' : j + 2 ≤ 2*m+5) {kf kg : W → W}
    (mvK : Mv (T (2*m+5) (j+1)) kf kg)
    (stop : ∀ v, T (2*m+5) (j+1) v → kf v = fl v →
      St (T (2*m+5) (j+2)) (f (j+2)) (fl (kf v)) ∨ Q0 (2*m+5) f (j+2) (kf v)) :
    Data (2*m+5) j (f (j+2)) (g (j+2)) kf kg (qF f j) (qG g j) := by
  have rlo : ∀ r, St (T (2*m+5) (j+2)) (f (j+2)) (fl r) → Lo r := by
    intro r c
    have := L.start_not_lo (by omega) h' c
    have len := c.1.1
    have : ¬ Lo (fl r) := this
    rw [lo_fl (by have : (fl r).length = r.length := by cases r <;> rfl
                  omega)] at this
    tauto
  refine ⟨by omega, L.mv _ (by omega) h', mvK, ?_, ?_, ?_, ?_⟩
  · unfold qF qG
    split_ifs with q
    · subst q; exact (mv1 (by omega)).symm
    · exact L.mv j (by omega) (by omega)
  · intro r c
    have a := chg_fl_of_lo (rlo r c)
    have b := c.1
    refine ⟨?_, by have := b.2; omega⟩
    rw [← b.1]; cases r <;> rfl
  · intro r c c'
    by_cases q : j = 1
    · subst q
      have e1 : St (T (2*m+5) 2) (f 2) (fl r) := (L.pair 2 le_rfl rfl (by omega) _).mpr c
      obtain ⟨a, i, i', e, rfl⟩ := (L.two.ends r).mp e1
      have := ((q_iff le_rfl _).mp c')
      simp only [Q0, ite_true] at this
      have t := this.2
      rw [chg_B] at t; omega
    · have := (q_iff h r).mp c'
      rw [Q0, ite_eq_right (by omega)] at this
      exact L.start_not_lo (by omega) (by omega) this (rlo r c)
  · intro v s e
    rcases stop v s e with c | c
    · exact .inl c
    · exact .inr ((q_iff h _).mpr c)

/-- The usual middle permutation. -/
theorem data' {j : ℕ} (h : 1 ≤ j) (h' : j + 2 ≤ 2*m+5) :
    Data (2*m+5) j (f (j+2)) (g (j+2)) (kF f g j) (kG f g j) (qF f j) (qG g j) := by
  have mvk := L.mv (j+1) (by omega) (by omega)
  refine L.data h h' ?_ ?_
  · unfold kF kG; split_ifs
    · exact mvk
    · exact mvk.symm
  · intro x s e
    unfold kF at e ⊢
    split_ifs at e ⊢ with q
    · left
      rw [e, fl_fl]
      exact (L.pair (j+1) (by omega) (by omega) (by omega) x).mp ⟨s, e⟩
    · right
      rw [Q0, ite_eq_right (by omega)]
      refine (L.pair j (by omega) (by omega) (by omega) _).mpr ⟨mvk.gS s, ?_⟩
      rw [mvk.fg s, e, fl_fl]

/-- Every cycle of the middle permutation has a root. -/
theorem roots {j : ℕ} (h : 1 ≤ j) (h' : j + 2 ≤ 2*m+5) :
    Meets (T (2*m+5) (j+1)) (kF f g j)
      (fun r => (L.data' h h').RH r ∨ (L.data' h h').RP r) := by
  by_cases q : j = 1
  · subst q
    intro p k low x s
    refine L.meets p k ?_ s
    intro r sr hr
    exact low r sr (.inl ((L.pair 2 le_rfl rfl (by omega) _).mp ((L.two.ends r).mpr hr)))
  · intro p k low x s
    have k' : Pure (T (2*m+5) (j+1)) (f (j+1)) p := by
      unfold kF at k; split_ifs at k
      · exact k
      · exact k.symm (L.mv (j+1) (by omega) (by omega)).symm
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (s.len (by omega))
    obtain ⟨l', hl⟩ := L.ex j (by omega) (by omega) a
    have t : T (2*m+5) (j+1) (a :: l') := hl.1.mono (by omega)
    have pr : p (a :: l') := low _ t (.inr ((q_iff h _).mpr (by
      rw [Q0, ite_eq_right (by omega)]; exact hl)))
    by_cases c : j + 1 ≤ 2*m+3
    · rw [L.conn (j+1) (by omega) c (by omega) p k' s t]; exact pr
    · rw [L.half (j+1) (by omega) (by omega) p k' a l l' s t]; exact pr
end Lev
end
end Rows
