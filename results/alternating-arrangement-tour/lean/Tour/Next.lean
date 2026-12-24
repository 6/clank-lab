import Tour.Four
import Tour.Double

/-! From one level to the next. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

theorem Wd_len (m : ℕ) (a : Bool) : (Wd m a).length = 2*m+5 := by simp [Wd, B_len]
theorem Wd_succ (m : ℕ) (a : Bool) : ∃ y, y ≠ [] ∧ Wd (m+1) a = oo y :=
  ⟨(!a) :: B a (2*(m+1)+2) 0, by simp, by simp [Wd, oo]⟩
theorem ss_ne_Wd {m : ℕ} {a : Bool} {y : W} (h : y ≠ []) : ss y ≠ Wd (m+1) a := by
  obtain ⟨z, hz, e⟩ := Wd_succ m a
  rw [e]; intro e; have := congrArg row e; rw [row_ss h, row_oo hz] at this; simp at this
theorem X_ne_Wd : ∀ m a b, X m a ≠ Wd m b
  | 0, a, b => by cases a <;> cases b <;> decide
  | m+1, a, b => ss_ne_Wd (X_ne m a)
theorem Z_ne_Wd : ∀ m a b, Z m a ≠ Wd m b
  | 0, a, b => by cases a <;> cases b <;> decide
  | m+1, a, b => ss_ne_Wd (Z_ne m a)

theorem Word.ne {m : ℕ} {s : Bool → W} (h : Word m s) (a : Bool) : s a ≠ [] := by
  obtain ⟨l, e⟩ := h.head a; simp [e]
theorem Word.next {m : ℕ} {s : Bool → W} (h : Word m s) : Word (m+1) (fun a => ss (s a)) := by
  refine ⟨fun a => ?_, fun a => (T_ss (h.ne a)).mpr (h.mem a), fun a b e => ?_, fun a b e => ?_,
    fun a b => ss_ne_Wd (h.ne a)⟩
  · obtain ⟨l, e⟩ := h.head a; exact ⟨a :: a :: l, by simp only [e]; rfl⟩
  · exact h.z a b ((ss_inj (h.ne a) (Z_ne m b)).mp e)
  · exact h.x a b ((ss_inj (h.ne a) (X_ne m b)).mp e)

theorem X_not_ends (m : ℕ) (a : Bool) : ¬ Ends (2*m+5) (X m a) := by
  rintro ⟨b, i, j, _, h⟩; have := congrArg chg h; rw [X_chg, chg_B] at this; omega
theorem Z_not_ends (m : ℕ) (a : Bool) : ¬ Ends (2*m+5) (Z m a) := by
  rintro ⟨b, i, j, _, h⟩; have := congrArg chg h; rw [Z_chg, chg_B] at this; omega

/-- The induction step. -/
theorem Lev.next {m : ℕ} {f g : ℕ → W → W} {u v u' v' : Bool → W} (L : Lev m f g u v u' v')
    (four : ∃ F G, Out m f u' v' 4 F G) :
    ∃ f' g' : ℕ → W → W, ∃ x y x' y' : Bool → W, Lev (m+1) f' g' x y x' y' ∧
      ∃ F G, Out (m+1) f' x' y' 4 F G := by
  have fam : ∀ k, ∃ F G, 3 ≤ k → k ≤ 2*m+5 → Out m f u' v' k F G := by
    intro k
    by_cases h : 3 ≤ k ∧ k ≤ 2*m+5
    · obtain ⟨h1, h2⟩ := h
      have : ∃ F G, Out m f u' v' k F G := by
        rcases Nat.lt_or_ge k 5 with c | c
        · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
          · exact L.out3
          · exact four
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
          by_cases c' : j + 2 ≤ 2*m+3
          · exact L.outMid (by omega) c'
          · exact L.outTop (by omega) (by omega)
      obtain ⟨F, G, h⟩ := this
      exact ⟨F, G, fun _ _ => h⟩
    · exact ⟨id, id, fun a b => absurd ⟨a, b⟩ h⟩
  choose Fk Gk hk using fam
  have two := L.two
  have cubeN : ∀ {k}, 2*m+4 ≤ k → ∀ {z}, T (2*m+5) k z ↔ Cu (2*m+5) z := fun h {z} =>
    T_cube (by omega) (by omega)
  have cube : ∀ {k}, 2*m+6 ≤ k → ∀ {z}, T (2*m+7) k z ↔ Cu (2*m+7) z := fun h {z} =>
    T_cube (by omega) (by omega)
  have toCu : T (2*m+5) (2*m+5) = Cu (2*m+5) := by
    funext z; exact propext (cubeN (by omega))
  have mvt := L.mv (2*m+5) (by omega) le_rfl
  rw [toCu] at mvt
  have keep : ∀ z, Cu (2*m+5) z → f (2*m+5) z ≠ fl z := fun z s e =>
    L.none (2*m+5) (by omega) le_rfl z ⟨(cubeN (by omega)).mpr s, e⟩
  have hhalf := L.half (2*m+5) (by omega) le_rfl
  rw [toCu] at hhalf
  obtain ⟨t, ti, mv', none', half', im⟩ := double (by omega) mvt keep hhalf (Wd m)
    (fun a => ⟨_, rfl⟩) (Wd_len m)
  let f' : ℕ → W → W := fun k => if k = 2 then two.F else if k ≤ 2*m+5 then Fk k else t
  let g' : ℕ → W → W := fun k => if k = 2 then two.G else if k ≤ 2*m+5 then Gk k else ti
  have f2 : f' 2 = two.F := by simp [f']
  have g2' : g' 2 = two.G := by simp [g']
  have fk : ∀ {k}, 3 ≤ k → k ≤ 2*m+5 → f' k = Fk k := by
    intro k h h'; simp only [f']; rw [ite_eq_right (by omega), ite_eq_left h']
  have gk : ∀ {k}, 3 ≤ k → k ≤ 2*m+5 → g' k = Gk k := by
    intro k h h'; simp only [g']; rw [ite_eq_right (by omega), ite_eq_left h']
  have ft : ∀ {k}, 2*m+6 ≤ k → f' k = t := by
    intro k h; simp only [f']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have gt : ∀ {k}, 2*m+6 ≤ k → g' k = ti := by
    intro k h; simp only [g']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have tT : ∀ {k}, 2*m+6 ≤ k → T (2*m+7) k = Cu (2*m+7) := fun h => by
    funext z; exact propext (cube h)
  have ne := fun {k w} (h : T (2*m+5) k w) => h.len (by omega)
  have st2 : ∀ z, St (T (2*m+7) 2) (f' 2) z ↔
      (∃ r, Ends (2*m+5) r ∧ z = so r) ∨ (∃ w, T (2*m+5) 0 w ∧ z = os w) := by
    intro z; rw [f2]; exact two.step_st
  have stk : ∀ {k}, 3 ≤ k → k ≤ 2*m+5 → ∀ z, St (T (2*m+7) k) (f' k) z ↔
      (∃ r, St (T (2*m+5) k) (f k) (fl r) ∧ z = so r) ∨
        (∃ v, Q0 (2*m+5) f k v ∧ z = os v) := by
    intro k h h' z; rw [fk h h']; exact (hk k h h').st z
  have q0ne : ∀ {k w}, 3 ≤ k → k ≤ 2*m+5 → Q0 (2*m+5) f k w → w ≠ [] := by
    intro k w h h' c
    unfold Q0 at c; split_ifs at c
    · exact ne c
    · exact ne c.1
  have rne : ∀ {k r}, St (T (2*m+5) k) (f k) (fl r) → r ≠ [] := by
    rintro k r c rfl; exact absurd c.1.1 (by simp [fl])
  have nst : ∀ {k}, 2*m+6 ≤ k → ∀ z, ¬ St (T (2*m+7) k) (f' k) z := by
    intro k h z; rw [ft h, tT h]; exact none' z
  -- a word of the outer row that is no start below
  have so_no : ∀ k, 2 ≤ k → k ≤ 2*m+7 → ∀ y, y ≠ [] → ¬ Ends (2*m+5) y →
      (3 ≤ k → k ≤ 2*m+5 → ¬ St (T (2*m+5) k) (f k) (fl y)) →
      ¬ St (T (2*m+7) k) (f' k) (so y) := by
    intro k h h' y hy n1 n2 c
    rcases (by omega : k = 2 ∨ (3 ≤ k ∧ k ≤ 2*m+5) ∨ 2*m+6 ≤ k) with rfl | ⟨h1, h2⟩ | h1
    · rcases (st2 _).mp c with ⟨r, hr, e⟩ | ⟨w, hw, e⟩
      · rw [so_inj hy (ne hr.low.1)] at e; exact n1 (e ▸ hr)
      · have := congrArg row e; rw [row_so hy, row_os (ne hw)] at this; simp at this
    · rcases (stk h1 h2 _).mp c with ⟨r, hr, e⟩ | ⟨w, hw, e⟩
      · rw [so_inj hy (rne hr)] at e; exact n2 h1 h2 (e ▸ hr)
      · have := congrArg row e; rw [row_so hy, row_os (q0ne h1 h2 hw)] at this; simp at this
    · exact nst h1 _ c
  have tt : ∀ a, t (ss (v' a)) = ss (u' a) ∧ t (ss (v a)) = ss (u a) := by
    intro a
    obtain ⟨h1, h2⟩ := L.top (2*m+5) (by omega) le_rfl a
    have c1 := (L.wu'.mem a).1
    have c2 := (L.wu.mem a).1
    constructor
    · have := im (u' a) c1 (fun b => by rw [h2]; exact L.wv'.w a b); rwa [h2] at this
    · have := im (u a) c2 (fun b => by rw [h1]; exact L.wv.w a b); rwa [h1] at this
  have L' : Lev (m+1) f' g' (fun a => ss (v' a)) (fun a => ss (u' a)) (fun a => ss (v a))
      (fun a => ss (u a)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, L.wv'.next, L.wu'.next,
      L.wv.next, L.wu.next, ?_, ?_, ?_, ?_⟩
    · rw [f2, g2']; exact two.next
    · rw [f2]; exact two.step_meets L.meets
    · intro q hq
      rw [f2] at hq
      obtain ⟨h1, h2⟩ := L.flow _ (two.flow_ss hq)
      obtain ⟨mid, _⟩ := two.mids hq
      refine ⟨h1, fun r hr hn => ?_⟩
      rcases two.step_st.mp ((two.step_ends r).mpr hr) with ⟨r', c, e⟩ | ⟨w, c, e⟩
      · have : r = ss r' := by rw [← fl_fl r, e, fl_so]
        subst this
        refine h2 r' c (fun a z => hn a ?_)
        rw [z]; rfl
      · have : r = oo w := by rw [← fl_fl r, e, fl_os]
        rw [this]; exact (mid w (c.mono (by omega))).2
    · intro k h h'
      rcases (by omega : k = 2 ∨ (3 ≤ k ∧ k ≤ 2*m+5) ∨ 2*m+6 ≤ k) with rfl | ⟨h1, h2⟩ | h1
      · rw [f2, g2']; exact two.step_mv
      · rw [fk h1 h2, gk h1 h2]; exact (hk k h1 h2).mv
      · rw [ft h1, gt h1]; show Mv (T (2*m+7) k) t ti; rw [tT h1]; exact mv'
    · intro k h h' z s
      rw [s.2]
      rcases (by omega : k = 2 ∨ (3 ≤ k ∧ k ≤ 2*m+5) ∨ 2*m+6 ≤ k) with rfl | ⟨h1, h2⟩ | h1
      · rcases (st2 _).mp s with ⟨r, hr, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [fl_so]; exact lo_ss (ne hr.low.1)
        · rw [fl_os]; exact lo_oo (ne hw)
      · rcases (stk h1 h2 _).mp s with ⟨r, hr, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [fl_so]; exact lo_ss (rne hr)
        · rw [fl_os]; exact lo_oo (q0ne h1 h2 hw)
      · exact absurd s (nst h1 z)
    · intro k h ev h' z
      rcases (by omega : k = 2 ∨ (4 ≤ k ∧ k + 1 ≤ 2*m+5) ∨ 2*m+6 ≤ k) with rfl | ⟨h1, h2⟩ | h1
      · refine (st2 z).trans (Iff.trans ?_ (stk (k := 3) le_rfl (by omega) z).symm)
        refine or_congr (exists_congr fun r => and_congr ?_ Iff.rfl)
          (exists_congr fun w => and_congr ?_ Iff.rfl)
        · rw [← two.ends r]; exact L.pair 2 le_rfl rfl (by omega) _
        · rw [Q0, ite_eq_left rfl]
      · refine (stk (by omega) (by omega) z).trans
          (Iff.trans ?_ (stk (k := k+1) (by omega) h2 z).symm)
        refine or_congr (exists_congr fun r => and_congr ?_ Iff.rfl)
          (exists_congr fun w => and_congr ?_ Iff.rfl)
        · exact L.pair k h ev h2 _
        · rw [Q0, ite_eq_right (by omega), Q0, ite_eq_right (by omega)]
          have := L.pair (k-2) (by omega) (by omega) (by omega) w
          rwa [show k - 2 + 1 = k + 1 - 2 by omega] at this
      · exact iff_of_false (nst h1 z) (nst (k := k+1) (by omega) z)
    · intro k h h' h2
      have h1 : 3 ≤ k := by
        by_contra c; have := h2 (by omega); omega
      rw [fk h1 (by omega)]; exact (hk k h1 (by omega)).conn
    · intro k h h' a
      have key : ∃ l, os (Z m a) = a :: l := ⟨_, rfl⟩
      rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h1
      · obtain ⟨l, e⟩ := key
        exact ⟨l, by rw [← e]; exact (st2 _).mpr (.inr ⟨_, Z_T0 m a, rfl⟩)⟩
      · obtain ⟨l, e⟩ := key
        have h0 : Q0 (2*m+5) f 3 (Z m a) := by rw [Q0, ite_eq_left rfl]; exact Z_T0 m a
        exact ⟨l, e ▸ (stk le_rfl (by omega) _).mpr (.inr ⟨_, h0, rfl⟩)⟩
      · obtain ⟨l, hl⟩ := L.ex (k-2) (by omega) (by omega) a
        exact ⟨(!a) :: a :: l, (stk (by omega) (by omega) _).mpr
          (.inr ⟨a :: l, by rw [Q0, ite_eq_right (by omega)]; exact hl, rfl⟩)⟩
    · intro k h h'
      rw [ft (by omega)]
      show ∀ p, Pure (T (2*m+7) k) t p → ∀ a l l', T (2*m+7) k (a :: l) → T (2*m+7) k (a :: l') → _
      rw [tT (by omega)]; exact half'
    · intro k h h'; exact nst (by omega)
    · intro k h h' a
      rcases (by omega : k = 2 ∨ (3 ≤ k ∧ k ≤ 2*m+5) ∨ 2*m+6 ≤ k) with rfl | ⟨h1, h2⟩ | h1
      · refine ⟨fun s => ?_, fun s => absurd (by unfold sgn; rfl) s⟩
        rw [f2, Z_succ, X_succ, Two.F, F2_ss (Z_ne m a), (L.e 2 le_rfl (by omega) a).1 s,
          ite_eq_right (X_not_ends m a)]
      · rw [fk h1 h2]; exact (hk k h1 h2).e a
      · rw [ft h1]
        have ed := L.e (2*m+5) (by omega) le_rfl a
        have sg : sgn k ↔ ¬ sgn (2*m+5) := by unfold sgn; omega
        constructor
        · intro s
          have e := ed.2 (sg.mp s)
          have := im (X m a) (X_len m a) (fun b => by rw [e]; exact Z_ne_Wd m a b)
          rwa [e] at this
        · intro s
          have e := ed.1 (by tauto)
          have := im (Z m a) (Z_T0 m a).1 (fun b => by rw [e]; exact X_ne_Wd m a b)
          rwa [e] at this
    · intro k h h' a
      rw [fk h (by omega)]; exact (hk k h (by omega)).eg a
    · intro k h h' a
      rw [X_succ, fl_ss]
      exact so_no k h h' _ (X_ne m a) (X_not_ends m a) (fun h1 h2 => L.nx k (by omega) h2 a)
    · intro k h h' a
      rw [Z_succ, fl_ss]
      exact so_no k h h' _ (Z_ne m a) (Z_not_ends m a) (fun h1 h2 => L.nz k (by omega) h2 a)
    · intro a b e
      exact (L.vv b a) ((ss_inj (L.wv'.ne a) (L.wv.ne b)).mp e).symm
    · intro a b e
      exact (L.uu b a) ((ss_inj (L.wu'.ne a) (L.wu.ne b)).mp e).symm
    · intro k h h' a; rw [ft (by omega)]; exact tt a
    · intro k h h' a
      rw [fk (by omega) (by omega)]; exact (hk k (by omega) (by omega)).ret (by omega) a
  refine ⟨f', g', _, _, _, _, L', L.out4 L' f2 ?_⟩
  intro z
  exact stk (k := 4) (by omega) (by omega) z
end
end Rows
