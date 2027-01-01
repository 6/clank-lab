import SR.Step
set_option linter.unusedVariables false
namespace SR

/-- endpoints of Player 2's winning edge are already used -/
theorem win_used {p : Pos} (hs : WF p) {u v} (f : Free p u v) (g : HasG (addE p.B u v)) (nG : ¬ HasG p.B) :
    ∃ a, p.B u a = true ∧ ∃ b, p.B v b = true := by
  obtain ⟨x, y, a, b, c, d, hd, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := g
  have hd' := hd; unfold D6 at hd'
  have sB := hs.sB
  have key : ∀ w, w = u ∨ w = v → ∃ r, p.B w r = true := by
    intro w hw
    refine Classical.byContradiction fun hn => ?_
    have hn : ∀ r, p.B w r = false := fun r => nb fun e => hn ⟨r, e⟩
    have hn' : ∀ r, p.B r w = false := fun r => by rw [sB]; exact hn r
    have q : ∃ o, ∀ r, (addE p.B u v w r = true → r = o) ∧ (addE p.B u v r w = true → r = o) := by
      rcases hw with rfl | rfl
      · exact ⟨v, fun r => by simp only [addE, hn, hn']; grind⟩
      · exact ⟨u, fun r => by simp only [addE, hn, hn']; grind⟩
    obtain ⟨o, ho⟩ := q
    by_cases k1 : x = w
    · subst k1; have := (ho _).1 e2; have := (ho _).1 e4; grind
    by_cases k2 : y = w
    · subst k2; have := (ho _).1 e3; have := (ho _).1 e5; grind
    by_cases k3 : a = w
    · subst k3; have := (ho _).2 e2; have := (ho _).2 e3; grind
    by_cases k4 : b = w
    · subst k4; have := (ho _).2 e4; have := (ho _).2 e5; grind
    by_cases k5 : c = w
    · subst k5; have := (ho _).2 e6; have := (ho _).2 e7; grind
    by_cases k6 : d = w
    · subst k6; have := (ho _).2 e8; have := (ho _).2 e9; grind
    have r : ∀ s t, s ≠ w → t ≠ w → addE p.B u v s t = p.B s t := by
      intro s t; rcases hw with rfl | rfl <;> simp only [addE] <;> grind
    exact nG ⟨x, y, a, b, c, d, hd, by rw [← r _ _ k1 k2]; exact e1, by rw [← r _ _ k1 k3]; exact e2,
      by rw [← r _ _ k2 k3]; exact e3, by rw [← r _ _ k1 k4]; exact e4, by rw [← r _ _ k2 k4]; exact e5,
      by rw [← r _ _ k1 k5]; exact e6, by rw [← r _ _ k2 k5]; exact e7, by rw [← r _ _ k1 k6]; exact e8,
      by rw [← r _ _ k2 k6]; exact e9⟩
  obtain ⟨a, ha⟩ := key u (Or.inl rfl)
  obtain ⟨b, hb⟩ := key v (Or.inr rfl)
  exact ⟨a, ha, b, hb⟩

section
variable {get : Nat → ND} {M : Nat}

/-- a table of positions that passes the check, with the one-edge position first -/
structure Table (get : Nat → ND) (M : Nat) : Prop where
  ck : ∀ t, t < M → checkNode get M (get t) = true
  pos : 0 < M
  k : (get 0).k = 2
  A : (get 0).A = addM 0 0 1
  B : (get 0).B = 0

theorem closed (T : Table get M) {p z} (h : SS get M p) (nG : ¬ HasG p.B) (hz : iso1 p z) :
    ∃ s r, Used p z s ∧ Used p z r ∧ Good (SS get M) p s r := by
  have up : ∀ {S : Pos → Prop}, (∀ q, S q → SS get M q) → (∃ s r, Used p z s ∧ Used p z r ∧ Good S p s r) →
      ∃ s r, Used p z s ∧ Used p z r ∧ Good (SS get M) p s r :=
    fun h ⟨s, r, a, b, g⟩ => ⟨s, r, a, b, g.mono h⟩
  rcases h with h | h | h | h
  · rcases h with h | h | h | ⟨w, u, v, f, g⟩
    · exact up (fun _ => Or.inl) (T0_step h hz)
    · exact up (fun _ => Or.inl) (T1_step h)
    · exact up (fun _ => Or.inl) (T2_step h hz)
    · obtain ⟨a, ha, b, hb⟩ := win_used w f g nG
      exact ⟨u, v, Or.inr ⟨a, Or.inr ha⟩, Or.inr ⟨b, Or.inr hb⟩, f, Or.inl g⟩
  · refine up (fun q hq => ?_) (D_step h hz)
    rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inr (Or.inr (Or.inr hq)))
  · exact Node_step T.ck h hz
  · exact Fan_step T.ck h hz

/-- Player 1 is to move and every legal move fails to win and is answered -/
def Held (get : Nat → ND) (M : Nat) (p : Pos) : Prop :=
  ∀ u v, Free p u v → ¬ HasG (addE p.A u v) ∧ SS get M (play1 p u v)

theorem start_held (T : Table get M) : Held get M start := by
  intro u v f
  refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨0, T.pos, fun i => if i = 0 then u else v, ?_⟩))⟩
  · rintro ⟨x, y, a, b, c, d, hd, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    unfold D6 at hd; simp only [start, addE] at *; grind
  · rw [T.k, T.A, T.B]
    have fne := f.1
    have w : WF start := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨w.p1 f, by omega, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj; grind
    · intro i j hi hj
      rw [bit_addM (by omega) (by omega) (by omega) (by omega)]
      have : bit 0 i j = false := by simp [bit]
      rw [this]; simp only [play1, start, addE]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> grind
    · intro i j _ _ h; simp [bit] at h
    · intro z o; left; intro w
      have := o 0 (by omega); have := o 1 (by omega)
      simp only [play1, start, addE]; grind

/-- every claimed edge lies inside `L` -/
def Cov (L : List Nat) (p : Pos) : Prop := ∀ w, w ∉ L → iso1 p w

theorem Cov.p1 {L p u v} (h : Cov L p) : Cov (u :: v :: L) (play1 p u v) := by
  intro w hw r; have := h w (by grind) r; simp only [play1, addE, this]; grind
theorem Cov.p2 {L p u v} (h : Cov L p) : Cov (u :: v :: L) (play2 p u v) := by
  intro w hw r; have := h w (by grind) r; simp only [play2, addE, this]; grind

def InV (V : Nat → Prop) (p : Pos) : Prop := ∀ u w, p.A u w = true ∨ p.B u w = true → V u

theorem no_win (T : Table get M) (V : Nat → Prop) (c : Nat)
    (hV : ∀ L : List Nat, L.length ≤ c → ∃ z, V z ∧ z ∉ L) :
    ∀ N p L, Held get M p → ¬ HasG p.B → Cov L p → InV V p → L.length + 4*N ≤ c → ¬ P1Wins V N p := by
  intro N
  induction N with
  | zero => intro p L _ _ _ _ _ h; exact h
  | succ N ih =>
    intro p L hp nG hL hI hc ⟨u, v, hu, hv, f, h⟩
    obtain ⟨n1, hs⟩ := hp u v f
    rcases h with h | ⟨_, h⟩
    · exact n1 h
    obtain ⟨z, hz, hzL⟩ := hV (u :: v :: L) (by simp; omega)
    have I1 : InV V (play1 p u v) := by
      intro a b hab
      simp only [play1, addE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ((h | ⟨rfl, _⟩) | ⟨rfl, _⟩) | h
      · exact hI _ _ (Or.inl h)
      · exact hu
      · exact hv
      · exact hI _ _ (Or.inr h)
    obtain ⟨s, r, us, ur, g, hg⟩ := closed T hs nG (hL.p1 z hzL)
    have inV : ∀ {a}, Used (play1 p u v) z a → V a := by
      intro a ha; rcases ha with rfl | ⟨w, hw⟩
      · exact hz
      · exact I1 _ _ hw
    obtain ⟨k1, k2⟩ := h s r (inV us) (inV ur) g
    rcases hg with hg | hg
    · exact k1 hg
    · refine ih _ (s :: r :: u :: v :: L) hg k1 (Cov.p2 hL.p1) ?_ (by simp; omega) k2
      intro a b hab
      simp only [play2, addE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with h | ((h | ⟨rfl, _⟩) | ⟨rfl, _⟩)
      · exact I1 _ _ (Or.inl h)
      · exact I1 _ _ (Or.inr h)
      · exact inV us
      · exact inV ur

theorem start_noG : ¬ HasG start.B := by
  rintro ⟨x, y, a, b, c, d, hd, e1, _⟩; cases e1

theorem exists_new : ∀ (n : Nat) (L : List Nat), L.length < n → ∃ z, z < n ∧ z ∉ L := by
  intro n
  induction n with
  | zero => intro L h; omega
  | succ n ih =>
    intro L h
    by_cases hn : n ∈ L
    · have := List.length_erase_of_mem hn
      have := List.length_pos_of_mem hn
      obtain ⟨z, h1, h2⟩ := ih (L.erase n) (by omega)
      exact ⟨z, by omega, fun hz => h2 ((List.mem_erase_of_ne (by omega)).2 hz)⟩
    · exact ⟨n, by omega, hn⟩

theorem finite_board (T : Table get M) (N n : Nat) (h : 4*N < n) : ¬ P1Wins (· < n) N start :=
  no_win T (· < n) (n-1) (fun L hL => exists_new n L (by omega)) N start [] (start_held T) start_noG
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ h => by rcases h with h | h <;> cases h) (by simp; omega)

open Classical in
/-- Player 2's strategy: any answer that keeps the position in the closed family -/
noncomputable def sigma (get : Nat → ND) (M : Nat) (p : Pos) : Nat × Nat :=
  if h : ∃ e : Nat × Nat, Good (SS get M) p e.1 e.2 then h.choose else (0, 0)

theorem sigma_good (T : Table get M) {p L} (h : SS get M p) (nG : ¬ HasG p.B) (hL : Cov L p) :
    Good (SS get M) p (sigma get M p).1 (sigma get M p).2 := by
  obtain ⟨z, -, hz⟩ := exists_new (L.length+1) L (by omega)
  obtain ⟨s, r, _, _, g⟩ := closed T h nG (hL z hz)
  have e : ∃ e : Nat × Nat, Good (SS get M) p e.1 e.2 := ⟨(s, r), g⟩
  rw [sigma, dif_pos e]; exact e.choose_spec

theorem infinite_board (T : Table get M) : Draws (sigma get M) := by
  intro π T' hf hn
  have key : ∀ t, t ≤ T' → Held get M (run (sigma get M) π t) ∧ ∃ L, Cov L (run (sigma get M) π t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨start_held T, [], fun _ _ _ => ⟨rfl, rfl⟩⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, L, hL⟩ := ih (by omega)
      have h2 := (h1 _ _ (hf t (by omega))).2
      have g := sigma_good T h2 (hn t (by omega)) hL.p1
      refine ⟨?_, _, Cov.p2 hL.p1⟩
      rcases g.2 with e | e
      · exact absurd e (hn (t+1) ht)
      · exact e
  obtain ⟨h1, L, hL⟩ := key T' (Nat.le_refl _)
  obtain ⟨h2, h3⟩ := h1 _ _ (hf T' (Nat.le_refl _))
  exact ⟨h2, (sigma_good T h3 (hn T' (Nat.le_refl _)) hL.p1).1⟩
end
end SR
