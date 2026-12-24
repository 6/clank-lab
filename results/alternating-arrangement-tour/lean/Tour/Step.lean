import Tour.Perms

/-! The step from words of length `N` to words of length `N + 2`. Three permutations go in:
`hf` on words with at most `j+2` changes, `kf` with at most `j+1`, `qf` with at most `j`. The two
middle rows are used up as detours. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

/-- Input of the step. `RH`: ends of first-letter flips of `hf`; `RP`: starts of those of `qf`. -/
structure Data (N j : ℕ) (hf hg kf kg qf qg : W → W) : Prop where
  pos : 1 ≤ N
  mvH : Mv (T N (j+2)) hf hg
  mvK : Mv (T N (j+1)) kf kg
  mvQ : Mv (T N j) qf qg
  dom : ∀ r, St (T N (j+2)) hf (fl r) → T N (j+1) r
  disj : ∀ r, St (T N (j+2)) hf (fl r) → St (T N j) qf r → False
  stop : ∀ v, T N (j+1) v → kf v = fl v → St (T N (j+2)) hf (fl (kf v)) ∨ St (T N j) qf (kf v)

section
variable (RH RP : W → Prop) (hf hg kf kg qf qg : W → W)

def stepF (x : W) : W :=
  let v := x.drop 2
  match row x with
  | (true, true) => if RH (hf v) then oo (hf v) else ss (hf v)
  | (true, false) => if RP v then oo v else os (qf v)
  | (false, true) => if RH v then ss v else if RP v then os (qf v) else so (kg v)
  | (false, false) => if RH (kf v) ∨ RP (kf v) then so v else oo (kf v)

def stepG (x : W) : W :=
  let w := x.drop 2
  match row x with
  | (true, true) => if RH w then so w else ss (hg w)
  | (true, false) => if RP (qg w) then so (qg w) else os (qg w)
  | (false, true) => if RH (kf w) ∨ RP (kf w) then oo w else so (kf w)
  | (false, false) => if RH w then ss (hg w) else if RP w then os w else oo (kg w)
end

theorem drop_ss {v : W} (h : v ≠ []) : (ss v).drop 2 = v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; rfl
theorem drop_so {v : W} (h : v ≠ []) : (so v).drop 2 = v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; rfl
theorem drop_oo {v : W} (h : v ≠ []) : (oo v).drop 2 = v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; rfl
theorem drop_os {v : W} (h : v ≠ []) : (os v).drop 2 = v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; rfl

section
variable {RH RP : W → Prop} {hf hg kf kg qf qg : W → W} {v : W}
theorem F_ss (h : v ≠ []) : stepF RH RP hf kf kg qf (ss v) =
    if RH (hf v) then oo (hf v) else ss (hf v) := by simp [stepF, h, drop_ss h]
theorem F_os (h : v ≠ []) : stepF RH RP hf kf kg qf (os v) =
    if RP v then oo v else os (qf v) := by simp [stepF, h, drop_os h]
theorem F_so (h : v ≠ []) : stepF RH RP hf kf kg qf (so v) =
    if RH v then ss v else if RP v then os (qf v) else so (kg v) := by
  simp [stepF, h, drop_so h]
theorem F_oo (h : v ≠ []) : stepF RH RP hf kf kg qf (oo v) =
    if RH (kf v) ∨ RP (kf v) then so v else oo (kf v) := by simp [stepF, h, drop_oo h]
theorem G_ss (h : v ≠ []) : stepG RH RP hg kf kg qg (ss v) =
    if RH v then so v else ss (hg v) := by simp [stepG, h, drop_ss h]
theorem G_os (h : v ≠ []) : stepG RH RP hg kf kg qg (os v) =
    if RP (qg v) then so (qg v) else os (qg v) := by simp [stepG, h, drop_os h]
theorem G_so (h : v ≠ []) : stepG RH RP hg kf kg qg (so v) =
    if RH (kf v) ∨ RP (kf v) then oo v else so (kf v) := by simp [stepG, h, drop_so h]
theorem G_oo (h : v ≠ []) : stepG RH RP hg kf kg qg (oo v) =
    if RH v then ss (hg v) else if RP v then os v else oo (kg v) := by
  simp [stepG, h, drop_oo h]
end

theorem T.len {n k : ℕ} {x : W} (h : T n k x) (p : 1 ≤ n) : x ≠ [] := by
  rintro rfl; simp [T] at h; omega

/-- Membership in the four rows, by cases. -/
theorem T_rows {N j : ℕ} (hN : 1 ≤ N) {x : W} (h : T (N+2) (j+2) x) :
    ∃ v, v ≠ [] ∧ ((x = ss v ∧ T N (j+2) v) ∨ (x = so v ∧ T N (j+1) v) ∨
      (x = oo v ∧ T N (j+1) v) ∨ (x = os v ∧ T N j v)) := by
  obtain ⟨v, hv, e⟩ := rows (x := x) (by rw [h.1]; omega)
  refine ⟨v, hv, ?_⟩
  rcases e with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, (T_ss hv).mp h⟩
  · exact .inr (.inl ⟨rfl, (T_so hv).mp h⟩)
  · exact .inr (.inr (.inl ⟨rfl, (T_oo hv).mp h⟩))
  · exact .inr (.inr (.inr ⟨rfl, (T_os hv).mp h⟩))

namespace Data
variable {N j : ℕ} {hf hg kf kg qf qg : W → W}

abbrev RH (_ : Data N j hf hg kf kg qf qg) (r : W) := St (T N (j+2)) hf (fl r)
abbrev RP (_ : Data N j hf hg kf kg qf qg) (r : W) := St (T N j) qf r
abbrev F (d : Data N j hf hg kf kg qf qg) := stepF d.RH d.RP hf kf kg qf
abbrev G (d : Data N j hf hg kf kg qf qg) := stepG d.RH d.RP hg kf kg qg

variable (d : Data N j hf hg kf kg qf qg)
include d

theorem rh_iff {v : W} (s : T N (j+2) v) : d.RH (hf v) ↔ hf v = fl v := by
  constructor
  · rintro ⟨a, b⟩
    rw [fl_fl] at b
    have := d.mvH.inj a s b
    conv_rhs => rw [← this, fl_fl]
  · intro e; rw [RH, e, fl_fl]; exact ⟨s, e⟩
theorem rh_back {r : W} (h : d.RH r) : hf (fl r) = r ∧ hg r = fl r ∧ T N (j+2) r := by
  obtain ⟨a, b⟩ := h
  rw [fl_fl] at b
  refine ⟨b, ?_, ?_⟩
  · have := d.mvH.gf a; rwa [b] at this
  · have := d.mvH.fS a; rwa [b] at this

theorem mv : Mv (T (N+2) (j+2)) d.F d.G := by
  have ne := fun {k v} (h : T N k v) => h.len d.pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · have s' := d.mvH.fS s
      rw [F, F_ss hv]; split_ifs with c
      · exact (T_oo (ne s')).mpr (d.dom _ c)
      · exact (T_ss (ne s')).mpr s'
    · rw [F, F_so hv]; split_ifs with c c'
      · exact (T_ss hv).mpr (s.mono (by omega))
      · have := d.mvQ.fS c'.1; exact (T_os (ne this)).mpr this
      · have := d.mvK.gS s; exact (T_so (ne this)).mpr this
    · rw [F, F_oo hv]; split_ifs with c
      · exact (T_so hv).mpr s
      · have := d.mvK.fS s; exact (T_oo (ne this)).mpr this
    · rw [F, F_os hv]; split_ifs with c
      · exact (T_oo hv).mpr (s.mono (by omega))
      · have := d.mvQ.fS s; exact (T_os (ne this)).mpr this
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · rw [G, G_ss hv]; split_ifs with c
      · exact (T_so hv).mpr (d.dom _ c)
      · have := d.mvH.gS s; exact (T_ss (ne this)).mpr this
    · rw [G, G_so hv]; split_ifs with c
      · exact (T_oo hv).mpr s
      · have := d.mvK.fS s; exact (T_so (ne this)).mpr this
    · rw [G, G_oo hv]; split_ifs with c c'
      · have := d.mvH.gS (s.mono (show j+1 ≤ j+2 by omega)); exact (T_ss (ne this)).mpr this
      · exact (T_os hv).mpr c'.1
      · have := d.mvK.gS s; exact (T_oo (ne this)).mpr this
    · have s' := d.mvQ.gS s
      rw [G, G_os hv]; split_ifs with c
      · exact (T_so (ne s')).mpr (s'.mono (by omega))
      · exact (T_os (ne s')).mpr s'
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · have s' := d.mvH.fS s
      rw [F, F_ss hv]; split_ifs with c
      · rw [G, G_oo (ne s'), ite_eq_left c, d.mvH.gf s]
      · rw [G, G_ss (ne s'), ite_eq_right c, d.mvH.gf s]
    · rw [F, F_so hv]; split_ifs with c c'
      · rw [G, G_ss hv, ite_eq_left c]
      · have := d.mvQ.fS c'.1
        rw [G, G_os (ne this), d.mvQ.gf c'.1, ite_eq_left c']
      · have := d.mvK.gS s
        rw [G, G_so (ne this), d.mvK.fg s, ite_eq_right (by tauto)]
    · rw [F, F_oo hv]; split_ifs with c
      · rw [G, G_so hv, ite_eq_left c]
      · have := d.mvK.fS s
        rw [not_or] at c
        rw [G, G_oo (ne this), ite_eq_right c.1, ite_eq_right c.2, d.mvK.gf s]
    · rw [F, F_os hv]; split_ifs with c
      · rw [G, G_oo hv, ite_eq_right (fun z => d.disj _ z c), ite_eq_left c]
      · have := d.mvQ.fS s
        rw [G, G_os (ne this), d.mvQ.gf s, ite_eq_right c]
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · rw [G, G_ss hv]; split_ifs with c
      · rw [F, F_so hv, ite_eq_left c]
      · have := d.mvH.gS s
        rw [F, F_ss (ne this), d.mvH.fg s, ite_eq_right c]
    · rw [G, G_so hv]; split_ifs with c
      · rw [F, F_oo hv, ite_eq_left c]
      · have := d.mvK.fS s
        rw [not_or] at c
        rw [F, F_so (ne this), ite_eq_right c.1, ite_eq_right c.2, d.mvK.gf s]
    · rw [G, G_oo hv]; split_ifs with c c'
      · have s2 := s.mono (show j+1 ≤ j+2 by omega)
        have := d.mvH.gS s2
        rw [F, F_ss (ne this), d.mvH.fg s2, ite_eq_left c]
      · rw [F, F_os hv, ite_eq_left c']
      · have := d.mvK.gS s
        rw [F, F_oo (ne this), d.mvK.fg s, ite_eq_right (by tauto)]
    · have s' := d.mvQ.gS s
      rw [G, G_os hv]; split_ifs with c
      · rw [F, F_so (ne s'), ite_eq_right (fun z => d.disj _ z c), ite_eq_left c, d.mvQ.fg s]
      · rw [F, F_os (ne s'), ite_eq_right c, d.mvQ.fg s]
  · intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · rw [F, F_ss hv]; split_ifs with c
      · rw [(d.rh_iff s).mp c]; exact nb_ss_oo hv
      · exact nb_ss (d.mvH.nb s) (fun e => c ((d.rh_iff s).mpr e))
    · rw [F, F_so hv]; split_ifs with c c'
      · exact nb_so_ss hv
      · rw [c'.2]; exact nb_so_os hv
      · have k := d.mvK.gS s
        refine nb_so (d.mvK.symm.nb s) (fun e => ?_)
        have := d.stop _ k (by rw [d.mvK.fg s, e, fl_fl])
        rw [d.mvK.fg s] at this; tauto
    · rw [F, F_oo hv]; split_ifs with c
      · exact nb_oo_so hv
      · exact nb_oo (d.mvK.nb s) (fun e => c (d.stop _ s e))
    · rw [F, F_os hv]; split_ifs with c
      · exact nb_os_oo hv
      · exact nb_os (d.mvQ.nb s) (fun e => c ⟨s, e⟩)

/-- The first-letter flips of the result. -/
theorem st {x : W} : St (T (N+2) (j+2)) d.F x ↔
    (∃ r, d.RH r ∧ x = so r) ∨ (∃ v, d.RP v ∧ x = os v) := by
  have ne := fun {k v} (h : T N k v) => h.len d.pos
  have hd : ∀ {v w : W}, Nb v w → w ≠ fl v → v.head? = w.head? := by
    intro v w a b
    obtain ⟨a, l, m, rfl, rfl, _⟩ := a.same b; rfl
  constructor
  · rintro ⟨hx, e⟩
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
    · exfalso
      have s' := d.mvH.fS s
      rw [fl_ss, F, F_ss hv] at e; split_ifs at e
      · have := congrArg row e; rw [row_oo (ne s'), row_so hv] at this; simp at this
      · have := congrArg row e; rw [row_ss (ne s'), row_so hv] at this; simp at this
    · rw [fl_so, F, F_so hv] at e; split_ifs at e with c c'
      · exact .inl ⟨v, c, rfl⟩
      · have := congrArg row e
        rw [row_os (ne (d.mvQ.fS c'.1)), row_ss hv] at this; simp at this
      · have := congrArg row e
        rw [row_so (ne (d.mvK.gS s)), row_ss hv] at this; simp at this
    · exfalso
      rw [fl_oo, F, F_oo hv] at e; split_ifs at e
      · have := congrArg row e; rw [row_so hv, row_os hv] at this; simp at this
      · have := congrArg row e
        rw [row_oo (ne (d.mvK.fS s)), row_os hv] at this; simp at this
    · rw [fl_os, F, F_os hv] at e; split_ifs at e with c
      · exact .inr ⟨v, c, rfl⟩
      · have := congrArg row e
        rw [row_os (ne (d.mvQ.fS s)), row_oo hv] at this; simp at this
  · rintro (⟨r, c, rfl⟩ | ⟨v, c, rfl⟩)
    · have := d.dom r c
      refine ⟨(T_so (ne this)).mpr this, ?_⟩
      rw [F, F_so (ne this), ite_eq_left c, fl_so]
    · refine ⟨(T_os (ne c.1)).mpr c.1, ?_⟩
      rw [F, F_os (ne c.1), ite_eq_left c, fl_os]

theorem lo {x : W} (h : St (T (N+2) (j+2)) d.F x) : Lo (d.F x) := by
  have ne := fun {k v} (h : T N k v) => h.len d.pos
  rw [h.2]
  rcases d.st.mp h with ⟨r, c, rfl⟩ | ⟨v, c, rfl⟩
  · rw [fl_so]; exact lo_ss (ne (d.dom r c))
  · rw [fl_os]; exact lo_oo (ne c.1)

/-- What a function constant along the result looks like, when every cycle of `kf` has a root. -/
theorem absorb (m : Meets (T N (j+1)) kf (fun r => d.RH r ∨ d.RP r)) {p : W → Prop}
    (k : Pure (T (N+2) (j+2)) d.F p) :
    (∀ v, T N (j+1) v → p (oo v) = p (so v)) ∧
    (∀ v, T N (j+1) v → ¬ (d.RH (kf v) ∨ d.RP (kf v)) → p (so (kf v)) = p (so v)) ∧
    (∀ r, d.RH r → p (so r) = p (ss r)) ∧ (∀ v, d.RP v → p (so v) = p (os v)) ∧
    Pure (T N (j+2)) hf (fun v => p (ss v)) ∧ Pure (T N j) qf (fun v => p (os v)) := by
  have ne := fun {k v} (h : T N k v) => h.len d.pos
  have two : ∀ v, T N (j+1) v → ¬ (d.RH (kf v) ∨ d.RP (kf v)) → p (so (kf v)) = p (so v) := by
    intro v s c
    have s' := d.mvK.fS s
    have := k ((T_so (ne s')).mpr s')
    rw [not_or] at c
    rw [F, F_so (ne s'), ite_eq_right c.1, ite_eq_right c.2, d.mvK.gf s] at this
    exact this.symm
  have key : ∀ i v, T N (j+1) v → (d.RH (kf^[i+1] v) ∨ d.RP (kf^[i+1] v)) →
      p (oo v) = p (so v) := by
    intro i
    induction i with
    | zero =>
      intro v s c
      have := k ((T_oo (ne s)).mpr s)
      rw [Function.iterate_one] at c
      rw [F, F_oo (ne s), ite_eq_left c] at this; exact this.symm
    | succ i ih =>
      intro v s c
      have h := k ((T_oo (ne s)).mpr s)
      by_cases q : d.RH (kf v) ∨ d.RP (kf v)
      · rw [F, F_oo (ne s), ite_eq_left q] at h; exact h.symm
      · rw [F, F_oo (ne s), ite_eq_right q] at h
        rw [← h, ih _ (d.mvK.fS s) (by rwa [← Function.iterate_succ_apply]), two v s q]
  have one : ∀ v, T N (j+1) v → p (oo v) = p (so v) := by
    intro v s
    obtain ⟨i, hi⟩ := m.hit d.mvK (finite_T _ _) (d.mvK.fS s)
    exact key i v s (by rwa [Function.iterate_succ_apply])
  have three : ∀ r, d.RH r → p (so r) = p (ss r) := by
    intro r c
    have s := d.dom r c
    have := k ((T_so (ne s)).mpr s)
    rw [F, F_so (ne s), ite_eq_left c] at this; exact this.symm
  have four : ∀ v, d.RP v → p (so v) = p (os v) := by
    intro v c
    have := k ((T_os (ne c.1)).mpr c.1)
    rw [F, F_os (ne c.1), ite_eq_left c] at this
    rw [← this, one v (c.1.mono (by omega))]
  refine ⟨one, two, three, four, ?_, ?_⟩
  · intro v s
    have h := k ((T_ss (ne s)).mpr s)
    rw [F, F_ss (ne s)] at h
    split_ifs at h with c
    · show p (ss (hf v)) = p (ss v)
      rw [← h, one _ (d.dom _ c), three _ c]
    · exact h
  · intro v s
    show p (os (qf v)) = p (os v)
    by_cases c : d.RP v
    · have t := s.mono (show j ≤ j+1 by omega)
      have h := k ((T_so (ne t)).mpr t)
      rw [F, F_so (ne t), ite_eq_right (fun z => d.disj _ z c), ite_eq_left c] at h
      rw [h, four v c]
    · have h := k ((T_os (ne s)).mpr s)
      rwa [F, F_os (ne s), ite_eq_right c] at h

/-- Every middle word is tied to an outer one, so constancy on the outer rows is enough. -/
theorem spread (m : Meets (T N (j+1)) kf (fun r => d.RH r ∨ d.RP r)) {p : W → Prop}
    (k : Pure (T (N+2) (j+2)) d.F p) (c : Prop)
    (a : ∀ v, T N (j+2) v → p (ss v) = c) (b : ∀ v, T N j v → p (os v) = c) :
    ∀ x, T (N+2) (j+2) x → p x = c := by
  obtain ⟨one, two, three, four, _, _⟩ := d.absorb m k
  have root : ∀ r, d.RH r ∨ d.RP r → p (so r) = c := by
    rintro r (h | h)
    · rw [three r h, a r (d.rh_back h).2.2]
    · rw [four r h, b r h.1]
  have mid : ∀ v, T N (j+1) v → p (so v) = c := by
    intro v s
    have back : ∀ i v, T N (j+1) v → (d.RH (kg^[i] v) ∨ d.RP (kg^[i] v)) → p (so v) = c := by
      intro i
      induction i with
      | zero => intro v _ h; exact root v h
      | succ i ih =>
        intro v s h
        by_cases q : d.RH v ∨ d.RP v
        · exact root v q
        · have e := two (kg v) (d.mvK.gS s) (by rwa [d.mvK.fg s])
          rw [d.mvK.fg s] at e
          rw [e, ih _ (d.mvK.gS s) (by rwa [← Function.iterate_succ_apply])]
    obtain ⟨i, hi⟩ := (m.symm d.mvK).hit d.mvK.symm (finite_T _ _) s
    exact back i v s hi
  intro x hx
  obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := T_rows d.pos hx
  · exact a v s
  · exact mid v s
  · rw [one v s, mid v s]
  · exact b v s
end Data
end
end Rows
