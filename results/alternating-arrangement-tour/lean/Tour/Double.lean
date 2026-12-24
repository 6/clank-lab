import Tour.Level

/-! From the cube on `N` letters to the cube on `N + 2` letters. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

def Cu (N : ℕ) (x : W) : Prop := x.length = N

theorem chg_lt : ∀ (x : W), x ≠ [] → chg x + 1 ≤ x.length
  | [a], _ => by simp [chg]
  | a :: b :: l, _ => by
    have := chg_lt (b :: l) (by simp)
    simp only [chg, List.length_cons] at *; split <;> omega
theorem T_cube {N k : ℕ} (h : 1 ≤ N) (h' : N ≤ k + 1) {x : W} : T N k x ↔ Cu N x := by
  refine ⟨fun s => s.1, fun s => ⟨s, ?_⟩⟩
  have : x ≠ [] := by rintro rfl; simp [Cu] at s; omega
  have := chg_lt x this
  unfold Cu at s; omega

def dbl (t ti : W → W) (x : W) : W :=
  let v := x.drop 2
  match row x with
  | (true, true) => ss (ti v)
  | (true, false) => os (t v)
  | (false, true) => so (fl (ti (fl v)))
  | (false, false) => oo (fl (t (fl v)))
section
variable {t ti : W → W} {v : W}
theorem dbl_ss (h : v ≠ []) : dbl t ti (ss v) = ss (ti v) := by simp [dbl, h, drop_ss h]
theorem dbl_os (h : v ≠ []) : dbl t ti (os v) = os (t v) := by simp [dbl, h, drop_os h]
theorem dbl_so (h : v ≠ []) : dbl t ti (so v) = so (fl (ti (fl v))) := by
  simp [dbl, h, drop_so h]
theorem dbl_oo (h : v ≠ []) : dbl t ti (oo v) = oo (fl (t (fl v))) := by
  simp [dbl, h, drop_oo h]
end

theorem Cu_fl {N : ℕ} {x : W} (h : Cu N x) : Cu N (fl x) := by
  unfold Cu at *; rw [← h]; cases x <;> rfl

theorem double {N : ℕ} (hN : 1 ≤ N) {t ti : W → W} (mv : Mv (Cu N) t ti)
    (keep : ∀ x, Cu N x → t x ≠ fl x)
    (half : ∀ p, Pure (Cu N) t p → ∀ a l l', Cu N (a :: l) → Cu N (a :: l') →
      p (a :: l) = p (a :: l'))
    (w : Bool → W) (wh : ∀ a, ∃ l, w a = a :: l) (wm : ∀ a, Cu N (w a)) :
    ∃ F G, Mv (Cu (N+2)) F G ∧ (∀ x, ¬ St (Cu (N+2)) F x) ∧
      (∀ p, Pure (Cu (N+2)) F p → ∀ a l l', Cu (N+2) (a :: l) → Cu (N+2) (a :: l') →
        p (a :: l) = p (a :: l')) ∧
      ∀ x, Cu N x → (∀ a, t x ≠ w a) → F (ss (t x)) = ss x := by
  have ne : ∀ {x : W}, Cu N x → x ≠ [] := by
    rintro x h rfl; simp [Cu] at h; omega
  have nf : ∀ {x : W}, Cu N x → fl x ≠ [] := fun h => ne (Cu_fl h)
  have keep' : ∀ x, Cu N x → ti x ≠ fl x := by
    intro x h e
    have := keep _ (mv.gS h); rw [mv.fg h, e, fl_fl] at this; exact this rfl
  have cs : ∀ {x : W}, x ≠ [] → (Cu (N+2) (ss x) ↔ Cu N x) := fun h => by simp [Cu, len_ss h]
  have co : ∀ {x : W}, x ≠ [] → (Cu (N+2) (so x) ↔ Cu N x) := fun h => by simp [Cu, len_so h]
  have coo : ∀ {x : W}, x ≠ [] → (Cu (N+2) (oo x) ↔ Cu N x) := fun h => by simp [Cu, len_oo h]
  have cos : ∀ {x : W}, x ≠ [] → (Cu (N+2) (os x) ↔ Cu N x) := fun h => by simp [Cu, len_os h]
  have cases : ∀ x, Cu (N+2) x → ∃ v, Cu N v ∧ (x = ss v ∨ x = so v ∨ x = oo v ∨ x = os v) := by
    intro x h
    obtain ⟨v, hv, e⟩ := rows (x := x) (by unfold Cu at h; omega)
    refine ⟨v, ?_, e⟩
    rcases e with rfl | rfl | rfl | rfl
    · exact (cs hv).mp h
    · exact (co hv).mp h
    · exact (coo hv).mp h
    · exact (cos hv).mp h
  -- one half of the claim that `dbl` is a permutation
  have go : ∀ {t ti : W → W}, Mv (Cu N) t ti →
      (∀ x, Cu (N+2) x → Cu (N+2) (dbl t ti x)) ∧ ∀ x, Cu (N+2) x → dbl ti t (dbl t ti x) = x := by
    intro t ti mv
    constructor <;> intro x hx <;> obtain ⟨v, s, rfl | rfl | rfl | rfl⟩ := cases x hx
    · rw [dbl_ss (ne s)]; exact (cs (ne (mv.gS s))).mpr (mv.gS s)
    · have := Cu_fl (mv.gS (Cu_fl s)); rw [dbl_so (ne s)]; exact (co (ne this)).mpr this
    · have := Cu_fl (mv.fS (Cu_fl s)); rw [dbl_oo (ne s)]; exact (coo (ne this)).mpr this
    · rw [dbl_os (ne s)]; exact (cos (ne (mv.fS s))).mpr (mv.fS s)
    · rw [dbl_ss (ne s), dbl_ss (ne (mv.gS s)), mv.fg s]
    · rw [dbl_so (ne s), dbl_so (nf (mv.gS (Cu_fl s))), fl_fl, mv.fg (Cu_fl s), fl_fl]
    · rw [dbl_oo (ne s), dbl_oo (nf (mv.fS (Cu_fl s))), fl_fl, mv.gf (Cu_fl s), fl_fl]
    · rw [dbl_os (ne s), dbl_os (ne (mv.fS s)), mv.gf s]
  have flne : ∀ {x y : W}, x ≠ fl y → fl x ≠ fl (fl y) := fun h e => h (fl_inj e)
  have nbfl : ∀ {x y : W}, Nb x y → y ≠ fl x → Nb (fl x) (fl y) := by
    intro x y h n
    obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n
    exact .tail _ k
  have D : Mv (Cu (N+2)) (dbl t ti) (dbl ti t) := by
    refine ⟨(go mv).1, (go mv.symm).1, (go mv).2, (go mv.symm).2, ?_⟩
    intro x hx
    obtain ⟨v, s, rfl | rfl | rfl | rfl⟩ := cases x hx
    · rw [dbl_ss (ne s)]; exact nb_ss (mv.symm.nb s) (keep' v s)
    · rw [dbl_so (ne s)]
      have k := keep' _ (Cu_fl s)
      have := nbfl (mv.symm.nb (Cu_fl s)) k
      rw [fl_fl] at this k
      exact nb_so this (fun e => k (by rw [← fl_fl (ti (fl v)), e, fl_fl]))
    · rw [dbl_oo (ne s)]
      have k := keep _ (Cu_fl s)
      have := nbfl (mv.nb (Cu_fl s)) k
      rw [fl_fl] at this k
      exact nb_oo this (fun e => k (by rw [← fl_fl (t (fl v)), e, fl_fl]))
    · rw [dbl_os (ne s)]; exact nb_os (mv.nb s) (keep v s)
  have nst : ∀ x, ¬ St (Cu (N+2)) (dbl t ti) x := by
    rintro x ⟨hx, e⟩
    obtain ⟨v, s, rfl | rfl | rfl | rfl⟩ := cases x hx <;> have := congrArg row e
    · rw [dbl_ss (ne s), fl_ss, row_ss (ne (mv.gS s)), row_so (ne s)] at this; simp at this
    · rw [dbl_so (ne s), fl_so, row_ss (ne s), row_so (nf (mv.gS (Cu_fl s)))] at this
      simp at this
    · rw [dbl_oo (ne s), fl_oo, row_os (ne s), row_oo (nf (mv.fS (Cu_fl s)))] at this
      simp at this
    · rw [dbl_os (ne s), fl_os, row_oo (ne s), row_os (ne (mv.fS s))] at this; simp at this
  have wn := fun a => ne (wm a)
  have t1 := fun a => mv.fS (wm a)
  have t2 := fun a => mv.gS (wm a)
  have v1 : ∀ a, dbl t ti (ss (w a)) = ss (ti (w a)) := fun a => dbl_ss (wn a)
  have v2 : ∀ a, dbl t ti (os (ti (w a))) = os (w a) := fun a => by
    rw [dbl_os (ne (t2 a)), mv.fg (wm a)]
  have v3 : ∀ a, dbl t ti (os (w a)) = os (t (w a)) := fun a => dbl_os (wn a)
  have v4 : ∀ a, dbl t ti (so (fl (t (w a)))) = so (fl (w a)) := fun a => by
    rw [dbl_so (nf (t1 a)), fl_fl, mv.gf (wm a)]
  have v5 : ∀ a, dbl t ti (so (fl (w a))) = so (fl (ti (w a))) := fun a => by
    rw [dbl_so (nf (wm a)), fl_fl]
  have v6 : ∀ a, dbl t ti (oo (fl (ti (w a)))) = oo (fl (w a)) := fun a => by
    rw [dbl_oo (nf (t2 a)), fl_fl, mv.fg (wm a)]
  let S1 : Bool → List (W × W) := fun a =>
    [(ss (w a), os (ti (w a))), (os (w a), so (fl (t (w a)))), (so (fl (w a)), oo (fl (ti (w a))))]
  have hd : ∀ {x y : W}, Nb x y → y ≠ fl x → ∀ a l, x = a :: l → ∃ l', y = a :: l' := by
    intro x y h n a l e
    obtain ⟨b, l1, l2, rfl, rfl, _⟩ := h.same n
    exact ⟨l2, by rw [(List.cons.inj e).1]⟩
  have hw := wh
  have ht : ∀ a, ∃ l, t (w a) = a :: l := fun a => by
    obtain ⟨l, e⟩ := wh a; exact hd (mv.nb (wm a)) (keep _ (wm a)) a l e
  have hti : ∀ a, ∃ l, ti (w a) = a :: l := fun a => by
    obtain ⟨l, e⟩ := wh a; exact hd (mv.symm.nb (wm a)) (keep' _ (wm a)) a l e
  have a1 : ∀ a, w a ≠ t (w a) := fun a => (mv.nb (wm a)).ne
  have a2 : ∀ a, w a ≠ ti (w a) := fun a => (mv.symm.nb (wm a)).ne
  -- rows and first letters separate all corners
  have r1 : ∀ {x y : W}, x ≠ [] → y ≠ [] → ss x ≠ os y := fun h h' e => by
    have := congrArg row e; rw [row_ss h, row_os h'] at this; simp at this
  have r2 : ∀ {x y : W}, x ≠ [] → y ≠ [] → ss x ≠ so y := fun h h' e => by
    have := congrArg row e; rw [row_ss h, row_so h'] at this; simp at this
  have r3 : ∀ {x y : W}, x ≠ [] → y ≠ [] → ss x ≠ oo y := fun h h' e => by
    have := congrArg row e; rw [row_ss h, row_oo h'] at this; simp at this
  have r4 : ∀ {x y : W}, x ≠ [] → y ≠ [] → os x ≠ so y := fun h h' e => by
    have := congrArg row e; rw [row_os h, row_so h'] at this; simp at this
  have r5 : ∀ {x y : W}, x ≠ [] → y ≠ [] → os x ≠ oo y := fun h h' e => by
    have := congrArg row e; rw [row_os h, row_oo h'] at this; simp at this
  have r6 : ∀ {x y : W}, x ≠ [] → y ≠ [] → so x ≠ oo y := fun h h' e => by
    have := congrArg row e; rw [row_so h, row_oo h'] at this; simp at this
  have ff : ∀ {x y : W}, x ≠ y → fl x ≠ fl y := fun h e => h (fl_inj e)
  have pairnd : ∀ a, ((S1 a).flatMap fun q => [q.1, q.2]).Nodup := by
    intro a
    simp only [S1, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    have q0 := wn a; have q1 := ne (t2 a); have q2 := nf (t1 a); have q3 := nf (wm a)
    have q4 := nf (t2 a)
    refine ⟨⟨r1 q0 q1, r1 q0 q0, r2 q0 q2, r2 q0 q3, r3 q0 q4⟩,
      ⟨?_, r4 q1 q2, r4 q1 q3, r5 q1 q4⟩, ⟨r4 q0 q2, r4 q0 q3, r5 q0 q4⟩, ⟨?_, r6 q2 q4⟩, r6 q3 q4⟩
    · rw [os_inj q1 q0]; exact (a2 a).symm
    · rw [so_inj q2 q3]; exact ff (a1 a).symm
  have heads : ∀ a q, q ∈ S1 a → (∃ l, q.1 = a :: l) ∧ ∃ l, q.2 = a :: l := by
    intro a q hq
    obtain ⟨l, e⟩ := hw a; obtain ⟨l1, e1⟩ := ht a; obtain ⟨l2, e2⟩ := hti a
    simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [e1, e2] <;> simp only [e]
    · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact ⟨⟨_, rfl⟩, ⟨(!a) :: (!a) :: l1, by simp [so, fl]⟩⟩
    · exact ⟨⟨(!a) :: (!a) :: l, by simp [so, fl]⟩, ⟨a :: (!a) :: l2, by simp [oo, fl]⟩⟩
  have hyp : ∀ a q, q ∈ S1 a → Cu (N+2) q.1 ∧ Cu (N+2) q.2 ∧ Nb q.1 (dbl t ti q.2) ∧
      Nb q.2 (dbl t ti q.1) := by
    intro a q hq
    have q0 := wn a; have q1 := ne (t2 a); have q2 := nf (t1 a); have q3 := nf (wm a)
    have q4 := nf (t2 a)
    simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp only [v1, v2]
      exact ⟨(cs q0).mpr (wm a), (cos q1).mpr (t2 a), nb_ss_os q0, (nb_ss_os q1).symm⟩
    · simp only [v3, v4]
      refine ⟨(cos q0).mpr (wm a), (co q2).mpr (Cu_fl (t1 a)), ?_, ?_⟩
      · have := nb_so_os q3; rw [fl_fl] at this; exact this.symm
      · have := nb_so_os q2; rwa [fl_fl] at this
    · simp only [v5, v6]
      exact ⟨(co q3).mpr (Cu_fl (wm a)), (coo q4).mpr (Cu_fl (t2 a)), (nb_oo_so q3).symm,
        nb_oo_so q4⟩
  let S := S1 false ++ S1 true
  have hS : ∀ q ∈ S, ∃ a, q ∈ S1 a := by
    intro q hq; rcases List.mem_append.mp hq with h | h <;> exact ⟨_, h⟩
  obtain ⟨F, G, mvF, off, st, pure⟩ := joins (S := Cu (N+2))
    ((List.finite_length_eq Bool (N+2)).subset fun _ h => h) S D
    (by
      rw [List.flatMap_append, List.nodup_append]
      refine ⟨pairnd _, pairnd _, ?_⟩
      intro x hx y hy e
      obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨q', hq', hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨⟨l1, e1⟩, l2, e2⟩ := heads _ _ hq
      obtain ⟨⟨l3, e3⟩, l4, e4⟩ := heads _ _ hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false, e1, e2, e3, e4] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at e)
    (by
      intro q hq
      obtain ⟨a, hq⟩ := hS q hq
      obtain ⟨c1, c2, n1, n2⟩ := hyp a q hq
      obtain ⟨⟨l1, e1⟩, l2, e2⟩ := heads _ _ hq
      have h1 : dbl t ti q.1 ≠ fl q.1 := fun e => nst _ ⟨c1, e⟩
      have h2 : dbl t ti q.2 ≠ fl q.2 := fun e => nst _ ⟨c2, e⟩
      refine ⟨c1, c2, n1, n2, h1, h2, ?_, ?_⟩
      · obtain ⟨l, e⟩ := hd (D.nb c2) h2 a l2 e2
        rw [e, e1]; exact ne_fl
      · obtain ⟨l, e⟩ := hd (D.nb c1) h1 a l1 e1
        rw [e, e2]; exact ne_fl)
  refine ⟨F, G, mvF, fun x h => nst x ((st x).mp h), ?_, ?_⟩
  · intro p k
    obtain ⟨k1, k2⟩ := pure p k
    have sq : ∀ a q, q ∈ S1 a → p q.1 = p q.2 := by
      intro a q hq
      refine k2 q ?_
      cases a
      · exact List.mem_append.mpr (.inl hq)
      · exact List.mem_append.mpr (.inr hq)
    have p1 : Pure (Cu N) t (fun v => p (os v)) := by
      intro v s; have := k1 ((cos (ne s)).mpr s); rwa [dbl_os (ne s)] at this
    have p2 : Pure (Cu N) t (fun v => p (ss v)) := by
      refine Pure.symm (f := ti) (g := t) mv.symm ?_
      intro v s; have := k1 ((cs (ne s)).mpr s); rwa [dbl_ss (ne s)] at this
    have p3 : Pure (Cu N) t (fun v => p (so (fl v))) := by
      refine Pure.symm (f := ti) (g := t) mv.symm ?_
      intro v s; have := k1 ((co (nf s)).mpr (Cu_fl s))
      rwa [dbl_so (nf s), fl_fl] at this
    have p4 : Pure (Cu N) t (fun v => p (oo (fl v))) := by
      intro v s; have := k1 ((coo (nf s)).mpr (Cu_fl s))
      rwa [dbl_oo (nf s), fl_fl] at this
    have same : ∀ {q : W → Prop}, Pure (Cu N) t q → ∀ a l x, Cu N (a :: l) → Cu N x →
        (∃ l', x = a :: l') → q (a :: l) = q x := by
      rintro q kq a l x s s' ⟨l', rfl⟩; exact half q kq a l l' s s'
    have key : ∀ x, Cu (N+2) x → ∀ a l, x = a :: l → p x = p (ss (w a)) := by
      intro x hx a l e
      have e1 : p (ss (w a)) = p (os (ti (w a))) := sq a (ss (w a), os (ti (w a))) (by simp [S1])
      have e2 : p (os (w a)) = p (so (fl (t (w a)))) :=
        sq a (os (w a), so (fl (t (w a)))) (by simp [S1])
      have e3 : p (so (fl (w a))) = p (oo (fl (ti (w a)))) :=
        sq a (so (fl (w a)), oo (fl (ti (w a)))) (by simp [S1])
      obtain ⟨v, s, hv⟩ := cases x hx
      obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil (ne s)
      have s' := Cu_fl s
      rcases hv with rfl | rfl | rfl | rfl
      · obtain rfl : b = a := (List.cons.inj e).1
        exact same p2 b l' _ s (wm b) (hw b)
      · have : (!b) = a := (List.cons.inj e).1
        subst this
        rw [e1, show p (os (ti (w !b))) = p (os (t (w !b))) from ?_]
        · have h1 : p (os (t (w !b))) = p (os (w !b)) := p1 (wm _)
          rw [h1, e2]
          have := same p3 (!b) l' _ s' (t1 !b) (ht _)
          simpa [fl] using this
        · obtain ⟨l1, h1⟩ := hti (!b)
          have := same p1 (!b) l1 (t (w !b)) (h1 ▸ t2 _) (t1 _) (ht _)
          rwa [← h1] at this
      · have : (!b) = a := (List.cons.inj e).1
        subst this
        have h0 : p (oo (b :: l')) = p (oo (fl (ti (w !b)))) := by
          have := same p4 (!b) l' _ s' (t2 !b) (hti _)
          simpa [fl] using this
        have h1 : p (os (ti (w !b))) = p (os (w !b)) := by
          have := p1 (t2 !b); simp only [mv.fg (wm _)] at this; exact this.symm
        have h2 : p (so (fl (t (w !b)))) = p (so (fl (w !b))) := p3 (wm _)
        rw [h0, ← e3, ← h2, ← e2, ← h1, ← e1]
      · obtain rfl : b = a := (List.cons.inj e).1
        rw [e1]; exact same p1 b l' _ s (t2 b) (hti b)
    intro a l l' s s'
    rw [key _ s a l rfl, key _ s' a l' rfl]
  · intro x s hx
    have sx := mv.fS s
    rw [off, dbl_ss (ne sx), mv.gf s]
    intro q hq
    obtain ⟨a, hq⟩ := hS q hq
    have q0 := wn a; have q1 := ne (t2 a); have q2 := nf (t1 a); have q3 := nf (wm a)
    have q4 := nf (t2 a)
    simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨fun e => hx a ((ss_inj (ne sx) q0).mp e), r1 (ne sx) q1⟩
    · exact ⟨r1 (ne sx) q0, r2 (ne sx) q2⟩
    · exact ⟨r2 (ne sx) q3, r3 (ne sx) q4⟩
end
end Rows
