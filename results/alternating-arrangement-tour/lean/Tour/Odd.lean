import Tour.Level

/-! The step for each value of `k` except the fourth, which has several cycles to join. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section
namespace Lev
variable {m : ℕ} {f g : ℕ → W → W} {u v u' v' : Bool → W} (L : Lev m f g u v u' v')
include L

omit L in
theorem flX_ne (m : ℕ) (a : Bool) : fl (X m a) ≠ [] := by
  obtain ⟨l, e⟩ := X_head m a; rw [e]; simp [fl]
omit L in
theorem flZ_ne (m : ℕ) (a : Bool) : fl (Z m a) ≠ [] := by
  obtain ⟨l, e⟩ := Z_head m a; rw [e]; simp [fl]

/-- Words whose image still matters after the joins. -/
def Kept (m k : ℕ) (u' : Bool → W) (x : W) : Prop :=
  ∃ a, (sgn k ∧ (x = ss (Z m a) ∨ x = so (X m a))) ∨ (¬ sgn k ∧ (x = ss (X m a) ∨ x = so (Z m a))) ∨
    (2*m+4 ≤ k ∧ x = ss (u' a))

theorem mkOut {j : ℕ} (h : 1 ≤ j) (h' : j + 2 ≤ 2*m+5) {kf kg : W → W}
    (D : Data (2*m+5) j (f (j+2)) (g (j+2)) kf kg (qF f j) (qG g j))
    (kd : ∀ a, (sgn (j+2) → kg (X m a) = Z m a) ∧ (¬ sgn (j+2) → kg (Z m a) = X m a))
    (S : List (W × W)) (nd : (S.flatMap (fun q => [q.1, q.2])).Nodup)
    (hyp : ∀ q ∈ S, T (2*m+7) (j+2) q.1 ∧ T (2*m+7) (j+2) q.2 ∧ Nb q.1 (D.F q.2) ∧
      Nb q.2 (D.F q.1) ∧ D.F q.1 ≠ fl q.1 ∧ D.F q.2 ≠ fl q.2 ∧ D.F q.2 ≠ fl q.1 ∧
      D.F q.1 ≠ fl q.2)
    (av : ∀ q ∈ S, ∀ x, Kept m (j+2) u' x → x ≠ q.1 ∧ x ≠ q.2)
    (con : ∀ p, Pure (T (2*m+7) (j+2)) D.F p → (∀ q ∈ S, p q.1 = p q.2) →
      ∃ c, ∀ x, T (2*m+7) (j+2) x → p x = c) :
    ∃ F G, Out m f u' v' (j+2) F G := by
  obtain ⟨F, G, mv, off, st, pure⟩ := joins (finite_T _ _) S D.mv nd hyp
  have keep : ∀ x, Kept m (j+2) u' x → F x = D.F x := fun x k => off x (fun q hq => av q hq x k)
  have zT : ∀ a, T (2*m+5) (j+2) (Z m a) := fun a => (Z_T0 m a).mono (by omega)
  have xT : ∀ a, T (2*m+5) (j+2) (X m a) := fun a => (X_T m a).mono (by omega)
  have nx : ∀ a, ¬ D.RH (X m a) := fun a => L.nx _ (by omega) h' a
  have nz : ∀ a, ¬ D.RH (Z m a) := fun a => L.nz _ (by omega) h' a
  refine ⟨F, G, mv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [st x]
    refine (D.st (x := x)).trans ?_
    refine or_congr Iff.rfl (exists_congr fun v => and_congr ?_ Iff.rfl)
    exact q_iff h v
  · intro p k x y sx sy
    obtain ⟨k1, k2⟩ := pure p k
    obtain ⟨c, hc⟩ := con p k1 k2
    rw [hc x sx, hc y sy]
  · intro a
    have ed := L.e (j+2) (by omega) h' a
    constructor
    · intro s
      have t := ed.1 s
      rw [X_succ, Z_succ, keep _ ⟨a, .inl ⟨s, .inl rfl⟩⟩, Data.F, F_ss (Z_ne m a), t,
        ite_eq_right (nx a)]
    · intro s
      have t := ed.2 s
      rw [X_succ, Z_succ, keep _ ⟨a, .inr (.inl ⟨s, .inl rfl⟩)⟩, Data.F, F_ss (X_ne m a), t,
        ite_eq_right (nz a)]
  · intro a
    rw [X_succ, Z_succ, fl_ss, fl_ss]
    constructor
    · intro s
      have rp : ¬ D.RP (X m a) := by
        intro c
        have c := (q_iff h _).mp c
        unfold Q0 at c
        split_ifs at c with q
        · have := c.2; rw [X_chg] at this; omega
        · have : ¬ Lo (X m a) := L.start_not_lo (by omega) (by omega) c
          cases m with
          | zero =>
            have : j = 2 ∨ j = 3 := by omega
            rcases this with rfl | rfl <;> simp [sgn] at s
          | succ m => exact this (X_lo m a)
      rw [keep _ ⟨a, .inl ⟨s, .inr rfl⟩⟩, Data.F, F_so (X_ne m a), ite_eq_right (nx a),
        ite_eq_right rp, (kd a).1 s]
    · intro s
      have rp : ¬ D.RP (Z m a) := by
        intro c
        have c := (q_iff h _).mp c
        unfold Q0 at c
        split_ifs at c with q
        · obtain rfl : j = 1 := by omega
          exact s (by unfold sgn; rfl)
        · exact L.start_not_lo (by omega) (by omega) c (Z_lo m a)
      rw [keep _ ⟨a, .inr (.inl ⟨s, .inr rfl⟩)⟩, Data.F, F_so (Z_ne m a), ite_eq_right (nz a),
        ite_eq_right rp, (kd a).2 s]
  · intro tp a
    have t := (L.top _ tp h' a).2
    have ne : u' a ≠ [] := by obtain ⟨l, e⟩ := L.wu'.head a; simp [e]
    have no : ¬ D.RH (v' a) := L.none _ tp h' _
    rw [keep _ ⟨a, .inr (.inr ⟨tp, rfl⟩)⟩, Data.F, F_ss ne, t, ite_eq_right no]

theorem kd' {j : ℕ} (h : 1 ≤ j) (h' : j + 2 ≤ 2*m+5) (a : Bool) :
    (sgn (j+2) → kG f g j (X m a) = Z m a) ∧ (¬ sgn (j+2) → kG f g j (Z m a) = X m a) := by
  have ed := L.e (j+1) (by omega) (by omega) a
  have mv := L.mv (j+1) (by omega) (by omega)
  have zT : T (2*m+5) (j+1) (Z m a) := (Z_T0 m a).mono (by omega)
  have xT : T (2*m+5) (j+1) (X m a) := (X_T m a).mono (by omega)
  unfold kG
  split_ifs with q
  · have e : sgn (j+2) ↔ sgn (j+1) := sgn_odd (k := j+1) (by omega)
    constructor
    · intro s; have := mv.gf zT; rwa [ed.1 (e.mp s)] at this
    · intro s; have := mv.gf xT; rwa [ed.2 (fun z => s (e.mpr z))] at this
  · have e : sgn (j+2) ↔ ¬ sgn (j+1) := sgn_even (k := j+1) (by omega)
    exact ⟨fun s => ed.2 (e.mp s), fun s => ed.1 (by tauto)⟩

/-- `k = 3`. -/
theorem out3 : ∃ F G, Out m f u' v' 3 F G := by
  have h' : 1 + 2 ≤ 2*m+5 := by omega
  have D := L.data' le_rfl h'
  have M := L.roots le_rfl h'
  have s3 : sgn 3 := by unfold sgn; rfl
  have s2 : sgn 2 := by unfold sgn; rfl
  have eg := (L.eg 3 le_rfl (by omega) false).1 s3
  have e2 := (L.e 2 le_rfl (by omega) false).1 s2
  have nx : ¬ D.RH (X m false) := L.nx _ (by omega) h' _
  have nz : ¬ D.RH (fl (Z m false)) := by
    intro c
    have := L.start_not_lo (by omega) h' c
    rw [fl_fl] at this; exact this (Z_lo m _)
  have npx : ¬ D.RP (X m false) := by
    intro c
    have c := (q_iff le_rfl _).mp c
    rw [Q0, ite_eq_left rfl] at c
    have := c.2; rw [X_chg] at this; omega
  have rz : D.RP (Z m false) := (q_iff le_rfl _).mpr (by rw [Q0, ite_eq_left rfl]; exact Z_T0 m _)
  have F1 : D.F (ss (fl (X m false))) = ss (fl (Z m false)) := by
    rw [Data.F, F_ss (flX_ne m _), eg, ite_eq_right nz]
  have k2 : kF f g 1 (Z m false) = X m false := by rw [kF, ite_eq_left rfl]; exact e2
  have F2 : D.F (oo (Z m false)) = oo (X m false) := by
    rw [Data.F, F_oo (Z_ne m _), k2, ite_eq_right (by tauto)]
  refine L.mkOut le_rfl h' D (L.kd' le_rfl h') [(ss (fl (X m false)), oo (Z m false))] ?_ ?_ ?_ ?_
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
      List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro e; have := congrArg row e; rw [row_ss (flX_ne m _), row_oo (Z_ne m _)] at this
    simp at this
  · intro q hq
    rw [List.mem_singleton] at hq; subst hq
    have n1 : Nb (ss (fl (X m false))) (oo (X m false)) := by
      have := nb_ss_oo (flX_ne m false); rwa [fl_fl] at this
    have n2 : Nb (oo (Z m false)) (ss (fl (Z m false))) := by
      have := nb_ss_oo (flZ_ne m false); rw [fl_fl] at this; exact this.symm
    simp only [F1, F2]
    refine ⟨(T_ss (flX_ne m _)).mpr (T_fl' (X_T m _) le_rfl),
      (T_oo (Z_ne m _)).mpr ((Z_T0 m _).mono (by omega)), n1, n2, ?_, ?_, ?_, ?_⟩ <;>
      intro e <;> have := congrArg row e
    · rw [fl_ss, row_ss (flZ_ne m _), row_so (flX_ne m _)] at this; simp at this
    · rw [fl_oo, row_oo (X_ne m _), row_os (Z_ne m _)] at this; simp at this
    · rw [fl_ss, row_oo (X_ne m _), row_so (flX_ne m _)] at this; simp at this
    · rw [fl_oo, row_ss (flZ_ne m _), row_os (Z_ne m _)] at this; simp at this
  · intro q hq x hx
    rw [List.mem_singleton] at hq; subst hq
    obtain ⟨a, ⟨_, rfl | rfl⟩ | ⟨z, _⟩ | ⟨z, _⟩⟩ := hx
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [ss_inj (Z_ne m _) (flX_ne m _)] at e
        have c := congrArg (fun x => chg x) (congrArg fl e)
        have d := chg_fl_le (Z m a)
        simp only [fl_fl, X_chg] at c
        rw [Z_chg] at d; omega
      · have := congrArg row e; rw [row_ss (Z_ne m _), row_oo (Z_ne m _)] at this; simp at this
    · refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg row e
      · rw [row_so (X_ne m _), row_ss (flX_ne m _)] at this; simp at this
      · rw [row_so (X_ne m _), row_oo (Z_ne m _)] at this; simp at this
    · exact absurd s3 z
    · omega
  · intro p k hp
    have key := hp _ (List.mem_singleton.mpr rfl)
    obtain ⟨one, two, three, four, ps, po⟩ := D.absorb M k
    have c1 := L.conn 3 (by omega) (by omega) (by omega) _ ps
    have c2 := L.conn_q le_rfl (by omega) (by omega) _ po
    refine ⟨p (ss (fl (X m false))), D.spread M k _ ?_ ?_⟩
    · intro v s; exact c1 s (T_fl' (X_T m _) le_rfl)
    · intro v s
      have z1 : T (2*m+5) 1 (Z m false) := (Z_T0 m _).mono (by omega)
      have z2 : T (2*m+5) (1+1) (Z m false) := (Z_T0 m _).mono (by omega)
      rw [key]
      show p (os v) = p (oo (Z m false))
      rw [one _ z2, four _ rz]
      exact c2 s z1

/-- `5 ≤ k ≤ N - 2`. -/
theorem outMid {j : ℕ} (h : 3 ≤ j) (h' : j + 2 ≤ 2*m+3) : ∃ F G, Out m f u' v' (j+2) F G := by
  have h1 : 1 ≤ j := by omega
  have h2 : j + 2 ≤ 2*m+5 := by omega
  have D := L.data' h1 h2
  have M := L.roots h1 h2
  have q1 : qF f j = f j := by rw [qF, ite_eq_right (by omega)]
  have eg := L.eg (j+2) (by omega) h' false
  have eg' := L.eg j h (by omega) false
  have sg := sgn_two j
  obtain ⟨p, q, pT, qT, pne, qne, hd, H1, H2, keepZ⟩ : ∃ p q : W, T (2*m+5) (j+2) p ∧
      T (2*m+5) j q ∧ p ≠ [] ∧ q ≠ [] ∧ (∃ a l l', p = a :: l ∧ q = a :: l') ∧
      f (j+2) p = q ∧ f j q = p ∧
      ∀ a, (sgn (j+2) → Z m a ≠ p) ∧ (¬ sgn (j+2) → X m a ≠ p) := by
    have c1 : ∀ a, Z m a ≠ fl (X m false) := by
      intro a e
      have c := congrArg chg (congrArg fl e)
      have d := chg_fl_le (Z m a)
      rw [fl_fl, X_chg] at c; rw [Z_chg] at d; omega
    have c2 : ∀ a, X m a ≠ fl (Z m false) := by
      intro a e
      have c := congrArg chg e
      have d := chg_fl_le (Z m false)
      rw [X_chg] at c; rw [Z_chg] at d; omega
    obtain ⟨l, e⟩ := X_head m false; obtain ⟨l', e'⟩ := Z_head m false
    by_cases s : sgn (j+2)
    · exact ⟨fl (X m false), fl (Z m false), T_fl' (X_T m _) (by omega),
        T_fl' (Z_T0 m _) (by omega), flX_ne m _, flZ_ne m _,
        ⟨true, l, l', by rw [e]; rfl, by rw [e']; rfl⟩, eg.1 s, eg'.2 (by tauto),
        fun a => ⟨fun _ => c1 a, fun z => absurd s z⟩⟩
    · exact ⟨fl (Z m false), fl (X m false), T_fl' (Z_T0 m _) (by omega),
        T_fl' (X_T m _) (by omega), flZ_ne m _, flX_ne m _,
        ⟨true, l', l, by rw [e']; rfl, by rw [e]; rfl⟩, eg.2 s, eg'.1 (by tauto),
        fun a => ⟨fun z => absurd z s, fun _ => c2 a⟩⟩
  obtain ⟨a0, l, l', hp, hq⟩ := hd
  have nq : q ≠ fl p := by rw [hp, hq]; exact ne_fl
  have np : p ≠ fl q := by rw [hp, hq]; exact ne_fl
  have F1 : D.F (ss p) = ss q := by
    rw [Data.F, F_ss pne, H1, ite_eq_right]
    intro c; exact nq (by have := (D.rh_iff pT).mp (by rwa [H1]); rwa [H1] at this)
  have F2 : D.F (os q) = os p := by
    have H2' : qF f j q = p := by rw [q1]; exact H2
    rw [Data.F, F_os qne, H2', ite_eq_right]
    rintro ⟨_, c⟩; rw [H2'] at c; exact np c
  refine L.mkOut h1 h2 D (L.kd' h1 h2) [(ss p, os q)] ?_ ?_ ?_ ?_
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
      List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro e; have := congrArg row e; rw [row_ss pne, row_os qne] at this; simp at this
  · intro z hz
    rw [List.mem_singleton] at hz; subst hz
    simp only [F1, F2]
    refine ⟨(T_ss pne).mpr pT, (T_os qne).mpr qT, nb_ss_os pne, (nb_ss_os qne).symm, ?_, ?_, ?_, ?_⟩ <;>
      intro e <;> have := congrArg row e
    · rw [fl_ss, row_ss qne, row_so pne] at this; simp at this
    · rw [fl_os, row_os pne, row_oo qne] at this; simp at this
    · rw [fl_ss, row_os pne, row_so pne] at this; simp at this
    · rw [fl_os, row_ss qne, row_oo qne] at this; simp at this
  · intro z hz x hx
    rw [List.mem_singleton] at hz; subst hz
    obtain ⟨a, ⟨s, rfl | rfl⟩ | ⟨s, rfl | rfl⟩ | ⟨z, _⟩⟩ := hx
    · refine ⟨fun e => (keepZ a).1 s ((ss_inj (Z_ne m _) pne).mp e), fun e => ?_⟩
      have := congrArg row e; rw [row_ss (Z_ne m _), row_os qne] at this; simp at this
    · refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg row e
      · rw [row_so (X_ne m _), row_ss pne] at this; simp at this
      · rw [row_so (X_ne m _), row_os qne] at this; simp at this
    · refine ⟨fun e => (keepZ a).2 s ((ss_inj (X_ne m _) pne).mp e), fun e => ?_⟩
      have := congrArg row e; rw [row_ss (X_ne m _), row_os qne] at this; simp at this
    · refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg row e
      · rw [row_so (Z_ne m _), row_ss pne] at this; simp at this
      · rw [row_so (Z_ne m _), row_os qne] at this; simp at this
    · omega
  · intro P k hP
    have key := hP _ (List.mem_singleton.mpr rfl)
    obtain ⟨one, two, three, four, ps, po⟩ := D.absorb M k
    have c1 := L.conn (j+2) (by omega) h' (by omega) _ ps
    have c2 := L.conn_q h1 (by omega) (by omega) _ po
    refine ⟨P (ss p), D.spread M k _ (fun v s => c1 s pT) (fun v s => ?_)⟩
    rw [key]; exact c2 s qT

/-- `k = N - 1` and `k = N`: the outer permutation has two cycles. -/
theorem outTop {j : ℕ} (h : 2*m+2 ≤ j) (h' : j ≤ 2*m+3) : ∃ F G, Out m f u' v' (j+2) F G := by
  have h1 : 1 ≤ j := by omega
  have h2 : j + 2 ≤ 2*m+5 := by omega
  have D := L.data' h1 h2
  have M := L.roots h1 h2
  have q1 : qF f j = f j := by rw [qF, ite_eq_right (by omega)]
  have ue : ∀ a, u a ≠ [] := fun a => by obtain ⟨l, e⟩ := L.wu.head a; simp [e]
  have ve : ∀ a, v a ≠ [] := fun a => by obtain ⟨l, e⟩ := L.wv.head a; simp [e]
  have ue' : ∀ a, u' a ≠ [] := fun a => by obtain ⟨l, e⟩ := L.wu'.head a; simp [e]
  have F1 : ∀ a, D.F (ss (u a)) = ss (v a) := by
    intro a
    rw [Data.F, F_ss (ue a), (L.top (j+2) (by omega) h2 a).1, ite_eq_right]
    exact L.none (j+2) (by omega) h2 _
  have F2 : ∀ a, D.F (os (v a)) = os (u a) := by
    intro a
    have o : qF f j (v a) = u a := by rw [q1]; exact L.opp j h h' a
    rw [Data.F, F_os (ve a), o, ite_eq_right]
    rintro ⟨_, c⟩
    rw [o] at c
    obtain ⟨l, e⟩ := L.wu.head a; obtain ⟨l', e'⟩ := L.wv.head a
    rw [e, e'] at c; exact ne_fl c
  have uft : u false ≠ u true := by
    obtain ⟨l, e⟩ := L.wu.head false; obtain ⟨l', e'⟩ := L.wu.head true
    rw [e, e']; simp
  have vft : v false ≠ v true := by
    obtain ⟨l, e⟩ := L.wv.head false; obtain ⟨l', e'⟩ := L.wv.head true
    rw [e, e']; simp
  have so' : ∀ a b, ss (u a) ≠ os (v b) := by
    intro a b e; have := congrArg row e; rw [row_ss (ue a), row_os (ve b)] at this; simp at this
  refine L.mkOut h1 h2 D (L.kd' h1 h2)
    [(ss (u false), os (v false)), (ss (u true), os (v true))] ?_ ?_ ?_ ?_
  · simp [so', Ne.symm (so' _ _), ss_inj (ue _) (ue _), os_inj (ve _) (ve _), uft, vft]
  · have key : ∀ a, T (2*m+7) (j+2) (ss (u a)) ∧ T (2*m+7) (j+2) (os (v a)) ∧
        Nb (ss (u a)) (D.F (os (v a))) ∧ Nb (os (v a)) (D.F (ss (u a))) ∧
        D.F (ss (u a)) ≠ fl (ss (u a)) ∧ D.F (os (v a)) ≠ fl (os (v a)) ∧
        D.F (os (v a)) ≠ fl (ss (u a)) ∧ D.F (ss (u a)) ≠ fl (os (v a)) := by
      intro a
      rw [F1, F2]
      refine ⟨(T_ss (ue a)).mpr ((L.wu.mem a).mono (by omega)),
        (T_os (ve a)).mpr ((L.wv.mem a).mono (by omega)),
        nb_ss_os (ue a), (nb_ss_os (ve a)).symm, ?_, ?_, ?_, ?_⟩ <;>
        intro e <;> have := congrArg row e
      · rw [fl_ss, row_ss (ve a), row_so (ue a)] at this; simp at this
      · rw [fl_os, row_os (ue a), row_oo (ve a)] at this; simp at this
      · rw [fl_ss, row_os (ue a), row_so (ue a)] at this; simp at this
      · rw [fl_os, row_ss (ve a), row_oo (ve a)] at this; simp at this
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact key false
    · exact key true
  · have key : ∀ b x, Kept m (j+2) u' x → x ≠ ss (u b) ∧ x ≠ os (v b) := by
      intro b x hx
      obtain ⟨a, ⟨s, rfl | rfl⟩ | ⟨s, rfl | rfl⟩ | ⟨z, rfl⟩⟩ := hx
      · refine ⟨fun e => L.wu.z b a ((ss_inj (Z_ne m _) (ue b)).mp e).symm, fun e => ?_⟩
        have := congrArg row e; rw [row_ss (Z_ne m _), row_os (ve b)] at this; simp at this
      · refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg row e
        · rw [row_so (X_ne m _), row_ss (ue b)] at this; simp at this
        · rw [row_so (X_ne m _), row_os (ve b)] at this; simp at this
      · refine ⟨fun e => L.wu.x b a ((ss_inj (X_ne m _) (ue b)).mp e).symm, fun e => ?_⟩
        have := congrArg row e; rw [row_ss (X_ne m _), row_os (ve b)] at this; simp at this
      · refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg row e
        · rw [row_so (Z_ne m _), row_ss (ue b)] at this; simp at this
        · rw [row_so (Z_ne m _), row_os (ve b)] at this; simp at this
      · refine ⟨fun e => L.uu b a ((ss_inj (ue' a) (ue b)).mp e).symm, fun e => ?_⟩
        have := congrArg row e; rw [row_ss (ue' a), row_os (ve b)] at this; simp at this
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact key false
    · exact key true
  · intro P k hP
    have key : ∀ a, P (ss (u a)) = P (os (v a)) := by
      intro a; cases a
      · exact hP (ss (u false), os (v false)) (by simp)
      · exact hP (ss (u true), os (v true)) (by simp)
    obtain ⟨one, two, three, four, ps, po⟩ := D.absorb M k
    have c1 := L.half (j+2) (by omega) h2 _ ps
    have c2 := L.conn_q h1 h' (by omega) _ po
    have vT : ∀ a, T (2*m+5) j (v a) := fun a => (L.wv.mem a).mono (by omega)
    refine ⟨P (os (v false)), D.spread M k _ (fun x s => ?_) (fun x s => c2 s (vT _))⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (s.len (by omega))
    obtain ⟨l', e⟩ := L.wu.head a
    have uT : T (2*m+5) (j+2) (u a) := (L.wu.mem a).mono (by omega)
    have := c1 a l l' s (by rwa [← e])
    rw [← e] at this
    show P (ss (a :: l)) = _
    rw [this, key a]; exact c2 (vT a) (vT _)
end Lev
end
end Rows
