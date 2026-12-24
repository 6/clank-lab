import Tour.Odd

/-! The step for `k = 4`, where the inner permutation has several cycles. The middle
permutation is taken before its own cycles were joined. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section
namespace Lev
variable {m : ℕ} {f g : ℕ → W → W} {u v u' v' : Bool → W} (L : Lev m f g u v u' v')
variable {f' g' : ℕ → W → W} {x y x' y' : Bool → W} (L' : Lev (m+1) f' g' x y x' y')

include L L' in
theorem out4 (h2 : f' 2 = L.two.F)
    (h4 : ∀ z, St (T (2*m+7) 4) (f' 4) z ↔ (∃ r, St (T (2*m+5) 4) (f 4) (fl r) ∧ z = so r) ∨
      (∃ w, St (T (2*m+5) 2) (f 2) w ∧ z = os w)) :
    ∃ F G, Out (m+1) f' x' y' 4 F G := by
  have h3 : 1 + 2 ≤ 2*m+5 := by omega
  have D := L.data' le_rfl h3
  have MD := L.roots le_rfl h3
  have ne := fun {k w} (h : T (2*m+5) k w) => h.len (by omega)
  have ne' := fun {k w} (h : T (2*m+7) k w) => h.len (by omega)
  have mvD : Mv (T (2*m+7) 3) D.F D.G := D.mv
  have two := L.two
  have s2 : sgn 2 := by unfold sgn; rfl
  have s3 : sgn 3 := by unfold sgn; rfl
  have s4 : ¬ sgn 4 := by unfold sgn; decide
  -- roots of the two steps
  have rh3 : ∀ r, D.RH r ↔ Ends (2*m+5) r := fun r =>
    ((L.pair 2 le_rfl rfl (by omega) _).symm).trans (two.ends r)
  have rp3 : ∀ w, D.RP w ↔ T (2*m+5) 0 w := fun w =>
    (q_iff (f := f) le_rfl w).trans (by rw [Q0, ite_eq_left rfl])
  have st2 : ∀ z, St (T (2*m+7) 2) (f' 2) z ↔
      (∃ r, Ends (2*m+5) r ∧ z = so r) ∨ (∃ w, T (2*m+5) 0 w ∧ z = os w) := by
    intro z; rw [h2]; exact two.step_st
  have stU : ∀ z, St (T (2*m+7) 3) D.F z ↔ St (T (2*m+7) 2) (f' 2) z := by
    intro z
    rw [st2]
    refine (D.st (x := z)).trans ?_
    simp only [rh3, rp3]
  have E : Data (2*(m+1)+5) 2 (f' 4) (g' 4) D.G D.F (qF f' 2) (qG g' 2) := by
    refine L'.data (by omega) (by omega) mvD.symm ?_
    intro w s e
    right
    rw [Q0, ite_eq_right (by omega)]
    refine (stU _).mp ⟨mvD.gS s, ?_⟩
    rw [mvD.fg s, e, fl_fl]
  have qf : qF f' 2 = f' 2 := by rw [qF, ite_eq_right (by omega)]
  have rp4 : ∀ z, E.RP z ↔ St (T (2*m+7) 2) (f' 2) z := by
    intro z; show St _ (qF f' 2) z ↔ _; rw [qf]; exact Iff.rfl
  have rh4 : ∀ z, E.RH z ↔ St (T (2*m+7) 4) (f' 4) (fl z) := fun z => Iff.rfl
  -- every cycle of the middle permutation has a root
  have ME : Meets (T (2*m+7) 3) D.G (fun r => E.RH r ∨ E.RP r) := by
    refine Meets.symm (f := D.F) (g := D.G) ?_ mvD
    intro p k low z s
    have low' : ∀ z, St (T (2*m+7) 2) (f' 2) z → p z := fun z h =>
      low z (h.1.mono (by omega)) (.inr ((rp4 z).mpr h))
    obtain ⟨one, two', three, four, ps, po⟩ := D.absorb MD k
    obtain ⟨M, hM⟩ : ∃ M, 2*m+5 = 2*0+2+(2*M+3) := ⟨m, by omega⟩
    have r0 : Ends (2*m+5) (B true (2*0+2) (2*M+3)) := ⟨true, 0, M, by omega, rfl⟩
    have a1 : p (ss (B true (2*0+2) (2*M+3))) := by
      rw [← three _ ((rh3 _).mpr r0)]
      exact low' _ ((st2 _).mpr (.inl ⟨_, r0, rfl⟩))
    have a2 : p (os (Z m true)) := low' _ ((st2 _).mpr (.inr ⟨_, Z_T0 m _, rfl⟩))
    have := D.spread MD k True
      (fun w s => by
        have := L.conn 3 (by omega) (by omega) (by omega) _ ps s (r0.low.1.mono (by omega))
        exact this.trans (eq_true a1))
      (fun w s => by
        have := L.conn_q le_rfl (by omega) (by omega) _ po s ((Z_T0 m true).mono (by omega))
        exact this.trans (eq_true a2)) z s
    rw [this]; trivial
  -- images of the needed words
  have kd : ∀ a, D.F (Z (m+1) a) = X (m+1) a := by
    intro a
    have t := (L.e 3 (by omega) (by omega) a).1 s3
    rw [Z_succ, X_succ, Data.F, F_ss (Z_ne m a), t, ite_eq_right]
    exact L.nx 3 (by omega) (by omega) a
  have e2 : ∀ a, f 2 (Z m a) = X m a := fun a => (L.e 2 le_rfl (by omega) a).1 s2
  have g2 : kG f g 1 = g 2 := by rw [kG, ite_eq_left rfl]
  have k2 : kF f g 1 = f 2 := by rw [kF, ite_eq_left rfl]
  have Fso : ∀ w, T (2*m+5) 2 w → f 2 w ≠ fl w → chg (f 2 w) ≠ 0 →
      D.G (so w) = so (f 2 w) := by
    intro w s n c
    have s' := two.mv.fS s
    have : D.F (so (f 2 w)) = so w := by
      rw [Data.F, F_so (ne s'), ite_eq_right, ite_eq_right, g2, two.mv.gf s]
      · rw [rp3]; intro z; exact c (by have := z.2; omega)
      · rw [rh3, two.rh_iff s]; exact n
    rw [← this]; exact mvD.gf ((T_so (ne s')).mpr s')
  have Foo : ∀ w, T (2*m+5) 2 w → f 2 w ≠ fl w → chg (f 2 w) ≠ 0 →
      D.G (oo (f 2 w)) = oo w := by
    intro w s n c
    have : D.F (oo w) = oo (f 2 w) := by
      have k2w : kF f g 1 w = f 2 w := by rw [k2]
      rw [Data.F, F_oo (ne s), k2w, ite_eq_right]
      rw [rp3, rh3, two.rh_iff s]
      rintro (z | z)
      · exact n z
      · exact c (by have := z.2; omega)
    rw [← this]; exact mvD.gf ((T_oo (ne s)).mpr s)
  have rso : ∀ w, w ≠ [] → ¬ Ends (2*m+5) w → ¬ (E.RH (so w) ∨ E.RP (so w)) := by
    intro w hw n
    rw [rh4, rp4, fl_so, h4, st2]
    rintro ((⟨r, c, z⟩ | ⟨r, c, z⟩) | ⟨r, c, z⟩ | ⟨r, c, z⟩)
    · have hr : r ≠ [] := by rintro rfl; exact absurd c.1.1 (by simp [fl])
      have := congrArg row z; rw [row_ss hw, row_so hr] at this; simp at this
    · have := congrArg row z; rw [row_ss hw, row_os (ne c.1)] at this; simp at this
    · rw [so_inj hw (ne c.low.1)] at z; exact n (z ▸ c)
    · have := congrArg row z; rw [row_so hw, row_os (ne c)] at this; simp at this
  have roo : ∀ w, w ≠ [] → ¬ St (T (2*m+5) 2) (f 2) w → ¬ (E.RH (oo w) ∨ E.RP (oo w)) := by
    intro w hw n
    rw [rh4, rp4, fl_oo, h4, st2]
    rintro ((⟨r, c, z⟩ | ⟨r, c, z⟩) | ⟨r, c, z⟩ | ⟨r, c, z⟩)
    · have hr : r ≠ [] := by rintro rfl; exact absurd c.1.1 (by simp [fl])
      have := congrArg row z; rw [row_os hw, row_so hr] at this; simp at this
    · rw [os_inj hw (ne c.1)] at z; exact n (z ▸ c)
    · have := congrArg row z; rw [row_oo hw, row_so (ne c.low.1)] at this; simp at this
    · have := congrArg row z; rw [row_oo hw, row_os (ne c)] at this; simp at this
  have ros : ∀ w, w ≠ [] → ¬ T (2*m+5) 0 w → ¬ (E.RH (os w) ∨ E.RP (os w)) := by
    intro w hw n
    rw [rh4, rp4, fl_os, h4, st2]
    rintro ((⟨r, c, z⟩ | ⟨r, c, z⟩) | ⟨r, c, z⟩ | ⟨r, c, z⟩)
    · have hr : r ≠ [] := by rintro rfl; exact absurd c.1.1 (by simp [fl])
      have := congrArg row z; rw [row_oo hw, row_so hr] at this; simp at this
    · have := congrArg row z; rw [row_oo hw, row_os (ne c.1)] at this; simp at this
    · have := congrArg row z; rw [row_os hw, row_so (ne c.low.1)] at this; simp at this
    · rw [os_inj hw (ne c)] at z; exact n (z ▸ c)
  -- the squares
  let Good : W → Prop := fun w =>
    (Ends (2*m+5) w ∧ ∀ a, w ≠ B a (2*m+2) 3) ∨ ∃ a, w = Z m a
  have good : ∀ w, Good w → T (2*m+5) 1 w ∧ ¬ St (T (2*m+5) 2) (f 2) w ∧ f 2 w ≠ fl w ∧
      chg (f 2 w) ≠ 0 ∧ ¬ Ends (2*m+5) (f 2 w) := by
    intro w hw
    have t : T (2*m+5) 1 w := by
      rcases hw with ⟨h, _⟩ | ⟨a, rfl⟩
      · exact h.low.1
      · exact (Z_T0 m a).mono (by omega)
    have l : Lo w := by
      rcases hw with ⟨⟨a, i, j, _, rfl⟩, _⟩ | ⟨a, rfl⟩
      · rfl
      · rfl
    have ns : ¬ St (T (2*m+5) 2) (f 2) w := fun s => L.start_not_lo le_rfl (by omega) s l
    have t2 : T (2*m+5) 2 w := t.mono (by omega)
    have n : f 2 w ≠ fl w := fun e => ns ⟨t2, e⟩
    refine ⟨t, ns, n, ?_, fun c => n ((two.rh_iff t2).mp c)⟩
    rcases hw with ⟨h, h'⟩ | ⟨a, rfl⟩
    · refine (L.flow (fun z => z = w → chg (f 2 z) ≠ 0) ⟨?_, ?_⟩).2 w h h' rfl
      · intro z s e zw; subst zw; exact absurd e n
      · intro z _ c _ _; exact c
    · rw [e2, X_chg]; omega
  have fin : {w | Good w}.Finite := (finite_T (2*m+5) 1).subset fun w h => (good w h).1
  set Y := fin.toFinset.toList with hY
  have memY : ∀ w, w ∈ Y ↔ Good w := by intro w; simp [hY]
  have t2 : ∀ w, Good w → T (2*m+5) 2 w := fun w h => (good w h).1.mono (by omega)
  have F1 : ∀ w, Good w → E.F (oo (so w)) = oo (so (f 2 w)) := by
    intro w h
    obtain ⟨t, ns, n, c, e⟩ := good w h
    have hs := two.mv.fS (t2 w h)
    have n0 : so w ≠ [] := ne' ((T_so (ne t)).mpr t)
    rw [Data.F, F_oo n0, Fso w (t2 w h) n c, ite_eq_right (rso _ (ne hs) e)]
  have F2 : ∀ w, Good w → E.F (oo (oo (f 2 w))) = oo (oo w) := by
    intro w h
    obtain ⟨t, ns, n, c, e⟩ := good w h
    have hs := two.mv.fS (t2 w h)
    have n0 : oo (f 2 w) ≠ [] := ne' ((T_oo (ne hs)).mpr hs)
    rw [Data.F, F_oo n0, Foo w (t2 w h) n c, ite_eq_right (roo _ (ne t) ns)]
  have nso : ∀ {w : W}, w ≠ [] → so w ≠ [] := by
    intro w h; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [so]
  have noo : ∀ {w : W}, w ≠ [] → oo w ≠ [] := by
    intro w h; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [oo]
  have nos : ∀ {w : W}, w ≠ [] → os w ≠ [] := by
    intro w h; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [os]
  have nfl : ∀ w, Good w → w ≠ [] ∧ f 2 w ≠ [] := fun w h =>
    ⟨ne (t2 w h), ne (two.mv.fS (t2 w h))⟩
  refine L'.mkOut (by omega) (by omega) E ?_ (Y.map fun w => (oo (so w), oo (oo (f 2 w))))
    ?_ ?_ ?_ ?_
  · exact fun a => ⟨fun s => absurd s s4, fun _ => kd a⟩
  · rw [List.flatMap_map, List.nodup_flatMap]
    constructor
    · intro w hw
      obtain ⟨n1, n2⟩ := nfl w ((memY w).mp hw)
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      rw [oo_inj (nso n1) (noo n2)]
      intro e; have := congrArg row e; rw [row_so n1, row_oo n2] at this; simp at this
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne ?_
      intro w hw z hz wz
      have gw := (memY w).mp hw
      have gz := (memY z).mp hz
      obtain ⟨n1, n2⟩ := nfl w gw
      obtain ⟨n3, n4⟩ := nfl z gz
      have a1 : oo (so w) ≠ oo (so z) := by
        rw [Ne, oo_inj (nso n1) (nso n3), so_inj n1 n3]; exact wz
      have a2 : oo (oo (f 2 w)) ≠ oo (oo (f 2 z)) := by
        rw [Ne, oo_inj (noo n2) (noo n4), oo_inj n2 n4]
        exact fun e => wz (two.mv.inj (t2 w gw) (t2 z gz) e)
      have a3 : ∀ {p q : W}, p ≠ [] → q ≠ [] → oo (so p) ≠ oo (oo q) := by
        intro p q hp hq
        rw [Ne, oo_inj (nso hp) (noo hq)]
        intro e; have := congrArg row e; rw [row_so hp, row_oo hq] at this; simp at this
      simp [Function.onFun, List.Disjoint, a1, a2, a3 n1 n4, (a3 n3 n2).symm]
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    have gw := (memY w).mp hw
    obtain ⟨n1, n2⟩ := nfl w gw
    obtain ⟨t, ns, n, c, e⟩ := good w gw
    simp only [F1 w gw, F2 w gw]
    have r1 : ∀ {p q : W}, p ≠ [] → q ≠ [] → oo p ≠ fl (oo q) := by
      intro p q hp hq e
      have := congrArg row e; rw [fl_oo, row_oo hp, row_os hq] at this; simp at this
    refine ⟨(T_oo (nso n1)).mpr ((T_so n1).mpr (t2 w gw)),
      (T_oo (noo n2)).mpr ((T_oo n2).mpr (two.mv.fS (t2 w gw))), ?_, ?_,
      r1 (nso n2) (nso n1), r1 (noo n1) (noo n2), r1 (noo n1) (nso n1), r1 (nso n2) (noo n2)⟩
    · refine nb_oo (nb_oo_so n1).symm ?_
      rw [fl_so]; intro e
      have := congrArg row e; rw [row_oo n1, row_ss n1] at this; simp at this
    · refine nb_oo (nb_oo_so n2) ?_
      rw [fl_oo]; intro e
      have := congrArg row e; rw [row_so n2, row_os n2] at this; simp at this
  · intro q hq z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n1, n2⟩ := nfl w ((memY w).mp hw)
    obtain ⟨a, ⟨s, _⟩ | ⟨_, rfl | rfl⟩ | ⟨s, _⟩⟩ := hz
    · exact absurd s s4
    · constructor <;> intro e <;> have := congrArg row e
      · rw [row_ss (X_ne _ _), row_oo (nso n1)] at this; simp at this
      · rw [row_ss (X_ne _ _), row_oo (noo n2)] at this; simp at this
    · constructor <;> intro e <;> have := congrArg row e
      · rw [row_so (Z_ne _ _), row_oo (nso n1)] at this; simp at this
      · rw [row_so (Z_ne _ _), row_oo (noo n2)] at this; simp at this
    · omega
  · intro p k hp
    obtain ⟨one, two', three, four, ps, po⟩ := E.absorb ME k
    have sq : ∀ w, Good w → p (so (so w)) = p (so (oo (f 2 w))) := by
      intro w gw
      have h := hp _ (List.mem_map.mpr ⟨w, (memY w).mpr gw, rfl⟩)
      have hs := t2 w gw
      have hs' := two.mv.fS hs
      rwa [show p (oo (so w)) = _ from one _ ((T_so (ne hs)).mpr hs),
        show p (oo (oo (f 2 w))) = _ from one _ ((T_oo (ne hs')).mpr hs')] at h
    set c := p (ss (Z (m+1) false)) with hc
    have outer : ∀ w, T (2*m+7) 4 w → p (ss w) = c := fun w s =>
      L'.conn 4 (by omega) (by omega) (by omega) _ ps s ((Z_T0 (m+1) _).mono (by omega))
    have back : ∀ w, T (2*m+7) 3 w → ¬ (E.RH w ∨ E.RP w) → p (so w) = p (so (D.F w)) := by
      intro w s n
      have := two' (D.F w) (mvD.fS s) (by rwa [mvD.gf s])
      rwa [mvD.gf s] at this
    have walk : ∀ w, T (2*m+5) 2 w → f 2 w ≠ fl w → chg (f 2 w) ≠ 0 →
        p (so (oo w)) = p (so (oo (f 2 w))) := by
      intro w s n z
      have hs' := two.mv.fS s
      have := two' (oo (f 2 w)) ((T_oo (ne hs')).mpr hs')
      rw [Foo w s n z] at this
      exact this (roo w (ne s) (fun q => n q.2))
    have fl' := L.flow (fun w => p (so (oo w)) = c) (by
      refine ⟨fun w s e => ?_, fun w s z h => ?_⟩
      · have r : E.RH (oo w) := by
          rw [rh4, fl_oo, h4]; exact .inr ⟨w, ⟨s, e⟩, rfl⟩
        show p (so (oo w)) = c
        rw [three _ r]; exact outer _ (E.rh_back r).2.2
      · by_cases e : f 2 w = fl w
        · have r : E.RH (oo w) := by
            rw [rh4, fl_oo, h4]; exact .inr ⟨w, ⟨s, e⟩, rfl⟩
          show p (so (oo w)) = c
          rw [three _ r]; exact outer _ (E.rh_back r).2.2
        · show p (so (oo w)) = c
          rw [walk w s e z]; exact h)
    obtain ⟨fX, fE⟩ := fl'
    have rpso : ∀ r, Ends (2*m+5) r → E.RP (so r) := fun r h =>
      (rp4 _).mpr ((st2 _).mpr (.inl ⟨r, h, rfl⟩))
    have ends1 : ∀ r, Ends (2*m+5) r → (∀ a, r ≠ B a (2*m+2) 3) → p (os (so r)) = c := by
      intro r h h'
      have gw : Good r := .inl ⟨h, h'⟩
      obtain ⟨t, ns, n, z, e⟩ := good r gw
      rw [← four _ (rpso r h), sq r gw, ← walk r (t2 r gw) n z]
      exact fE r h h'
    have consts : ∀ a, p (so (so (Z m a))) = c := by
      intro a
      rw [sq _ (.inr ⟨a, rfl⟩), e2]; exact fX a
    have qq : qF f 1 = g1 := by rw [qF, ite_eq_left rfl]
    have down : ∀ a j i, i + 1 + j = 2*m+5 →
        p (so (os (B a (i+1) j))) = p (so (os (Z m a))) := by
      intro a j
      induction j with
      | zero => intro i e; rw [show i+1 = 2*m+5 by omega]; rfl
      | succ j ih =>
        intro i e
        have s : T (2*m+5) 1 (B a (i+1) (j+1)) := T_B (by omega)
        have n0 : ¬ T (2*m+5) 0 (B a (i+1) (j+1)) := by
          intro z; have := z.2; rw [chg_B] at this; omega
        rw [back _ ((T_os (ne s)).mpr s) (ros _ (ne s) n0), Data.F, F_os (ne s),
          ite_eq_right (by rw [rp3]; exact n0), qq, g1_B]
        exact ih (i+1) (by omega)
    have consts' : ∀ a, p (os (os (Z m a))) = c := by
      intro a
      have r : E.RP (os (Z m a)) := (rp4 _).mpr ((st2 _).mpr (.inr ⟨_, Z_T0 m a, rfl⟩))
      rw [← four _ r, ← consts (!a)]
      have s : T (2*m+5) 2 (Z m (!a)) := (Z_T0 m _).mono (by omega)
      have ze : ¬ Ends (2*m+5) (Z m (!a)) := by
        rintro ⟨b, i, j, _, h⟩
        have := congrArg chg h; rw [Z_chg, chg_B] at this; omega
      rw [back _ ((T_so (ne s)).mpr s) (rso _ (ne s) ze), Data.F, F_so (ne s),
        ite_eq_right (by rw [rh3]; exact ze), ite_eq_left (by rw [rp3]; exact Z_T0 m _), qq]
      have : g1 (Z m (!a)) = B a (0+1) (2*m+4) := by
        rw [Z, show 2*m+5 = 2*m+4+1 by omega, g1_const, Bool.not_not]
      rw [this]; exact (down a (2*m+4) 0 (by omega)).symm
    rw [qf] at po
    have special : ∀ a, p (os (ss (B a (2*m+2) 3))) = c := by
      intro a
      have po' := po
      rw [h2] at po'
      have := two.chain (p := fun w => p (os w)) po' a
      rw [show 2*m+5-3 = 2*m+2 by omega] at this
      rw [this]; exact consts' a
    have inner : ∀ w, T (2*m+7) 2 w → p (os w) = c := by
      refine fun w s => L'.meets (fun w => p (os w) = c) ?_ ?_ s
      · intro w s; show (p (os (f' 2 w)) = c) = _; rw [show p (os (f' 2 w)) = p (os w) from po s]
      · intro r _ h
        show p (os r) = c
        have := (two.step_ends r).mpr h
        rw [← h2] at this
        have e0 := po this.1
        have e1 : p (os (f' 2 (fl r))) = p (os (fl r)) := e0
        rw [this.2, fl_fl] at e1
        rw [e1]
        rcases (st2 _).mp this with ⟨r', hr, e⟩ | ⟨w, hw, e⟩
        · by_cases z : ∀ a, r' ≠ B a (2*m+2) 3
          · rw [e]; exact ends1 r' hr z
          · push Not at z
            obtain ⟨a, rfl⟩ := z
            have : r = ss (B a (2*m+2) 3) := by rw [← fl_fl r, e, fl_so]
            rw [← e1, this]; exact special a
        · obtain ⟨a, rfl⟩ := (T_zero (by omega)).mp hw
          rw [e]; exact consts' a
    exact ⟨c, E.spread ME k c outer inner⟩
end Lev
end
end Rows
