import Tour.Base

/-! Even length: two circuits for the length below, joined at every flip of the first letter. -/
namespace Rows
set_option autoImplicit false
open Classical
noncomputable section

/-- Reconnect two edges `a → f a` and `c → f c`, in one of the two possible ways, so that
their cycles become one. -/
theorem choice {S : W → Prop} {f g : W → W} (h : MvE (fun _ _ => True) S f g)
    (fin : {x | S x}.Finite) {a c : W} (sa : S a) (sc : S c) (ac : a ≠ c) :
    ∃ f' g', MvE (fun _ _ => True) S f' g' ∧ (∀ p, Pure S f' p → Pure S f p ∧ p a = p c) ∧
      (∀ x, S x → (∃ y, S y ∧ y ≠ a ∧ y ≠ c ∧ ((x = y ∧ f' x = f y) ∨ (x = f y ∧ f' x = y))) ∨
        ((x = a ∨ x = f a) ∧ (f' x = c ∨ f' x = f c)) ∨
        ((x = c ∨ x = f c) ∧ (f' x = a ∨ f' x = f a))) ∧
      (∀ y, S y → y ≠ a → y ≠ c → f' y = f y ∨ f' (f y) = y) ∧
      (∀ x, S x → x ≠ a → x ≠ c → x ≠ f a → x ≠ f c → f' x ≠ a → f' x ≠ c → f' x ≠ f a →
        f' x ≠ f c → f' (f' x) = x → f (f x) = x) := by
  have F := swp_mv h sa sc trivial trivial
  have ca := ac.symm
  by_cases q : ∀ p, Pure S (swp f a c) p → p a = p c
  · refine ⟨_, _, F, fun p k => ⟨swp_pure sa sc k (q p k), q p k⟩, ?_, ?_, ?_⟩
    · intro x s
      by_cases xa : x = a
      · subst xa; rw [swp_left]; exact .inr (.inl ⟨.inl rfl, .inr rfl⟩)
      by_cases xc : x = c
      · subst xc; rw [swp_right]; exact .inr (.inr ⟨.inl rfl, .inr rfl⟩)
      · exact .inl ⟨x, s, xa, xc, .inl ⟨rfl, swp_off f xa xc⟩⟩
    · intro y _ ya yc; exact .inl (swp_off f ya yc)
    · intro x _ xa xc _ _ z1 z2 _ _ e
      rw [swp_off f xa xc] at z1 z2 e
      rwa [swp_off f z1 z2] at e
  · push Not at q
    obtain ⟨p0, k0, sep⟩ := q
    set G := swpi f g a c with hG
    have kG : Pure S G p0 := by
      intro x s; have := k0 (F.gS s); rw [F.fg s] at this; exact this.symm
    have Fa : swp f a c a = f c := swp_left f a c
    have Fc : swp f a c c = f a := swp_right f a c
    have pfc : p0 (f c) = p0 a := by rw [← Fa]; exact k0 sa
    have pfa : p0 (f a) = p0 c := by rw [← Fc]; exact k0 sc
    let R : W → W := fun x => if p0 x = p0 c then G x else swp f a c x
    let R' : W → W := fun x => if p0 x = p0 c then swp f a c x else G x
    have Rin : ∀ x, p0 x = p0 c → R x = G x := fun x e => ite_eq_left e
    have Rout : ∀ x, p0 x ≠ p0 c → R x = swp f a c x := fun x e => ite_eq_right e
    have mR : MvE (fun _ _ => True) S R R' := by
      refine ⟨?_, ?_, ?_, ?_, fun _ _ => trivial⟩ <;> intro x s
      · by_cases e : p0 x = p0 c
        · rw [Rin x e]; exact F.gS s
        · rw [Rout x e]; exact F.fS s
      · simp only [R']; split_ifs
        · exact F.fS s
        · exact F.gS s
      · by_cases e : p0 x = p0 c
        · rw [Rin x e]; simp only [R']; rw [ite_eq_left ((kG s).trans e), F.fg s]
        · rw [Rout x e]; simp only [R']
          rw [ite_eq_right (fun z => e ((k0 s).symm.trans z)), F.gf s]
      · by_cases e : p0 x = p0 c
        · simp only [R']; rw [ite_eq_left e, Rin _ ((k0 s).trans e), F.gf s]
        · simp only [R']
          rw [ite_eq_right e, Rout _ (fun z => e ((kG s).symm.trans z)), F.fg s]
    have sb := h.fS sa
    have sd := h.fS sc
    have ab : a ≠ f a := fun e => sep (by rw [← pfa, ← e])
    have Ra : R a = f c := by rw [Rout a sep, Fa]
    have Rb : R (f a) = c := by
      rw [Rin _ pfa]; have := F.gf sc; rwa [Fc] at this
    have R0 : Pure S R p0 := by
      intro x s
      by_cases e : p0 x = p0 c
      · rw [Rin x e]; exact kG s
      · rw [Rout x e]; exact k0 s
    have mF := swp_mv mR sa sb trivial trivial
    have fa : swp R a (f a) a = c := by rw [swp_left, Rb]
    have fb : swp R a (f a) (f a) = f c := by rw [swp_right, Ra]
    have Gg : ∀ x, x ≠ f c → x ≠ f a → G x = g x := fun x h1 h2 => by
      simp only [hG, swpi]; rw [ite_eq_right h1, ite_eq_right h2]
    refine ⟨_, _, mF, ?_, ?_, ?_, ?_⟩
    · intro p k
      have e := swp_joins mR fin sa sb R0 (by rw [pfa]; exact sep) k
      have kR := swp_pure sa sb k e
      have kF : Pure S (swp f a c) p := by
        intro x s
        by_cases z : p0 x = p0 c
        · have := kR (F.fS s)
          rw [Rin _ ((k0 s).trans z), F.gf s] at this; exact this.symm
        · have := kR s; rwa [Rout x z] at this
      have e' : p a = p c := by
        rw [e, ← Fc]; exact kF sc
      exact ⟨swp_pure sa sc kF e', e'⟩
    · intro x s
      by_cases xa : x = a
      · subst xa; rw [fa]; exact .inr (.inl ⟨.inl rfl, .inl rfl⟩)
      by_cases xb : x = f a
      · subst xb; rw [fb]; exact .inr (.inl ⟨.inr rfl, .inr rfl⟩)
      left
      rw [swp_off R xa xb]
      by_cases z : p0 x = p0 c
      · have xd : x ≠ f c := fun e => sep (by rw [← pfc, ← e, z])
        rw [Rin x z, Gg x xd xb]
        refine ⟨g x, h.gS s, fun e => xb ?_, fun e => xd ?_, .inr ⟨(h.fg s).symm, rfl⟩⟩
        · rw [← e, h.fg s]
        · rw [← e, h.fg s]
      · have xc : x ≠ c := fun e => z (by rw [e])
        exact ⟨x, s, xa, xc, .inl ⟨rfl, by rw [Rout x z, swp_off f xa xc]⟩⟩
    · intro y s ya yc
      by_cases z : p0 y = p0 c
      · right
        have fy : swp f a c y = f y := swp_off f ya yc
        have z' : p0 (f y) = p0 c := by rw [← fy, k0 s, z]
        have n1 : f y ≠ a := fun e => sep (by rw [← e, z'])
        have n2 : f y ≠ f a := fun e => ya (h.inj s sa e)
        rw [swp_off R n1 n2, Rin _ z', ← fy]; exact F.gf s
      · left
        have n2 : y ≠ f a := fun e => z (by rw [e, pfa])
        rw [swp_off R ya n2, Rout y z, swp_off f ya yc]
    · intro x s xa xc xb xd z1 z2 z3 z4 e
      rw [swp_off R xa xb] at z1 z2 z3 z4 e
      rw [swp_off R z1 z3] at e
      by_cases z : p0 x = p0 c
      · rw [Rin x z, Gg x xd xb] at e z3 z4
        have z' : p0 (g x) = p0 c := by
          rw [← Gg x xd xb, kG s, z]
        rw [Rin _ z', Gg _ z4 z3] at e
        have s1 := h.gS s
        have e1 : f x = g x := by
          conv_lhs => rw [← e]
          exact h.fg s1
        rw [e1]; exact h.fg s
      · rw [Rout x z, swp_off f xa xc] at e z1 z2
        have z' : p0 (f x) ≠ p0 c := by
          rw [← swp_off f xa xc, k0 s]; exact z
        rwa [Rout _ z', swp_off f z1 z2] at e

/-- Repeat the first letter. -/
def ds : W → W
  | a :: l => a :: a :: l
  | [] => []
/-- Put the opposite of the first letter in front. -/
def dd : W → W
  | a :: l => (!a) :: a :: l
  | [] => []

theorem T_ds {N k : ℕ} {v : W} (h : v ≠ []) : T (N+1) k (ds v) ↔ T N k v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [T, ds, chg]
theorem T_dd {N k : ℕ} {v : W} (h : v ≠ []) : T (N+1) (k+1) (dd v) ↔ T N k v := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [T, dd, chg] <;> omega
theorem ds_or {x : W} (h : 2 ≤ x.length) : ∃ v, v ≠ [] ∧ (x = ds v ∨ x = dd v) := by
  match x, h with
  | a :: b :: l, _ => exact ⟨b :: l, by simp, by cases a <;> cases b <;> simp [ds, dd]⟩
theorem ds_inj {v w : W} (hv : v ≠ []) (hw : w ≠ []) : ds v = ds w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [ds]
theorem dd_inj {v w : W} (hv : v ≠ []) (hw : w ≠ []) : dd v = dd w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [dd]
theorem ds_ne_dd {v w : W} (hv : v ≠ []) (hw : w ≠ []) : ds v ≠ dd w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  cases a <;> cases b <;> simp [ds, dd]
theorem nb_ds {v w : W} (h : Nb v w) (n : w ≠ fl v) : Nb (ds v) (ds w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n; exact .tail _ (.tail _ k)
theorem nb_dd {v w : W} (h : Nb v w) (n : w ≠ fl v) : Nb (dd v) (dd w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n; exact .tail _ (.tail _ k)
/-- The four words around a flip of the first letter form a square. -/
theorem nb_sq {v : W} (h : v ≠ []) : Nb (ds v) (dd v) ∧ Nb (ds v) (dd (fl v)) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨.head a _, by simpa [ds, dd, fl] using Nb.tail a (.head a l)⟩

/-- The two circuits side by side. -/
def side (H K : W → W) (x : W) : W := if Lo x then ds (H (x.drop 1)) else dd (K (x.drop 1))
theorem side_ds {H K : W → W} {v : W} (h : v ≠ []) : side H K (ds v) = ds (H v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [side, ds, Lo]
theorem side_dd {H K : W → W} {v : W} (h : v ≠ []) : side H K (dd v) = dd (K v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [side, dd, Lo]

set_option maxHeartbeats 1000000 in
/-- Two permutations with the same first-letter flips give one circuit for the next length. -/
theorem sew {N j : ℕ} (hN : 1 ≤ N) {H H' K K' : W → W} (mH : Mv (T N (j+1)) H H')
    (mK : Mv (T N j) K K') (same : ∀ v, St (T N (j+1)) H v ↔ St (T N j) K v)
    (one : ∀ v, St (T N (j+1)) H v → H (fl v) ≠ v ∧ K (fl v) ≠ v)
    (cH : Conn (T N (j+1)) H) (cK : Meets (T N j) K (St (T N j) K)) :
    ∃ F G, Mv (T (N+1) (j+1)) F G ∧ Conn (T (N+1) (j+1)) F := by
  have ne := fun {k w} (h : T N k w) => h.len hN
  have rowsT : ∀ x, T (N+1) (j+1) x → ∃ v, v ≠ [] ∧
      ((x = ds v ∧ T N (j+1) v) ∨ (x = dd v ∧ T N j v)) := by
    intro x h
    obtain ⟨v, hv, rfl | rfl⟩ := ds_or (x := x) (by rw [h.1]; omega)
    · exact ⟨v, hv, .inl ⟨rfl, (T_ds hv).mp h⟩⟩
    · exact ⟨v, hv, .inr ⟨rfl, (T_dd hv).mp h⟩⟩
  have go : ∀ {H H' K K' : W → W}, Mv (T N (j+1)) H H' → Mv (T N j) K K' →
      (∀ x, T (N+1) (j+1) x → T (N+1) (j+1) (side H K x)) ∧
        ∀ x, T (N+1) (j+1) x → side H' K' (side H K x) = x := by
    intro H H' K K' mH mK
    constructor <;> intro x hx <;> obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := rowsT x hx
    · rw [side_ds hv]; exact (T_ds (ne (mH.fS s))).mpr (mH.fS s)
    · rw [side_dd hv]; exact (T_dd (ne (mK.fS s))).mpr (mK.fS s)
    · rw [side_ds hv, side_ds (ne (mH.fS s)), mH.gf s]
    · rw [side_dd hv, side_dd (ne (mK.fS s)), mK.gf s]
  have m0 : MvE (fun _ _ => True) (T (N+1) (j+1)) (side H K) (side H' K') :=
    ⟨(go mH mK).1, (go mH.symm mK.symm).1, (go mH mK).2, (go mH.symm mK.symm).2,
      fun _ _ => trivial⟩
  -- the pairs that are not edges
  let Vt : W → W → W → Prop := fun v x y =>
    (x = ds v ∧ y = ds (fl v)) ∨ (x = ds (fl v) ∧ y = ds v) ∨
      (x = dd v ∧ y = dd (fl v)) ∨ (x = dd (fl v) ∧ y = dd v)
  let Start := St (T N (j+1)) H
  have nel : ∀ {v}, v ≠ [] → fl v ≠ [] := by
    intro v h; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [fl]
  -- different starts give disjoint squares
  have flstart : ∀ {v w}, Start v → Start w → v ≠ fl w := by
    intro v w sv sw e
    apply (one w sw).1
    rw [← e, sv.2, e, fl_fl]
  have inT : ∀ {v}, Start v → T N j v ∧ T N j (fl v) := by
    intro v s
    have := (same v).mp s
    exact ⟨this.1, by rw [← this.2]; exact mK.fS this.1⟩
  have key : ∀ (L : List W), L.Nodup → (∀ v ∈ L, Start v) → ∀ (f g : W → W),
      MvE (fun _ _ => True) (T (N+1) (j+1)) f g →
      (∀ x, T (N+1) (j+1) x → Nb x (f x) ∨ ∃ v ∈ L, Vt v x (f x)) →
      (∀ v ∈ L, ((f (ds v) = ds (fl v) ∧ f (ds (fl v)) ≠ ds v) ∨
          (f (ds (fl v)) = ds v ∧ f (ds v) ≠ ds (fl v))) ∧
        ((f (dd v) = dd (fl v) ∧ f (dd (fl v)) ≠ dd v) ∨
          (f (dd (fl v)) = dd v ∧ f (dd v) ≠ dd (fl v)))) →
      ∃ F G, Mv (T (N+1) (j+1)) F G ∧ ∀ p, Pure (T (N+1) (j+1)) F p →
        Pure (T (N+1) (j+1)) f p ∧ ∀ v ∈ L, p (ds v) = p (dd v) := by
    intro L
    induction L with
    | nil =>
      intro _ _ f g m e _
      refine ⟨f, g, ⟨m.fS, m.gS, m.gf, m.fg, fun x s => ?_⟩, fun p k => ⟨k, by simp⟩⟩
      simpa using e x s
    | cons v L ih =>
      intro nd st f g m ed ori
      have sv : Start v := st v (by simp)
      obtain ⟨t1, t2⟩ := inT sv
      have n1 := ne t1
      have n2 := ne t2
      have S1 : T (N+1) (j+1) (ds v) := (T_ds n1).mpr (t1.mono (by omega))
      have S2 : T (N+1) (j+1) (ds (fl v)) := (T_ds n2).mpr (t2.mono (by omega))
      have S3 : T (N+1) (j+1) (dd v) := (T_dd n1).mpr t1
      have S4 : T (N+1) (j+1) (dd (fl v)) := (T_dd n2).mpr t2
      obtain ⟨o1, o2⟩ := ori v (by simp)
      obtain ⟨a, c, sa, sc, ha, hc, ua, uc⟩ : ∃ a c, T (N+1) (j+1) a ∧ T (N+1) (j+1) c ∧
          ((a = ds v ∧ f a = ds (fl v)) ∨ (a = ds (fl v) ∧ f a = ds v)) ∧
          ((c = dd v ∧ f c = dd (fl v)) ∨ (c = dd (fl v) ∧ f c = dd v)) ∧
          f (f a) ≠ a ∧ f (f c) ≠ c := by
        rcases o1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases o2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact ⟨_, _, S1, S3, .inl ⟨rfl, p1⟩, .inl ⟨rfl, q1⟩, by rwa [p1], by rwa [q1]⟩
        · exact ⟨_, _, S1, S4, .inl ⟨rfl, p1⟩, .inr ⟨rfl, q1⟩, by rwa [p1], by rwa [q1]⟩
        · exact ⟨_, _, S2, S3, .inr ⟨rfl, p1⟩, .inl ⟨rfl, q1⟩, by rwa [p1], by rwa [q1]⟩
        · exact ⟨_, _, S2, S4, .inr ⟨rfl, p1⟩, .inr ⟨rfl, q1⟩, by rwa [p1], by rwa [q1]⟩
      have ac : a ≠ c := by
        rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ 
        · exact ds_ne_dd n1 n1
        · exact ds_ne_dd n1 n2
        · exact ds_ne_dd n2 n1
        · exact ds_ne_dd n2 n2
      obtain ⟨f', g', m', pu, e1, e2, e3⟩ := choice m (finite_T _ _) sa sc ac
      obtain ⟨sq1, sq2⟩ := nb_sq n1
      obtain ⟨sq3, sq4⟩ := nb_sq n2
      rw [fl_fl] at sq4
      have edge : ∀ x y, (x = a ∨ x = f a) → (y = c ∨ y = f c) → Nb x y := by
        intro x y hx hy
        have hx' : x = ds v ∨ x = ds (fl v) := by
          rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hx with h | h
          · exact .inl (h.trans p)
          · exact .inr (h.trans q)
          · exact .inr (h.trans p)
          · exact .inl (h.trans q)
        have hy' : y = dd v ∨ y = dd (fl v) := by
          rcases hc with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hy with h | h
          · exact .inl (h.trans p)
          · exact .inr (h.trans q)
          · exact .inr (h.trans p)
          · exact .inl (h.trans q)
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact sq1
        · exact sq2
        · exact sq4
        · exact sq3
      have nd' := List.nodup_cons.mp nd
      -- words of another square are none of the four
      have away : ∀ w ∈ L, ∀ x, (x = ds w ∨ x = ds (fl w) ∨ x = dd w ∨ x = dd (fl w)) →
          x ≠ a ∧ x ≠ c ∧ x ≠ f a ∧ x ≠ f c := by
        intro w hw x hx
        have sw : Start w := st w (by simp [hw])
        obtain ⟨t3, t4⟩ := inT sw
        have n3 := ne t3
        have n4 := ne t4
        have vw : w ≠ v := fun e => nd'.1 (e ▸ hw)
        have wf : w ≠ fl v := flstart sw sv
        have fw : fl w ≠ v := fun e => flstart sv sw e.symm
        have ff : fl w ≠ fl v := fun e => vw (fl_inj e)
        have four : x ≠ ds v ∧ x ≠ ds (fl v) ∧ x ≠ dd v ∧ x ≠ dd (fl v) := by
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨(ds_inj n3 n1).not.mpr vw, (ds_inj n3 n2).not.mpr wf, ds_ne_dd n3 n1,
              ds_ne_dd n3 n2⟩
          · exact ⟨(ds_inj n4 n1).not.mpr fw, (ds_inj n4 n2).not.mpr ff, ds_ne_dd n4 n1,
              ds_ne_dd n4 n2⟩
          · exact ⟨(ds_ne_dd n1 n3).symm, (ds_ne_dd n2 n3).symm, (dd_inj n3 n1).not.mpr vw,
              (dd_inj n3 n2).not.mpr wf⟩
          · exact ⟨(ds_ne_dd n1 n4).symm, (ds_ne_dd n2 n4).symm, (dd_inj n4 n1).not.mpr fw,
              (dd_inj n4 n2).not.mpr ff⟩
        obtain ⟨f1, f2, f3, f4⟩ := four
        rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hc with ⟨p', q'⟩ | ⟨p', q'⟩ <;>
          rw [q, q', p, p']
        · exact ⟨f1, f3, f2, f4⟩
        · exact ⟨f1, f4, f2, f3⟩
        · exact ⟨f2, f3, f1, f4⟩
        · exact ⟨f2, f4, f1, f3⟩
      have ed' : ∀ x, T (N+1) (j+1) x → Nb x (f' x) ∨ ∃ v ∈ L, Vt v x (f' x) := by
        intro x sx
        rcases e1 x sx with ⟨y, sy, ya, yc, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hy : Nb y (f y) ∨ ∃ v ∈ L, Vt v y (f y) := by
            rcases ed y sy with h | ⟨w, hw, h⟩
            · exact .inl h
            · rcases List.mem_cons.mp hw with rfl | hw
              · exfalso
                have back : ∀ {b}, f b = y → f y = b → T (N+1) (j+1) b → f (f b) = b := by
                  intro b h1 h2 _; rw [h1, h2]
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases ha with ⟨p, q⟩ | ⟨p, q⟩
                  · exact ya (h1.trans p.symm)
                  · exact ua (back (q.trans h1.symm) (h2.trans p.symm) sa)
                · rcases ha with ⟨p, q⟩ | ⟨p, q⟩
                  · exact ua (back (q.trans h1.symm) (h2.trans p.symm) sa)
                  · exact ya (h1.trans p.symm)
                · rcases hc with ⟨p, q⟩ | ⟨p, q⟩
                  · exact yc (h1.trans p.symm)
                  · exact uc (back (q.trans h1.symm) (h2.trans p.symm) sc)
                · rcases hc with ⟨p, q⟩ | ⟨p, q⟩
                  · exact uc (back (q.trans h1.symm) (h2.trans p.symm) sc)
                  · exact yc (h1.trans p.symm)
              · exact .inr ⟨w, hw, h⟩
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · rw [h]; exact hy
          · rw [h]
            rcases hy with hy | ⟨w, hw, hy⟩
            · exact .inl hy.symm
            · refine .inr ⟨w, hw, ?_⟩
              rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact .inr (.inl ⟨h2, h1⟩)
              · exact .inl ⟨h2, h1⟩
              · exact .inr (.inr (.inr ⟨h2, h1⟩))
              · exact .inr (.inr (.inl ⟨h2, h1⟩))
        · exact .inl (edge _ _ h1 h2)
        · exact .inl (edge _ _ h2 h1).symm
      have ori' : ∀ x y, T (N+1) (j+1) x → T (N+1) (j+1) y →
          (x ≠ a ∧ x ≠ c ∧ x ≠ f a ∧ x ≠ f c) → (y ≠ a ∧ y ≠ c ∧ y ≠ f a ∧ y ≠ f c) →
          ((f x = y ∧ f y ≠ x) ∨ (f y = x ∧ f x ≠ y)) →
          ((f' x = y ∧ f' y ≠ x) ∨ (f' y = x ∧ f' x ≠ y)) := by
        intro x y sx sy ax ay h
        have some : f' x = y ∨ f' y = x := by
          rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · rcases e2 x sx ax.1 ax.2.1 with z | z
            · exact .inl (z.trans h)
            · right; rwa [h] at z
          · rcases e2 y sy ay.1 ay.2.1 with z | z
            · exact .inr (z.trans h)
            · left; rwa [h] at z
        have nb : ¬ (f' x = y ∧ f' y = x) := by
          rintro ⟨z1, z2⟩
          have := e3 x sx ax.1 ax.2.1 ax.2.2.1 ax.2.2.2 (z1 ▸ ay.1) (z1 ▸ ay.2.1) (z1 ▸ ay.2.2.1)
            (z1 ▸ ay.2.2.2) (by rw [z1, z2])
          rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [h] at this; exact h' this
          · exact h' (m.inj (m.fS sx) sy (this.trans h.symm))
        rcases some with z | z
        · exact .inl ⟨z, fun z' => nb ⟨z, z'⟩⟩
        · exact .inr ⟨z, fun z' => nb ⟨z', z⟩⟩
      obtain ⟨F, G, mF, pF⟩ := ih nd'.2 (fun w hw => st w (by simp [hw])) f' g' m' ed' (by
        intro w hw
        obtain ⟨t3, t4⟩ := inT (st w (by simp [hw]))
        obtain ⟨o3, o4⟩ := ori w (by simp [hw])
        have aw := away w hw
        exact ⟨ori' _ _ ((T_ds (ne t3)).mpr (t3.mono (by omega)))
            ((T_ds (ne t4)).mpr (t4.mono (by omega))) (aw _ (.inl rfl)) (aw _ (.inr (.inl rfl))) o3,
          ori' _ _ ((T_dd (ne t3)).mpr t3) ((T_dd (ne t4)).mpr t4)
            (aw _ (.inr (.inr (.inl rfl)))) (aw _ (.inr (.inr (.inr rfl)))) o4⟩)
      refine ⟨F, G, mF, fun p k => ?_⟩
      obtain ⟨k1, k2⟩ := pF p k
      obtain ⟨k3, k4⟩ := pu p k1
      refine ⟨k3, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · have h1 : p a = p (ds w) := by
          rcases ha with ⟨p1, q⟩ | ⟨p1, q⟩
          · rw [p1]
          · rw [← k3 sa, q]
        have h2 : p c = p (dd w) := by
          rcases hc with ⟨p1, q⟩ | ⟨p1, q⟩
          · rw [p1]
          · rw [← k3 sc, q]
        rw [← h1, ← h2, k4]
      · exact k2 w hw
  have finS : {v | Start v}.Finite := (finite_T N (j+1)).subset fun v h => h.1
  have mem : ∀ v, v ∈ finS.toFinset.toList ↔ Start v := by intro v; simp
  obtain ⟨F, G, mF, pF⟩ := key finS.toFinset.toList (Finset.nodup_toList _)
    (fun v h => (mem v).mp h) _ _ m0
    (by
      intro x hx
      obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := rowsT x hx
      · rw [side_ds hv]
        by_cases e : H v = fl v
        · exact .inr ⟨v, (mem v).mpr ⟨s, e⟩, .inl ⟨rfl, by rw [e]⟩⟩
        · exact .inl (nb_ds (mH.nb s) e)
      · rw [side_dd hv]
        by_cases e : K v = fl v
        · exact .inr ⟨v, (mem v).mpr ((same v).mpr ⟨s, e⟩), .inr (.inr (.inl ⟨rfl, by rw [e]⟩))⟩
        · exact .inl (nb_dd (mK.nb s) e))
    (by
      intro v hv
      have sv := (mem v).mp hv
      obtain ⟨t1, t2⟩ := inT sv
      obtain ⟨o1, o2⟩ := one v sv
      have k1 := (same v).mp sv
      have n := ne t1
      have n' := ne t2
      rw [side_ds n, side_ds n', side_dd n, side_dd n', sv.2, k1.2]
      refine ⟨.inl ⟨rfl, ?_⟩, .inl ⟨rfl, ?_⟩⟩
      · rw [Ne, ds_inj (ne (mH.fS (t2.mono (by omega)))) n]; exact o1
      · rw [Ne, dd_inj (ne (mK.fS t2)) n]; exact o2)
  refine ⟨F, G, mF, ?_⟩
  intro p k
  obtain ⟨k1, k2⟩ := pF p k
  have pH : Pure (T N (j+1)) H (fun v => p (ds v)) := by
    intro v s; have := k1 ((T_ds (ne s)).mpr s); rwa [side_ds (ne s)] at this
  have pK : Pure (T N j) K (fun v => p (dd v)) := by
    intro v s; have := k1 ((T_dd (ne s)).mpr s); rwa [side_dd (ne s)] at this
  have base : T N (j+1) (B true N 0) := by
    exact ⟨by simp [B_len], by rw [chg_const]; omega⟩
  set c := p (ds (B true N 0)) with hc
  have q1 : ∀ v, T N (j+1) v → p (ds v) = c := fun v s => cH _ pH s base
  have q2 : ∀ v, T N j v → p (dd v) = c := by
    refine fun v s => cK (fun v => p (dd v) = c) ?_ ?_ s
    · intro v s; show (p (dd (K v)) = c) = _; rw [show p (dd (K v)) = p (dd v) from pK s]
    · intro r _ h
      have sr := (same r).mpr h
      show p (dd r) = c
      rw [← k2 r ((mem r).mpr sr)]; exact q1 r sr.1
  have all : ∀ x, T (N+1) (j+1) x → p x = c := by
    intro x hx
    obtain ⟨v, hv, ⟨rfl, s⟩ | ⟨rfl, s⟩⟩ := rowsT x hx
    · exact q1 v s
    · exact q2 v s
  intro x y sx sy; rw [all x sx, all y sy]
end
end Rows
