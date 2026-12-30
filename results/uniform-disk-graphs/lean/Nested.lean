/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Two nested intervals: the further cuts of two disjoint-free leaves form chains,
and all pieces but the innermost are trivial.
-/
import Disks

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {C D S : Finset (ℕ × ℕ)} [Group Λ] {x : V} {A : Finset V} {E M B v : V}

/-- `c` is `ce` or lies inside it on the curve `E`. -/
def Fam (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (E : V) (ce c : ℕ × ℕ) : Prop :=
  c ∈ D ∧ d.own c.1 = E ∧ (c = ce ∨ d.Ins ce (d.pl c.1))

/-- `c'` is a chord of `E` strictly inside `c`. -/
def Inn (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (E : V) (c c' : ℕ × ℕ) : Prop :=
  c' ∈ D ∧ d.own c'.1 = E ∧ c' ≠ c ∧ d.Ins c (d.pl c'.1)

open Classical in
/-- Number of chords strictly inside `c`. -/
noncomputable def num (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (E : V) (c : ℕ × ℕ) : ℕ :=
  (D.filter fun c' => Inn d D E c c').card

/-- The situation after the cuts in `J`, with no disjoint essential pair of `E` and `B`. -/
structure Nest (G : SimpleGraph V) (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (J : ℕ × ℕ)
    (E M B : V) (ce cb : ℕ × ℕ) (s₀ t₀ : ℕ) : Prop where
  inv : Inv G d D
  mem : J ∈ D
  own : d.own J.1 = M
  bd : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2
  hME : G.Adj M E
  hMB : G.Adj M B
  hEB : E ≠ B
  nd : ¬ Pair d D E B
  ceD : ce ∈ D ∧ d.own ce.1 = E
  cbD : cb ∈ D ∧ d.own cb.1 = B
  uniq : ∀ s t, d.Cr E B s t → d.Ins ce s → d.Ins cb t → s = s₀ ∧ t = t₀
  cr : d.Cr E B s₀ t₀
  s0 : ∀ c, Fam d D E ce c → d.Ins c s₀
  t0 : ∀ k, Fam d D B cb k → d.Ins k t₀

theorem Nest.symm (P : Picture G x A d) {J ce cb : ℕ × ℕ} {s₀ t₀ : ℕ}
    (N : Nest G d D J E M B ce cb s₀ t₀) : Nest G d D J B M E cb ce t₀ s₀ where
  inv := N.inv
  mem := N.mem
  own := N.own
  bd := N.bd
  hME := N.hMB
  hMB := N.hME
  hEB := N.hEB.symm
  nd h := N.nd (h.symm P (N.inv.ok B) (N.inv.ok E) N.hEB.symm)
  ceD := N.cbD
  cbD := N.ceD
  uniq s t h h1 h2 := (N.uniq t s (P.cr_symm _ _ _ _ h) h2 h1).symm
  cr := P.cr_symm _ _ _ _ N.cr
  s0 := N.t0
  t0 := N.s0

/-! ### Chords inside chords -/

omit [Group Λ] in
theorem ins_sub (h : d.Ok D v) {c c' : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) (hc' : c' ∈ D) (e' : d.own c'.1 = v) (hi : d.Ins c (d.pl c'.1))
    {z : ℕ} (hz : d.Ins c' z) : d.Ins c z := by
  have h1 := (h.place c hc c' hc' e e').1 hi
  simp only [Drawing.Ins] at *; omega

omit [Group Λ] in
theorem Inn.trans (h : d.Ok D v) {c c' c'' : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) (h1 : Inn d D v c c') (h2 : Inn d D v c' c'') : Inn d D v c c'' := by
  refine ⟨h2.1, h2.2.1, ?_, ins_sub h hc e h1.1 h1.2.1 h1.2.2.2 h2.2.2.2⟩
  rintro rfl
  have a := h1.2.2.2
  have b := h2.2.2.2
  have a' := (h.place _ hc _ h1.1 e h1.2.1).1 a
  have b' := (h.place _ h1.1 _ hc h1.2.1 e).1 b
  simp only [Drawing.Ins] at *; omega

omit [Group Λ] in
theorem Fam.inn (h : d.Ok D v) {ce c c' : ℕ × ℕ}
    (hce : ce ∈ D ∧ d.own ce.1 = v) (h1 : Fam d D v ce c) (h2 : Inn d D v c c') :
    Fam d D v ce c' := by
  refine ⟨h2.1, h2.2.1, Or.inr ?_⟩
  rcases h1.2.2 with rfl | h3
  · exact h2.2.2.2
  · exact ins_sub h hce.1 hce.2 h1.1 h1.2.1 h3 h2.2.2.2

omit [Group Λ] in
theorem Fam.ins (h : d.Ok D v) {ce c : ℕ × ℕ}
    (hce : ce ∈ D ∧ d.own ce.1 = v) (h1 : Fam d D v ce c) {z : ℕ} (hz : d.Ins c z) :
    d.Ins ce z := by
  rcases h1.2.2 with rfl | h3
  · exact hz
  · exact ins_sub h hce.1 hce.2 h1.1 h1.2.1 h3 hz

/-- Two chords around one place are nested. -/
theorem nested (P : Picture G x A d) (h : d.Ok D v) {c c' : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) (hc' : c' ∈ D) (e' : d.own c'.1 = v) (hne : c ≠ c') {s : ℕ}
    (hs : d.Ins c s) (hs' : d.Ins c' s) : Inn d D v c c' ∨ Inn d D v c' c := by
  have a := h.place c hc c' hc' e e'
  have b := h.place c' hc' c hc e' e
  have n := P.chords_ne h hc hc' e e' hne
  by_cases k : d.Ins c (d.pl c'.1)
  · exact Or.inl ⟨hc', e', hne.symm, k⟩
  · refine Or.inr ⟨hc, e, hne, ?_⟩
    simp only [Drawing.Ins] at *; omega

omit [Group Λ] in
theorem num_lt (h : d.Ok D v) {c c' : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) (h1 : Inn d D v c c') : num d D v c' < num d D v c := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c', by simp [h1, h1.1], fun h => (Finset.mem_filter.1 h).2.2.2.1 rfl⟩
  · intro c'' h''
    simp only [Finset.mem_filter] at *
    exact ⟨h''.1, h1.trans h hc e h''.2⟩

/-- In a chain there is an outermost chord strictly inside `c`. -/
theorem exists_next (P : Picture G x A d) (h : d.Ok D v) {c : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) {s : ℕ} (hs : ∀ c', Inn d D v c c' → d.Ins c' s)
    (hn : 0 < num d D v c) :
    ∃ c', Inn d D v c c' ∧ (∀ c'', Inn d D v c c'' → c'' = c' ∨ Inn d D v c' c'') ∧
      num d D v c = num d D v c' + 1 := by
  classical
  obtain ⟨c', h1, h2⟩ := Finset.exists_max_image (D.filter fun c' => Inn d D v c c')
    (num d D v) (Finset.card_pos.1 hn)
  simp only [Finset.mem_filter] at h1 h2
  have h3 : ∀ c'', Inn d D v c c'' → c'' = c' ∨ Inn d D v c' c'' := by
    intro c'' h''
    by_cases k : c'' = c'
    · exact Or.inl k
    · rcases nested P h h1.1 h1.2.2.1 h''.1 h''.2.1 (Ne.symm k) (hs c' h1.2) (hs c'' h'') with m | m
      · exact Or.inr m
      · have := num_lt h h''.1 h''.2.1 m
        have := h2 c'' ⟨h''.1, h''⟩
        omega
  refine ⟨c', h1.2, h3, ?_⟩
  have : (D.filter fun c'' => Inn d D v c c'') =
      insert c' (D.filter fun c'' => Inn d D v c' c'') := by
    ext c''
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨a, b⟩
      rcases h3 c'' b with k | k
      · exact Or.inl k
      · exact Or.inr ⟨a, k⟩
    · rintro (rfl | ⟨a, b⟩)
      · exact h1
      · exact ⟨a, h1.2.trans h hc e b⟩
  unfold num
  rw [this, Finset.card_insert_of_notMem]
  exact fun h => (Finset.mem_filter.1 h).2.2.2.1 rfl

/-! ### Finding a crossing -/

omit [Group Λ] in
/-- When no strand lies under a cap, curves without crossings are disjoint. -/
theorem dj_of_not_isX (hD : Inv G d D) {J : ℕ × ℕ} (hJ : J ∈ D) (hJM : d.own J.1 = M)
    (hin : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2) (hME : G.Adj M E) (hMB : G.Adj M B) {z z' : ℕ}
    (h : ∀ q, ¬ d.IsX D E z B z' q) : d.Dj D E z B z' where
  arcs s t hs h1 h2 := h (Sum.inl (s, t)) ⟨hs, h1, h2⟩
  left c _ hc hu hs _ hcu := not_surv hD hJ hMB hJM hu (und_of_inside (hin c hc.1) hcu) hs
  right c _ hc hu hs _ hcu := not_surv hD hJ hME hJM hu (und_of_inside (hin c hc.1) hcu) hs
  caps c c' hc hc' hl k := h (Sum.inr (c, c')) ⟨hc, hc', hl, k⟩

theorem cross_pair' (P : Picture G x A d) (hD : Inv G d D) {J : ℕ × ℕ} (hJ : J ∈ D)
    (hJM : d.own J.1 = M) (hin : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2) (hME : G.Adj M E)
    (hMB : G.Adj M B) (hEB : E ≠ B) {z z' : ℕ} (hz : z % 4 ≠ 0) (hz' : z' % 4 ≠ 0)
    {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (h : d.IsX D E z B z' q) :
    ∃ q', q' ≠ q ∧ d.IsX D E z B z' q' := by
  obtain ⟨q', h1, h2, -⟩ := P.cross_pair E B D z z' q hEB (hD.ok E) (hD.ok B) hz hz'
    (fun c u hc hu hs _ hcu => not_surv hD hJ hMB hJM hu (und_of_inside (hin c hc.1) hcu) hs)
    (fun c u hc hu hs _ hcu => not_surv hD hJ hME hJM hu (und_of_inside (hin c hc.1) hcu) hs) h
  exact ⟨q', h1, h2⟩

/-- Two innermost pieces of `E` and `B` cross on their retained arcs, unless they are a
disjoint pair. -/
theorem crossing_in (P : Picture G x A d) (hD : Inv G d D) {J : ℕ × ℕ} (hJ : J ∈ D)
    (hJM : d.own J.1 = M) (hin : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2) (hME : G.Adj M E)
    (hMB : G.Adj M B) (hEB : E ≠ B) (nd : ¬ Pair d D E B) {c k : ℕ × ℕ} (hc : Inner d D E c)
    (hk : Inner d D B k) : ∃ s t, d.Cr E B s t ∧ d.Ins c s ∧ d.Ins k t := by
  obtain ⟨z, z4, hz⟩ := exists_ins P (hD.ok E) hc.1 hc.2.1
  obtain ⟨z', z4', hz'⟩ := exists_ins P (hD.ok B) hk.1 hk.2.1
  have fin : ∀ s t, d.IsX D E z B z' (Sum.inl (s, t)) → d.Cr E B s t ∧ d.Ins c s ∧ d.Ins k t :=
    fun s t h => ⟨h.1, (h.2.1 c hc.1 hc.2.1).1 hz, (h.2.2 k hk.1 hk.2.1).1 hz'⟩
  have : ∃ q, d.IsX D E z B z' q := by
    by_contra hcon
    push Not at hcon
    exact nd ⟨z, z', z4, z4', inner_ess P (hD.ok E) hc z4 hz, inner_ess P (hD.ok B) hk z4' hz',
      dj_of_not_isX hD hJ hJM hin hME hMB hcon⟩
  obtain ⟨q, hq⟩ := this
  rcases q with ⟨s, t⟩ | ⟨c₁, k₁⟩
  · exact ⟨s, t, fin s t hq⟩
  · obtain ⟨q', hne, hq'⟩ := cross_pair' P hD hJ hJM hin hME hMB hEB z4 z4' hq
    rcases q' with ⟨s, t⟩ | ⟨c₂, k₂⟩
    · exact ⟨s, t, fin s t hq'⟩
    · have a := (cap_inner P (hD.ok E) hc hz c₁).1 hq.1
      have b := (cap_inner P (hD.ok E) hc hz c₂).1 hq'.1
      have a' := (cap_inner P (hD.ok B) hk hz' k₁).1 hq.2.1
      have b' := (cap_inner P (hD.ok B) hk hz' k₂).1 hq'.2.1
      exact absurd (by rw [a, b, a', b']) hne

/-! ### The induction along the chains -/

/-- No chord of `B` strictly inside `k` has an end under `c`. -/
def Matched (d : Drawing V Λ) (D : Finset (ℕ × ℕ)) (B : V) (c k : ℕ × ℕ) : Prop :=
  ∀ k', Inn d D B k k' → ¬ Und c k'.1 ∧ ¬ Und c k'.2

section Chain

variable {J ce cb : ℕ × ℕ} {s₀ t₀ : ℕ}

/-- The piece between two consecutive chords of `E` is trivial. -/
theorem between_null (P : Picture G x A d) (N : Nest G d D J E M B ce cb s₀ t₀)
    {c c' k : ℕ × ℕ} (hc : Fam d D E ce c) (hcc : Inn d D E c c')
    (hnext : ∀ c'', Inn d D E c c'' → c'' = c' ∨ Inn d D E c' c'') (hk : Fam d D B cb k)
    (hkk : 0 < num d D B k) (hM : Matched d D B c k) {z : ℕ} (hz : z % 4 ≠ 0)
    (hcz : d.Ins c z) (hcz' : ¬ d.Ins c' z) :
    d.cls E D z = none ∧ ∀ c'', d.Cap D E z c'' → c'' = c ∨ c'' = c' := by
  classical
  have okE := N.inv.ok E
  have okB := N.inv.ok B
  have caps : ∀ c'', d.Cap D E z c'' → c'' = c ∨ c'' = c' := by
    intro c'' h
    by_contra hcon
    push Not at hcon
    have a := (h.2.2 c hc.1 hc.2.1 hcon.1.symm).1 hcz
    rcases hnext c'' ⟨h.1, h.2.1, hcon.1, a⟩ with m | m
    · exact hcon.2 m
    · exact hcz' ((h.2.2 c' hcc.1 hcc.2.1 hcon.2.symm).2 m.2.2.2)
  refine ⟨?_, caps⟩
  by_contra hess
  obtain ⟨k', hk'⟩ := Finset.card_pos.1 hkk
  simp only [Finset.mem_filter] at hk'
  obtain ⟨ks, hks, hsub, hor⟩ := exists_inner P okB _ k' hk'.1 hk'.2.2.1 le_rfl
  have hkks : Inn d D B k ks := by
    rcases hor with rfl | hor
    · exact hk'.2
    · by_cases m : ks = k'
      · subst m; exact hk'.2
      · exact hk'.2.trans okB hk.1 hk.2.1 ⟨hks.1, hks.2.1, m, hor⟩
  have hfks := hk.inn okB N.cbD hkks
  obtain ⟨z', z4', hz'⟩ := exists_ins P okB hks.1 hks.2.1
  have noinl : ∀ s t, ¬ d.IsX D E z B z' (Sum.inl (s, t)) := by
    rintro s t ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have a := (h2 c hc.1 hc.2.1).1 hcz
    have b := (h3 ks hks.1 hks.2.1).1 hz'
    have e := (N.uniq s t h1 (hc.ins okE N.ceD a) (hfks.ins okB N.cbD b)).1
    subst e
    exact hcz' ((h2 c' hcc.1 hcc.2.1).2 (N.s0 c' (hc.inn okE N.ceD hcc)))
  have inr : ∀ q, d.IsX D E z B z' q → q = Sum.inr (c', ks) := by
    rintro (⟨s, t⟩ | ⟨c₁, k₁⟩) hq
    · exact (noinl s t hq).elim
    · have a := (cap_inner P okB hks hz' k₁).1 hq.2.1
      subst a
      rcases caps c₁ hq.1 with rfl | rfl
      · have m := hM k₁ hkks
        have l := hq.2.2.1
        simp only [Link] at l
        exact absurd l (by tauto)
      · rfl
  apply N.nd
  refine ⟨z, z', hz, z4', hess, inner_ess P okB hks z4' hz',
    dj_of_not_isX N.inv N.mem N.own N.bd N.hME N.hMB fun q hq => ?_⟩
  obtain ⟨q', h1, h2⟩ := cross_pair' P N.inv N.mem N.own N.bd N.hME N.hMB N.hEB hz z4' hq
  exact h1 ((inr q' h2).trans (inr q hq).symm)

/-- The matching passes to the next chords. -/
theorem matched_next (P : Picture G x A d) (N : Nest G d D J E M B ce cb s₀ t₀)
    {c c' k k' : ℕ × ℕ} (hc : Fam d D E ce c) (hcc : Inn d D E c c')
    (hnext : ∀ c'', Inn d D E c c'' → c'' = c' ∨ Inn d D E c' c'') (hk : Fam d D B cb k)
    (hkk : 0 < num d D B k) (hM : Matched d D B c k) (hk' : Inn d D B k k') :
    Matched d D B c' k' := by
  have okE := N.inv.ok E
  have okB := N.inv.ok B
  have pc := P.chord_pl okE hcc.1 hcc.2.1
  -- a place just outside `c'`
  obtain ⟨z, hz⟩ : ∃ z, z = min (d.pl c'.1) (d.pl c'.2) - 1 := ⟨_, rfl⟩
  have z4 : z % 4 ≠ 0 := by omega
  have hcz' : ¬ d.Ins c' z := by simp only [Drawing.Ins]; omega
  have near : ∀ c'' ∈ D, d.own c''.1 = E → c'' ≠ c' → (d.Ins c'' z ↔ d.Ins c'' (d.pl c'.1)) := by
    intro c'' h'' e'' hne
    have a := okE.place c'' h'' c' hcc.1 e'' hcc.2.1
    have b := P.chord_pl okE h'' e''
    have n := P.chords_ne okE h'' hcc.1 e'' hcc.2.1 hne
    simp only [Drawing.Ins] at *; omega
  have hcz : d.Ins c z := (near c hc.1 hc.2.1 hcc.2.2.1.symm).2 hcc.2.2.2
  obtain ⟨h0, caps⟩ := between_null P N hc hcc hnext hk hkk hM z4 hcz hcz'
  have hfk' := hk.inn okB N.cbD hk'
  have hcap : d.Cap D E z c' := ⟨hcc.1, hcc.2.1, near⟩
  -- every strand of `B` on or between the ends of `k'` ends a chord strictly inside `k`
  have hq : ∀ u, d.Hit B u → d.Ins k' (d.pl u) ∨ u = k'.1 ∨ u = k'.2 →
      ∀ c₁, d.Cap D E z c₁ → Und c₁ u → c₁ = c' := by
    intro u hu hor c₁ hc₁ hcu
    rcases caps c₁ hc₁ with rfl | rfl
    swap
    · rfl
    exfalso
    have hns := not_surv N.inv N.mem N.hMB N.own hu (und_of_inside (N.bd c₁ hc₁.1) hcu)
    unfold Drawing.Surv at hns
    simp only [not_forall] at hns
    obtain ⟨m, hm, em, hends⟩ := hns
    have em' := em.trans hu.2
    have hum : u = m.1 ∨ u = m.2 := by tauto
    have hkm : Inn d D B k m := by
      by_cases e : m = k'
      · subst e; exact hk'
      · refine hk'.trans okB hk.1 hk.2.1 ⟨hm, em', e, ?_⟩
        have n := okB.ends m hm k' hk'.1 em' hk'.2.1 e
        have pm := okB.place k' hk'.1 m hm hk'.2.1 em'
        rcases hor with hor | hor | hor <;> rcases hum with rfl | rfl
        · exact hor
        · exact pm.2 hor
        · exact absurd hor n.1
        · exact absurd hor n.2.2.1
        · exact absurd hor n.2.1
        · exact absurd hor n.2.2.2
    have := hM m hkm
    rcases hum with rfl | rfl
    · exact this.1 hcu
    · exact this.2 hcu
  have hX : ∀ s t, d.Cr E B s t → d.Ins k' t → ¬ d.Same D E z s := by
    intro s t h1 h2 h3
    have a := (h3 c hc.1 hc.2.1).1 hcz
    have e := (N.uniq s t h1 (hc.ins okE N.ceD a) (hfk'.ins okB N.cbD h2)).1
    subst e
    exact hcz' ((h3 c' hcc.1 hcc.2.1).2 (N.s0 c' (hc.inn okE N.ceD hcc)))
  intro k'' hk''
  have ck := okB.chord k'' hk''.1 hk''.2.1
  have main := fun p hp hpk => propagate P N.inv N.mem N.own N.bd N.hME N.hMB N.hEB z4 h0 hcap
    hk'.1 hk'.2.1 hX hq (p := p) hp hpk
  exact ⟨main _ ck.2.1 hk''.2.2.2,
    main _ ck.2.2.1 ((okB.place k' hk'.1 k'' hk''.1 hk'.2.1 hk''.2.1).1 hk''.2.2.2)⟩

/-- **All pieces but the innermost are trivial.** -/
theorem chain_null (P : Picture G x A d) (N : Nest G d D J E M B ce cb s₀ t₀) :
    ∀ (n : ℕ) (c k : ℕ × ℕ), num d D E c ≤ n → Fam d D E ce c → Fam d D B cb k →
      num d D E c ≤ num d D B k → Matched d D B c k → ∀ z, z % 4 ≠ 0 → d.Ins c z →
      d.cls E D z ≠ none → ∀ c', Inn d D E c c' → d.Ins c' z := by
  intro n
  induction n with
  | zero =>
    intro c k hn hc _ _ _ z _ _ _ c' hc'
    have := num_lt (N.inv.ok E) hc.1 hc.2.1 hc'
    omega
  | succ n ih =>
    intro c k hn hc hk hle hM z z4 hz hess c₁ hc₁
    have okE := N.inv.ok E
    have okB := N.inv.ok B
    have pos : 0 < num d D E c := (Nat.zero_le _).trans_lt (num_lt okE hc.1 hc.2.1 hc₁)
    have posk : 0 < num d D B k := pos.trans_le hle
    obtain ⟨c', h1, h2, h3⟩ := exists_next P okE hc.1 hc.2.1
      (fun c' h => N.s0 c' (hc.inn okE N.ceD h)) pos
    obtain ⟨k', m1, m2, m3⟩ := exists_next P okB hk.1 hk.2.1
      (fun k' h => N.t0 k' (hk.inn okB N.cbD h)) posk
    have hz' : d.Ins c' z := by
      by_contra hcon
      exact hess (between_null P N hc h1 h2 hk posk hM z4 hz hcon).1
    rcases h2 c₁ hc₁ with rfl | h4
    · exact hz'
    · exact ih c' k' (by omega) (hc.inn okE N.ceD h1) (hk.inn okB N.cbD m1) (by omega)
        (matched_next P N hc h1 h2 hk posk hM m1) z z4 hz' hess c₁ h4

end Chain

end DiskGraphs
