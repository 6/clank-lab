/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The four-edge rule, and the surgery process for every finite family.
-/
import Nested

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {C D S T : Finset (ℕ × ℕ)} [Group Λ] {x : V} {A : Finset V} {E M B v : V}

/-- Only the chords on `v` matter for `v`. -/
theorem cls_chords (P : Picture G x A d) (hC : d.Ok C v) (hD : d.Ok D v)
    (h : ∀ c, d.own c.1 = v → (c ∈ C ↔ c ∈ D)) {z : ℕ} (hz : z % 4 ≠ 0) :
    d.cls v C z = d.cls v D z :=
  P.congr v C D z z hC hD hz hz
    (fun c => ⟨fun k => ⟨(h c k.2.1).1 k.1, k.2.1, fun c' h' e' => k.2.2 c' ((h c' e').2 h') e'⟩,
      fun k => ⟨(h c k.2.1).2 k.1, k.2.1, fun c' h' e' => k.2.2 c' ((h c' e').1 h') e'⟩⟩)
    (fun _ _ => Iff.rfl)

omit [Group Λ] in
/-- The last cut that is not in `C` can be undone. -/
theorem exists_undo (hS : d.Ok S v)
    (hC : ∀ c ∈ C, d.own c.1 = v → ∀ c' ∈ S, d.own c'.1 = v → c' ∉ C → ¬ Und c c'.1)
    (hex : ∃ c ∈ S, d.own c.1 = v ∧ c ∉ C) :
    ∃ c ∈ S, d.own c.1 = v ∧ c ∉ C ∧ d.Ok (S.erase c) v := by
  classical
  obtain ⟨c₀, h1, h2, h3⟩ := hex
  obtain ⟨c, m1, m2⟩ := Finset.exists_max_image (S.filter fun c => d.own c.1 = v ∧ c ∉ C)
    (fun c => c.2 - c.1) ⟨c₀, by simp [h1, h2, h3]⟩
  simp only [Finset.mem_filter] at m1 m2
  refine ⟨c, m1.1, m1.2.1, m1.2.2, hS.erase fun c' hc' e' hne hu => ?_⟩
  by_cases hcC : c' ∈ C
  · exact hC c' hcC e' c m1.1 m1.2.1 m1.2.2 hu
  · have a := m2 c' ⟨hc', e', hcC⟩
    have b := hS.pos c' hc' c m1.1 e' m1.2.1
    have k := (hS.chord c m1.1 m1.2.1).1
    simp only [Link, Und] at *
    omega

/-- An essential curve has an essential descendant at every later stage. -/
theorem ess_up (P : Picture G x A d) (hC : d.Ok C v) {z : ℕ} (hz : z % 4 ≠ 0)
    (hs : d.cls v C z ≠ none) :
    ∀ (n : ℕ) (D : Finset (ℕ × ℕ)), (D \ C).card ≤ n → C ⊆ D → d.Ok D v →
      ∃ z', z' % 4 ≠ 0 ∧ d.Same C v z z' ∧ d.cls v D z' ≠ none := by
  intro n
  induction n with
  | zero =>
    intro D hn hCD hD
    have : D = C := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1
      (Nat.le_zero.1 hn))).antisymm hCD
    subst this
    exact ⟨z, hz, Drawing.Same.refl z, hs⟩
  | succ n ih =>
    intro D hn hCD hD
    by_cases hex : ∃ c ∈ D, d.own c.1 = v ∧ c ∉ C
    · obtain ⟨c, h1, h2, h3, h4⟩ := exists_undo (C := C) hD (fun c hc e c' hc' e' hn' hu =>
        hC.clear c hc c'.1 e (hD.chord c' hc' e').2.1 hu (fun c₁ h₁ e₁ => by
          have := hD.ends c' hc' c₁ (hCD h₁) e' (e₁.trans e') (fun k => hn' (k ▸ h₁))
          exact ⟨this.1, this.2.1⟩)) hex
      have hCD' : C ⊆ D.erase c := fun c' h' =>
        Finset.mem_erase.2 ⟨fun k => h3 (k ▸ h'), hCD h'⟩
      have hcard : (D.erase c \ C).card ≤ n := by
        have hlt : (D.erase c \ C).card < (D \ C).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset
            (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl)]
          exact ⟨c, by simp [h1, h3], by simp⟩
        omega
      obtain ⟨z₁, k1, k2, k3⟩ := ih _ hcard hCD' h4
      have hD' : d.Ok (insert c (D.erase c)) v := by rwa [Finset.insert_erase h1]
      obtain ⟨z₂, m1, m2, m3⟩ := ess_insert P (Finset.notMem_erase c D) h4 hD' k1 k3
      rw [Finset.insert_erase h1] at m3
      exact ⟨z₂, m1, k2.trans (m2.mono hCD'), m3⟩
    · push Not at hex
      refine ⟨z, hz, Drawing.Same.refl z, ?_⟩
      rwa [← cls_chords P hC hD (fun c e => ⟨fun h => hCD h, fun h => hex c h e⟩) hz]

/-- The innermost piece keeps its class through all further cuts. -/
theorem core_cls (P : Picture G x A d) {J ce cb : ℕ × ℕ} {s₀ t₀ : ℕ}
    (N : Nest G d D J E M B ce cb s₀ t₀) (hC : d.Ok C E) (hce : ce ∈ C)
    (hs4 : s₀ % 4 ≠ 0)
    (hout : ∀ c ∈ C, d.own c.1 = E → ∀ c' ∈ D, d.own c'.1 = E → c' ∉ C → ¬ Und c c'.1)
    (hz : ∀ z, z % 4 ≠ 0 → d.Ins ce z → d.cls E D z ≠ none →
      ∀ c', Inn d D E ce c' → d.Ins c' z) :
    ∀ (n : ℕ) (S : Finset (ℕ × ℕ)), (S \ C).card ≤ n → C ⊆ S → S ⊆ D → d.Ok S E →
      d.cls E S s₀ = d.cls E C s₀ := by
  intro n
  induction n with
  | zero =>
    intro S hn hCS _ _
    have : S = C := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1
      (Nat.le_zero.1 hn))).antisymm hCS
    rw [this]
  | succ n ih =>
    intro S hn hCS hSD hS
    by_cases hex : ∃ c ∈ S, d.own c.1 = E ∧ c ∉ C
    swap
    · push Not at hex
      exact cls_chords P hS hC (fun c e => ⟨fun h => hex c h e, fun h => hCS h⟩) hs4
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_undo (C := C) hS
      (fun c hc e c' hc' e' hn' => hout c hc e c' (hSD hc') e' hn') hex
    have hCS' : C ⊆ S.erase c := fun c' h' =>
      Finset.mem_erase.2 ⟨fun k => h3 (k ▸ h'), hCS h'⟩
    have hcard : (S.erase c \ C).card ≤ n := by
      have hlt : (S.erase c \ C).card < (S \ C).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl)]
        exact ⟨c, by simp [h1, h3], by simp⟩
      omega
    rw [← ih _ hcard hCS' ((Finset.erase_subset _ _).trans hSD) h4]
    have hcS : c ∉ S.erase c := Finset.notMem_erase c S
    have hS' : d.Ok (insert c (S.erase c)) E := by rwa [Finset.insert_erase h1]
    have eS : insert c (S.erase c) = S := Finset.insert_erase h1
    by_cases hsame : d.Same (S.erase c) E s₀ (d.pl c.1)
    swap
    · have := cls_insert_away P hcS h4 hS' h2 hs4 hsame
      rwa [eS] at this
    obtain ⟨z', k1, k2, k3⟩ := exists_side P hcS hS' h2 s₀
    have ece := N.ceD.2
    have hceS : ce ∈ S.erase c := hCS' hce
    have ince : d.Ins ce s₀ := N.s0 ce ⟨N.ceD.1, ece, Or.inl rfl⟩
    have hinn : Inn d D E ce c :=
      ⟨hSD h1, h2, fun k => h3 (k ▸ hce), (hsame ce hceS ece).1 ince⟩
    have inc : d.Ins c s₀ := N.s0 c ⟨hinn.1, h2, Or.inr hinn.2.2.2⟩
    have hnull : d.cls E (insert c (S.erase c)) z' = none := by
      by_contra hess
      obtain ⟨z'', m1, m2, m3⟩ := ess_up P hS' k1 hess _ D le_rfl (by rwa [eS])
        (N.inv.ok E)
      have a : d.Ins ce z' := (k2 ce hceS ece).2 ((hsame ce hceS ece).1 ince)
      have b := (m2 ce (Finset.mem_insert_of_mem hceS) ece).1 a
      have e := hz z'' m1 b m3 c hinn
      exact (k3.1 inc) ((m2 c (Finset.mem_insert_self _ _) h2).2 e)
    have := P.cut E _ c z' s₀ hcS h2 h4 hS' k1 hs4 k2 hsame (by tauto) hnull
    rwa [eS] at this

omit [Group Λ] in
theorem mem_inside_of_und (h : Apart d D M v) {a : ℕ × ℕ}
    (ha : a ∈ D) (haM : d.own a.1 = M) {c : ℕ × ℕ} (hc : c ∈ D)
    (e : d.own c.1 = v) (hu : Und a c.1) : c ∈ inside D a := by
  have k := h.pos a ha c hc haM e
  rw [mem_inside]
  refine ⟨hc, ?_⟩
  simp only [Link, Und] at *; omega

/-- **Two nested intervals.** Take the cuts inside `J`, and among them those inside `a`. If a curve of
`M` after the cuts in `a` is far from `M` and from a curve of `M` after the cuts in `J`, then
after the cuts in `J` there is a disjoint essential pair. -/
theorem pair_of_far (P : Picture G x A d) (hD : Inv G d D) {J a : ℕ × ℕ} (hJ : J ∈ D)
    (hJM : d.own J.1 = M) (hin : ∀ c ∈ D, J.1 ≤ c.1 ∧ c.2 ≤ J.2) (ha : a ∈ D)
    (haM : d.own a.1 = M) (hME : G.Adj M E) (hMB : G.Adj M B) (hEA : E ∈ A) (hBA : B ∈ A)
    (hEB : E ≠ B) {z₁ z₂ : ℕ} (h₁ : z₁ % 4 ≠ 0) (h₂ : z₂ % 4 ≠ 0) {k₁ k₂ : V}
    (e₁ : d.cls M (inside D a) z₁ = some k₁) (e₂ : d.cls M D z₂ = some k₂)
    (f₁ : Far G M k₁) (f₂ : Far G k₁ k₂) : Pair d D E B := by
  by_contra nd
  have hC := hD.inside a
  have hCD : inside D a ⊆ D := inside_sub
  have haC : a ∈ inside D a := by rw [mem_inside]; exact ⟨ha, le_rfl, le_rfl⟩
  have hinC : ∀ c ∈ inside D a, a.1 ≤ c.1 ∧ c.2 ≤ a.2 := fun c hc => (mem_inside.1 hc).2
  have hMh := (hD.ok M).chord a ha haM
  have hMA : M ∈ A := by rw [← haM]; exact P.own_mem _ hMh.2.1.1
  have hMx : M ≠ x := by rw [← haM]; exact P.guide_free _ hMh.2.1.1
  -- a neighbor of `M` is not the guide, because `M` meets the guide
  have nx : ∀ L, G.Adj M L → L ≠ x := by
    rintro L hL rfl
    exact P.guide_adj _ hMh.2.1.1 (by rw [haM]; exact hL.symm)
  -- both neighbors have been cut inside `a`
  have start : ∀ L, G.Adj M L → L ∈ A → ∃ c, Inner d (inside D a) L c := by
    intro L hL hLA
    by_cases hex : ∃ c ∈ inside D a, d.own c.1 = L
    · obtain ⟨c, hc, e⟩ := hex
      obtain ⟨c', h, -⟩ := exists_inner P (hC.ok L) _ c hc e le_rfl
      exact ⟨c', h⟩
    · push Not at hex
      exfalso
      refine f₁ L (Or.inr hL.symm) ?_
      exact P.disjoint L hLA M hMA _ 1 z₁ L k₁ (nx L hL) hMx hL.ne.symm (hC.ok L) (hC.ok M) (by omega) h₁
        (hC.dj P hL.symm _ _) (P.whole L hLA _ 1 hex) e₁
  obtain ⟨ce, hce⟩ := start E hME hEA
  obtain ⟨cb, hcb⟩ := start B hMB hBA
  have okE := hD.ok E
  have okB := hD.ok B
  have uni := fun s t s' t' hs hs' is is' it it' => crossing_unique P hC haC haM hinC hME hMB hEB
    hce hcb h₁ e₁ f₁ (s := s) (t := t) (s' := s') (t' := t') hs hs' is is' it it'
  -- the crossing `Z`
  have hceD : ce ∈ D ∧ d.own ce.1 = E := ⟨hCD hce.1, hce.2.1⟩
  have hcbD : cb ∈ D ∧ d.own cb.1 = B := ⟨hCD hcb.1, hcb.2.1⟩
  have cross : ∀ c k, Fam d D E ce c → Fam d D B cb k → ∃ s t, d.Cr E B s t ∧ d.Ins c s ∧
      d.Ins k t ∧ d.Ins ce s ∧ d.Ins cb t := by
    intro c k hc hk
    obtain ⟨c', a1, a2, -⟩ := exists_inner P okE _ c hc.1 hc.2.1 le_rfl
    obtain ⟨k', b1, b2, -⟩ := exists_inner P okB _ k hk.1 hk.2.1 le_rfl
    obtain ⟨s, t, m1, m2, m3⟩ := crossing_in P hD hJ hJM hin hME hMB hEB nd a1 b1
    exact ⟨s, t, m1, a2 s m2, b2 t m3, hc.ins okE hceD (a2 s m2), hk.ins okB hcbD (b2 t m3)⟩
  have fe : Fam d D E ce ce := ⟨hceD.1, hceD.2, Or.inl rfl⟩
  have fb : Fam d D B cb cb := ⟨hcbD.1, hcbD.2, Or.inl rfl⟩
  obtain ⟨s₀, t₀, hcr, -, -, is₀, it₀⟩ := cross ce cb fe fb
  have mod := P.cr_mod _ _ _ _ hcr
  have N : Nest G d D J E M B ce cb s₀ t₀ :=
    { inv := hD, mem := hJ, own := hJM, bd := hin, hME := hME, hMB := hMB, hEB := hEB, nd := nd
      ceD := hceD, cbD := hcbD
      uniq := fun s t h h1 h2 => uni s t s₀ t₀ h hcr h1 is₀ h2 it₀
      cr := hcr
      s0 := fun c hc => by
        obtain ⟨s, t, m1, m2, -, m4, m5⟩ := cross c cb hc fb
        rwa [(uni s t s₀ t₀ m1 hcr m4 is₀ m5 it₀).1] at m2
      t0 := fun k hk => by
        obtain ⟨s, t, m1, -, m3, m4, m5⟩ := cross ce k fe hk
        rwa [(uni s t s₀ t₀ m1 hcr m4 is₀ m5 it₀).2] at m3 }
  -- the matching at the start
  have start' : ∀ L c c', G.Adj M L → Inner d (inside D a) L c → c' ∈ inside D a →
      Matched d D L c' c := by
    intro L c c' hL hc hc' k hk
    have k0 := (hD.ok L).chord k hk.1 hk.2.1
    have hin' := hinC c' hc'
    have hnot : k ∉ inside D a := fun m => hc.2.2 k m hk.2.1 hk.2.2.1 hk.2.2.2
    have key : ¬ Und a k.1 := fun m => hnot (mem_inside_of_und (hD.apart M L hL)
      ha haM hk.1 hk.2.1 m)
    have pos := (hD.apart M L hL).pos a ha k hk.1 haM hk.2.1
    simp only [Link, Und] at *
    omega
  -- a leaf of one neighbor has the same class after all cuts, which is too close to both
  have fin : ∀ {E B ce cb s₀ t₀}, E ∈ A → G.Adj M E → Inner d (inside D a) E ce →
      Inner d (inside D a) B cb → (N : Nest G d D J E M B ce cb s₀ t₀) → s₀ % 4 ≠ 0 →
      num d D E ce ≤ num d D B cb → False := by
    intro E B ce cb s₀ t₀ hEA hME hce hcb N hs hle
    have okC := hC.ok E
    have chain := chain_null P N _ ce cb le_rfl ⟨N.ceD.1, N.ceD.2, Or.inl rfl⟩
      ⟨N.cbD.1, N.cbD.2, Or.inl rfl⟩ hle (start' B cb ce N.hMB hcb hce.1)
    have hout : ∀ c ∈ inside D a, d.own c.1 = E → ∀ c' ∈ D, d.own c'.1 = E →
        c' ∉ inside D a → ¬ Und c c'.1 := fun c hc _ c' hc' e' hn hu =>
      hn (mem_inside_of_und (hD.apart M E hME) ha haM hc' e'
        (und_of_inside (hinC c hc) hu))
    have hcls := core_cls P N okC hce.1 hs hout chain _ D le_rfl hCD le_rfl (hD.ok E)
    have hins : d.Ins ce s₀ := N.s0 ce ⟨N.ceD.1, N.ceD.2, Or.inl rfl⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (inner_ess P okC hce hs hins)
    refine f₂ y ?_ ?_
    · exact P.disjoint E hEA M hMA _ s₀ z₁ y k₁ (nx E hME) hMx hME.ne.symm okC (hC.ok M) hs h₁ (hC.dj P hME.symm _ _)
        hy e₁
    · exact P.disjoint E hEA M hMA _ s₀ z₂ y k₂ (nx E hME) hMx hME.ne.symm (hD.ok E) (hD.ok M) hs h₂
        (hD.dj P hME.symm _ _) (hcls.trans hy) e₂
  rcases le_total (num d D E ce) (num d D B cb) with h | h
  · exact fin hEA hME hce hcb N (by omega) h
  · exact fin hBA hMB hcb hce (N.symm P) (by omega) h

/-! ### Distances -/

omit [Group Λ] in
theorem Near.dist_le {a b : V} (h : Near G a b) : G.dist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le

theorem far_of_dist (hG : G.Connected) {a b : V} (h : 3 ≤ G.dist a b) : Far G a b := by
  intro y h1 h2
  have := hG.dist_triangle (u := a) (v := y) (w := b)
  have := h1.symm.dist_le
  have := h2.dist_le
  omega

theorem ess_exists (P : Picture G x A d) (hv : v ∈ A) (h : d.Ok D v) :
    ∃ z a, z % 4 ≠ 0 ∧ d.cls v D z = some a := by
  have h0 : d.Ok ∅ v := (Inv.empty (G := G)).ok v
  obtain ⟨z, h1, -, h2⟩ := ess_up P h0 (z := 1) (by omega)
    (by rw [P.whole v hv ∅ 1 (by simp)]; simp) _ D le_rfl (Finset.empty_subset _) h
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h2
  exact ⟨z, a, h1, ha⟩

/-- On the way to a distant curve there is a stage with a leaf at distance three or four. -/
theorem exists_mid (P : Picture G x A d) (hG : G.Connected) (hM : M ∈ A) (hD : d.Ok D M)
    {z : ℕ} (hz : z % 4 ≠ 0) {m : V} (hm : d.cls M D z = some m) (h4 : 4 ≤ G.dist M m) :
    ∃ S ⊆ D, d.Ok S M ∧ ∃ a, Inner d S M a ∧ ∃ z k, z % 4 ≠ 0 ∧ d.Ins a z ∧
      d.cls M S z = some k ∧ 3 ≤ G.dist M k ∧ G.dist M k ≤ 4 := by
  classical
  let Q : Finset (ℕ × ℕ) → Prop := fun S => d.Ok S M ∧ ∃ z m, z % 4 ≠ 0 ∧
    d.cls M S z = some m ∧ 4 ≤ G.dist M m
  obtain ⟨S, h1, h2⟩ := Finset.exists_min_image (D.powerset.filter Q) Finset.card
    ⟨D, by simp only [Finset.mem_filter, Finset.mem_powerset]
           exact ⟨Finset.Subset.refl _, hD, z, m, hz, hm, h4⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  obtain ⟨hSD, hS, z₁, m₁, k1, k2, k3⟩ := h1
  have hex : ∃ c ∈ S, d.own c.1 = M ∧ c ∉ (∅ : Finset (ℕ × ℕ)) := by
    by_contra hcon
    push Not at hcon
    have := P.whole M hM S z₁ (fun c hc e => by simpa using hcon c hc e)
    rw [k2] at this
    obtain rfl := Option.some.inj this
    simp at k3
  obtain ⟨c, c1, c2, -, c4⟩ := exists_undo (C := ∅) hS (by simp) hex
  obtain ⟨z₀, m₀, n1, n2⟩ := ess_exists P hM c4
  have hm₀ : G.dist M m₀ ≤ 3 := by
    by_contra hcon
    have := h2 (S.erase c) ⟨(Finset.erase_subset _ _).trans hSD, c4, z₀, m₀, n1, n2, by omega⟩
    have := Finset.card_erase_lt_of_mem c1
    omega
  obtain ⟨a, ha, -⟩ := exists_inner P hS _ c c1 c2 le_rfl
  obtain ⟨z', p1, p2⟩ := exists_ins P hS ha.1 ha.2.1
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (inner_ess P hS ha p1 p2)
  refine ⟨S, hSD, hS, a, ha, z', k, p1, p2, hk, ?_, ?_⟩
  · have := (P.system M S z₁ z' m₁ k hS k1 p1 k2 hk).symm.dist_le
    have := hG.dist_triangle (u := M) (v := k) (w := m₁)
    omega
  · have hS' : d.Ok (insert c (S.erase c)) M := by rwa [Finset.insert_erase c1]
    have := (P.parent M (S.erase c) c z₀ z' m₀ k c2 c4 hS' n1 p1 n2
      (by rwa [Finset.insert_erase c1])).dist_le
    have := hG.dist_triangle (u := M) (v := m₀) (w := k)
    omega

/-- A leaf keeps its class when cuts away from it are left out. -/
theorem leaf_sub (P : Picture G x A d) (hS : d.Ok S v) (hC : d.Ok C v) {a : ℕ × ℕ}
    (hSa : Inner d S v a) (hCa : Inner d C v a) {z : ℕ} (hz : z % 4 ≠ 0) (hi : d.Ins a z) :
    d.cls v S z = d.cls v C z :=
  P.congr v S C z z hS hC hz hz
    (fun c => (cap_inner P hS hSa hi c).trans (cap_inner P hC hCa hi c).symm)
    (fun _ _ => Iff.rfl)

/-- If an essential curve of `M` is at distance at least ten from `M`, then `E` and `B` have
an essential disjoint pair at the same stage. -/
theorem pair_of_moved (P : Picture G x A d) (hG : G.Connected) (hT : Hist d T)
    (hM : M ∈ A) (hE : E ∈ A) (hB : B ∈ A) (hME : G.Adj M E) (hMB : G.Adj M B) (hEB : E ≠ B)
    {z : ℕ} (hz : z % 4 ≠ 0) {m : V} (hm : d.cls M T z = some m) (h10 : 10 ≤ G.dist M m) :
    Pair d T E B := by
  have iT := hT.inv P
  have hex : ∃ c ∈ T, d.own c.1 = M := by
    by_contra hcon
    push Not at hcon
    have := P.whole M hM T z hcon
    rw [hm] at this
    obtain rfl := Option.some.inj this
    simp at h10
  obtain ⟨c, c1, c2⟩ := hex
  obtain ⟨J, hJ, -⟩ := exists_inner P (iT.ok M) _ c c1 c2 le_rfl
  obtain ⟨z₂, p1, p2⟩ := exists_ins P (iT.ok M) hJ.1 hJ.2.1
  obtain ⟨k₂, hk₂⟩ := Option.ne_none_iff_exists'.1 (inner_ess P (iT.ok M) hJ p1 p2)
  have d₂ : 9 ≤ G.dist M k₂ := by
    have := (P.system M T z z₂ m k₂ (iT.ok M) hz p1 hm hk₂).symm.dist_le
    have := hG.dist_triangle (u := M) (v := k₂) (w := m)
    omega
  have iD := iT.inside J
  have hJD : J ∈ inside T J := by rw [mem_inside]; exact ⟨hJ.1, le_rfl, le_rfl⟩
  have hJ' : Inner d (inside T J) M J := ⟨hJD, hJ.2.1, fun c' h' => hJ.2.2 c' (inside_sub h')⟩
  have hk₂' : d.cls M (inside T J) z₂ = some k₂ := by
    rw [← leaf_sub P (iT.ok M) (iD.ok M) hJ hJ' p1 p2]; exact hk₂
  obtain ⟨S, hSD, hS, a, ha, z₁, k₁, q1, q2, q3, q4, q5⟩ :=
    exists_mid P hG hM (iD.ok M) p1 hk₂' (by omega)
  have haD := hSD ha.1
  have iC := iD.inside a
  have haC : a ∈ inside (inside T J) a := by rw [mem_inside]; exact ⟨haD, le_rfl, le_rfl⟩
  have ha' : Inner d (inside (inside T J) a) M a := by
    refine ⟨haC, ha.2.1, fun c' h' e' hne => ?_⟩
    -- the chord `c'` lies under `a`, so it was cut before `a`
    have m := mem_inside.1 h'
    have okD := iD.ok M
    have ch := okD.chord c' m.1 e'
    have en := okD.ends c' m.1 a haD e' ha.2.1 hne
    have hu : Und a c'.1 := by
      have := m.2; have := ch.1; simp only [Und]; omega
    have hns := hS.clear a ha.1 c'.1 ha.2.1 ch.2.1 hu
    unfold Drawing.Surv at hns
    simp only [not_forall] at hns
    obtain ⟨b, hb, eb, hends⟩ := hns
    have hbc : b = c' := by
      by_contra hne'
      have := okD.ends c' m.1 b (hSD hb) e' (eb.trans e') (Ne.symm hne')
      tauto
    subst hbc
    exact ha.2.2 b hb e' hne
  have hk₁ : d.cls M (inside (inside T J) a) z₁ = some k₁ := by
    rw [← leaf_sub P hS (iC.ok M) ha ha' q1 q2]; exact q3
  have d₁₂ : 3 ≤ G.dist k₁ k₂ := by
    have := hG.dist_triangle (u := M) (v := k₁) (w := k₂)
    omega
  have pair := pair_of_far P iD hJD hJ.2.1 (fun c hc => (mem_inside.1 hc).2) haD ha.2.1 hME hMB
    hE hB hEB q1 p1 hk₁ hk₂' (far_of_dist hG q4) (far_of_dist hG d₁₂)
  have := pair.persist P hEB iT iD inside_sub T hT le_rfl
  rwa [Finset.union_eq_right.2 inside_sub] at this

/-! ### The process for a finite family -/

/-- The process can be run until no curve meets the guide. -/
theorem exists_run (P : Picture G x A d) : ∀ (n : ℕ) (C : Finset (ℕ × ℕ)), Hist d C →
    d.N * d.N ≤ C.card + n → ∃ (m : ℕ) (T : ℕ → Finset (ℕ × ℕ)), T 0 = C ∧
      (∀ t < m, ∃ c, MinRet d (T t) c ∧ T (t + 1) = insert c (T t)) ∧
      ∀ u < d.N, ¬ d.Surv (T m) u := by
  have bound : ∀ C, Hist d C → C.card ≤ d.N * d.N := by
    intro C hC
    have : C ⊆ Finset.range d.N ×ˢ Finset.range d.N := by
      intro c hc
      have := ((hC.inv P).ok _).chord c hc rfl
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨this.2.1.1, this.2.2.1.1⟩
    simpa using Finset.card_le_card this
  intro n
  induction n with
  | zero =>
    intro C hC hn
    refine ⟨0, fun _ => C, rfl, by simp, fun u hu hs => ?_⟩
    obtain ⟨v, p, q, hr⟩ := exists_ret P (hC.inv P) hu hs
    obtain ⟨c, hc⟩ := exists_minRet hr
    have := bound _ (hC.cut hc)
    rw [Finset.card_insert_of_notMem hc.not_mem] at this
    omega
  | succ n ih =>
    intro C hC hn
    by_cases hex : ∃ u < d.N, d.Surv C u
    · obtain ⟨u, hu, hs⟩ := hex
      obtain ⟨v, p, q, hr⟩ := exists_ret P (hC.inv P) hu hs
      obtain ⟨c, hc⟩ := exists_minRet hr
      obtain ⟨m, T, h1, h2, h3⟩ := ih _ (hC.cut hc)
        (by rw [Finset.card_insert_of_notMem hc.not_mem]; omega)
      refine ⟨m + 1, fun t => Nat.casesOn t C T, rfl, ?_, h3⟩
      intro t ht
      rcases t with _ | t
      · exact ⟨c, hc, h1⟩
      · exact h2 t (by omega)
    · push Not at hex
      exact ⟨0, fun _ => C, rfl, by simp, hex⟩

/-- One run of the process, with a choice of an essential curve for every vertex at every
stage. -/
theorem exists_choice (P : Picture G x A d) (hxA : x ∈ A) :
    ∃ (m : ℕ) (T : ℕ → Finset (ℕ × ℕ)) (F : ℕ → V → V),
      (∀ t ≤ m, Hist d (T t)) ∧ (∀ v ∈ A, F 0 v = v) ∧
      (∀ t ≤ m, F t x = x) ∧
      (∀ t ≤ m, ∀ v ∈ A, ∃ z, z % 4 ≠ 0 ∧ d.cls v (T t) z = some (F t v)) ∧
      (∀ t < m, ∀ v ∈ A, Near G (F t v) (F (t + 1) v)) ∧
      ∀ v ∈ A, Near G x (F m v) := by
  classical
  obtain ⟨m, T, h0, h1, h2⟩ := exists_run P (d.N * d.N) ∅ Hist.nil (by omega)
  have hist : ∀ t ≤ m, Hist d (T t) := by
    intro t
    induction t with
    | zero => intro _; rw [h0]; exact Hist.nil
    | succ t ih =>
      intro ht
      obtain ⟨c, hc, e⟩ := h1 t (by omega)
      rw [e]; exact (ih (by omega)).cut hc
  let F : ℕ → V → V := fun t v =>
    if h : ∃ a z, z % 4 ≠ 0 ∧ d.cls v (T t) z = some a then h.choose else v
  have hF : ∀ t ≤ m, ∀ v ∈ A, ∃ z, z % 4 ≠ 0 ∧ d.cls v (T t) z = some (F t v) := by
    intro t ht v hv
    obtain ⟨z, a, k1, k2⟩ := ess_exists P hv (((hist t ht).inv P).ok v)
    have h : ∃ a z, z % 4 ≠ 0 ∧ d.cls v (T t) z = some a := ⟨a, z, k1, k2⟩
    simp only [F, dite_eq_left h]
    exact h.choose_spec
  refine ⟨m, T, F, hist, ?_, ?_, hF, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, -, k⟩ := hF 0 (Nat.zero_le _) v hv
    rw [h0, P.whole v hv ∅ z (by simp)] at k
    exact (Option.some.inj k).symm
  · intro t ht
    obtain ⟨z, -, k⟩ := hF t ht x hxA
    rw [P.whole x hxA (T t) z (fun c hc e => P.guide_free c.1
      ((((hist t ht).inv P).ok x).chord c hc e).2.1.1 e)] at k
    exact (Option.some.inj k).symm
  · intro t ht v hv
    obtain ⟨c, hc, e⟩ := h1 t ht
    obtain ⟨z, a1, a2⟩ := hF t ht.le v hv
    obtain ⟨z', b1, b2⟩ := hF (t + 1) ht v hv
    have ok := ((hist t ht.le).inv P).ok v
    have ok' := ((hist (t + 1) ht).inv P).ok v
    rw [e] at b2 ok'
    by_cases o : d.own c.1 = v
    · exact P.parent v (T t) c z z' _ _ o ok ok' a1 b1 a2 b2
    · rw [cls_insert_other P ok o b1] at b2
      exact P.system v (T t) z z' _ _ ok a1 b1 a2 b2
  · intro v hv
    obtain ⟨z, a1, a2⟩ := hF m le_rfl v hv
    exact P.off v hv (T m) z _ (((hist m le_rfl).inv P).ok v) a1
      (fun u hu hs => (h2 u hu.1 hs).elim) a2

theorem Near.reachable {a b : V} (h : Near G a b) : G.Reachable a b := by
  rcases h with rfl | h
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable

/-- **The four-edge rule and the surgery process.** A drawing of a finite family gives a run
of the surgery process with all properties used for the filling. -/
theorem surgery_of_picture (P : Picture G x A d) (hG : G.Connected) (hxA : x ∈ A) :
    ∃ N F, Surgery G x A N F := by
  obtain ⟨m, T, F, h1, h2, h3, h4, h5, h6⟩ := exists_choice P hxA
  have near : ∀ t ≤ m, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → Near G (F t u) (F t v) := by
    intro t ht u hu v hv huv
    obtain ⟨z, a1, a2⟩ := h4 t ht u hu
    obtain ⟨z', b1, b2⟩ := h4 t ht v hv
    have i := (h1 t ht).inv P
    have off : ∀ v ∈ A, G.Adj x v → Near G x (F t v) := by
      intro v hv hxv
      obtain ⟨z, a1, a2⟩ := h4 t ht v hv
      exact P.off v hv (T t) z _ (i.ok v) a1
        (fun u hu _ => (P.guide_adj u hu.1 (by rw [hu.2]; exact hxv)).elim) a2
    by_cases hux : u = x
    · subst hux; rw [h3 t ht]; exact off v hv huv
    by_cases hvx : v = x
    · subst hvx; rw [h3 t ht]; exact (off u hu huv.symm).symm
    exact P.disjoint u hu v hv (T t) z z' _ _ hux hvx huv.ne (i.ok u) (i.ok v) a1 b1
      (i.dj P huv _ _) a2 b2
  refine ⟨m, F, ⟨h2, h3, ?_, ?_, fun v hv => (h6 v hv).dist_le, ?_⟩⟩
  · intro t ht v hv
    have := (h5 t ht v hv).dist_le
    omega
  · intro t ht u hu v hv huv
    exact (near t ht u hu v hv huv).dist_le
  · intro t ht R hR E hE M hM B hB Q hQ hRE hEM hMB hBQ h4' h10
    have hEB : E ≠ B := by
      rintro rfl
      have := hG.dist_triangle (u := R) (v := E) (w := Q)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hRE, SimpleGraph.dist_eq_one_iff_adj.2 hBQ] at this
      omega
    have i := (h1 t ht).inv P
    obtain ⟨z, a1, a2⟩ := h4 t ht M hM
    obtain ⟨z₁, z₂, k1, k2, k3, k4, k5⟩ :=
      pair_of_moved P hG (h1 t ht) hM hE hB hEM.symm hMB hEB a1 a2 h10
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 k3
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 k4
    -- `E` and `B` are not the guide, because their neighbor `M` meets it
    have hMhit : ∃ u < d.N, d.own u = M := by
      by_contra hcon
      push Not at hcon
      have := P.whole M hM (T t) z (fun c hc e => hcon c.1 ((i.ok M).chord c hc e).2.1.1 e)
      rw [a2] at this
      rw [Option.some.inj this] at h10
      simp at h10
    obtain ⟨u, hu, huM⟩ := hMhit
    have nx : ∀ L, G.Adj L M → L ≠ x := by
      rintro L hL rfl
      exact P.guide_adj u hu (by rw [huM]; exact hL)
    have hEx := nx E hEM
    have hBx := nx B hMB.symm
    have n2 := (P.disjoint E hE B hB (T t) z₁ z₂ _ _ hEx hBx hEB (i.ok E) (i.ok B) k1 k2 k5 he
      hb).dist_le
    have side : ∀ L ∈ A, ∀ K ∈ A, G.Adj L K → K ≠ x → ∀ z₃ e, z₃ % 4 ≠ 0 →
        d.cls K (T t) z₃ = some e → G.dist (F t L) e ≤ 1 := by
      intro L hL K hK hLK hKx z₃ e m1 m2
      obtain ⟨y, c1, c2⟩ := h4 t ht L hL
      by_cases hLx : L = x
      · subst hLx
        rw [h3 t ht]
        exact (P.off K hK (T t) z₃ e (i.ok K) m1
          (fun u hu _ => (P.guide_adj u hu.1 (by rw [hu.2]; exact hLK)).elim) m2).dist_le
      · exact (P.disjoint L hL K hK (T t) y z₃ _ _ hLx hKx hLK.ne (i.ok L) (i.ok K) c1 m1
          (i.dj P hLK _ _) c2 m2).dist_le
    have n1 := side R hR E hE hRE hEx z₁ e k1 he
    have n3 := side Q hQ B hB hBQ.symm hBx z₂ b k2 hb
    rw [SimpleGraph.dist_comm] at n3
    have t1 := hG.dist_triangle (u := F t R) (v := e) (w := F t Q)
    have t2 := hG.dist_triangle (u := e) (v := b) (w := F t Q)
    omega

universe w

/-- Every finite family of vertices, with every guide in it, has a drawing. -/
def HasPictures (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V), ∀ x ∈ A, ∃ (Λ : Type w) (_ : Group Λ) (d : Drawing V Λ), Picture G x A d

theorem connected_of_pictures [Nonempty V] (h : HasPictures.{w} G) : G.Connected := by
  classical
  refine ⟨fun v x => ?_⟩
  obtain ⟨Λ, _, d, P⟩ := h {x, v} x (by simp)
  obtain ⟨m, T, F, h1, h2, h3, h4, h5, h6⟩ := exists_choice P (by simp)
  have hv : v ∈ ({x, v} : Finset V) := by simp
  have key : ∀ t ≤ m, G.Reachable v (F t v) := by
    intro t
    induction t with
    | zero => intro _; rw [h2 v hv]
    | succ t ih => intro ht; exact (ih (by omega)).trans (h5 t ht v hv).reachable
  exact (key m le_rfl).trans (h6 v hv).reachable.symm

theorem hasSurgery_of_pictures [Nonempty V] (h : HasPictures.{w} G) : HasSurgery G := by
  have hG := connected_of_pictures h
  refine ⟨hG, fun A x hx => ?_⟩
  obtain ⟨Λ, _, d, P⟩ := h A x hx
  exact surgery_of_picture P hG hx

/-- **Main theorem.** A graph whose finite families have drawings has `1540000`-thin
geodesic triangles. -/
theorem thin_of_pictures [Nonempty V] (h : HasPictures.{w} G) : ThinTriangles G 1540000 :=
  thin_of_surgery (hasSurgery_of_pictures h)


end DiskGraphs
