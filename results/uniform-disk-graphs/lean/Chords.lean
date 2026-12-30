/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Bookkeeping for cut systems: which curves there are, and what one more cut does.
-/
import Picture
import Intervals

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {C D T : Finset (ℕ × ℕ)} {v w : V}

/-! ### Bookkeeping -/

theorem Drawing.Same.refl (z : ℕ) : d.Same C v z z := fun _ _ _ => Iff.rfl
theorem Drawing.Same.symm {z z' : ℕ} (h : d.Same C v z z') : d.Same C v z' z :=
  fun c hc e => (h c hc e).symm
theorem Drawing.Same.trans {z z' z'' : ℕ} (h : d.Same C v z z') (h' : d.Same C v z' z'') :
    d.Same C v z z'' := fun c hc e => (h c hc e).trans (h' c hc e)
theorem Drawing.Same.mono {z z' : ℕ} (hCD : C ⊆ D) (h : d.Same D v z z') : d.Same C v z z' :=
  fun c hc e => h c (hCD hc) e
theorem Drawing.Surv.mono {u : ℕ} (hCD : C ⊆ D) (h : d.Surv D u) : d.Surv C u :=
  fun c hc e => h c (hCD hc) e

theorem Drawing.Cap.of_same {z z' : ℕ} {c : ℕ × ℕ} (h : d.Same C v z z') (hc : d.Cap C v z c) :
    d.Cap C v z' c :=
  ⟨hc.1, hc.2.1, fun c' h' e n => (h c' h' e).symm.trans (hc.2.2 c' h' e n)⟩

theorem Drawing.Above.of_same {z z' : ℕ} {c : ℕ × ℕ} (h : d.Same C v z z') (hc : c ∈ C)
    (e : d.own c.1 = v) : d.Above c z ↔ d.Above c z' := by
  unfold Drawing.Above; rw [h c hc e]

theorem Drawing.Dj.of_same {z z' y y' : ℕ} (h : d.Dj C v z w y) (hz : d.Same C v z z')
    (hy : d.Same C w y y') : d.Dj C v z' w y' where
  arcs s t hs h1 h2 := h.arcs s t hs (hz.trans h1) (hy.trans h2)
  left c u hc hu hs h2 := h.left c u (Cap.of_same hz.symm hc) hu hs (hy.trans h2)
  right c u hc hu hs h2 := h.right c u (Cap.of_same hy.symm hc) hu hs (hz.trans h2)
  caps c c' hc hc' hl := by
    rw [← Above.of_same hz hc.1 hc.2.1, ← Above.of_same hy hc'.1 hc'.2.1]
    exact h.caps c c' (Cap.of_same hz.symm hc) (Cap.of_same hy.symm hc') hl

/-- Cuts of `v` never pass over a strand of `w`, nor alternate with cuts of `w`. -/
structure Apart (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v w : V) : Prop where
  pos : ∀ c ∈ C, ∀ c' ∈ C, d.own c.1 = v → d.own c'.1 = w → ¬ Link c c'
  clear : ∀ c ∈ C, ∀ u, d.own c.1 = v → d.Hit w u → Und c u → ¬ d.Surv C u

/-- What holds at every stage of the process. -/
structure Inv (G : SimpleGraph V) (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) : Prop where
  ok : ∀ v, d.Ok C v
  apart : ∀ v w, G.Adj v w → Apart d C v w

theorem Inv.empty : Inv G d ∅ :=
  ⟨fun v => ⟨by simp, by simp, by simp, by simp, by simp⟩, fun v w _ => ⟨by simp, by simp⟩⟩

/-- The chords inside the interval `J`. -/
def inside (C : Finset (ℕ × ℕ)) (J : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  C.filter fun c => J.1 ≤ c.1 ∧ c.2 ≤ J.2

theorem inside_sub {J : ℕ × ℕ} : inside C J ⊆ C := Finset.filter_subset _ _

theorem mem_inside {J c : ℕ × ℕ} : c ∈ inside C J ↔ c ∈ C ∧ J.1 ≤ c.1 ∧ c.2 ≤ J.2 := by
  simp [inside]

theorem Inv.inside (h : Inv G d C) (J : ℕ × ℕ) : Inv G d (inside C J) := by
  have key : ∀ c ∈ DiskGraphs.inside C J, ∀ u, ∀ w, d.Hit w u → Und c u →
      (∀ c' ∈ C, d.own c'.1 = w → ¬ Link c c') → ¬ d.Surv C u →
      ¬ d.Surv (DiskGraphs.inside C J) u := by
    intro c hc u w hu hcu hl hs hs'
    apply hs
    intro c' hc' e
    by_contra hcon
    have ho : d.own c'.1 = w := e.trans hu.2
    have h1 := hl c' hc' ho
    have h2 := (h.ok w).chord c' hc' ho
    rw [mem_inside] at hc
    have hin : c' ∈ DiskGraphs.inside C J := by
      rw [mem_inside]
      refine ⟨hc', ?_⟩
      have h3 := h2.1
      simp only [Link, Und] at h1 hcu
      omega
    have := hs' c' hin e
    omega
  refine ⟨fun v => ⟨?_, ?_, ?_, ?_, ?_⟩, fun v w hvw => ⟨?_, ?_⟩⟩
  · exact fun c hc => (h.ok v).chord c (inside_sub hc)
  · exact fun c hc c' hc' => (h.ok v).ends c (inside_sub hc) c' (inside_sub hc')
  · exact fun c hc c' hc' => (h.ok v).place c (inside_sub hc) c' (inside_sub hc')
  · exact fun c hc c' hc' => (h.ok v).pos c (inside_sub hc) c' (inside_sub hc')
  · intro c hc u e hu hcu
    exact key c hc u v hu hcu (fun c' hc' e' => (h.ok v).pos c (inside_sub hc) c' hc' e e')
      ((h.ok v).clear c (inside_sub hc) u e hu hcu)
  · exact fun c hc c' hc' => (h.apart v w hvw).pos c (inside_sub hc) c' (inside_sub hc')
  · intro c hc u e hu hcu
    exact key c hc u w hu hcu
      (fun c' hc' e' => (h.apart v w hvw).pos c (inside_sub hc) c' hc' e e')
      ((h.apart v w hvw).clear c (inside_sub hc) u e hu hcu)

theorem Drawing.Ok.union (hT : d.Ok T v) (hC : d.Ok C v) (hD : d.Ok D v) (h1 : C ⊆ T) (h2 : D ⊆ T) :
    d.Ok (C ∪ D) v := by
  have h : C ∪ D ⊆ T := Finset.union_subset h1 h2
  refine ⟨fun c hc => hT.chord c (h hc), fun c hc c' hc' => hT.ends c (h hc) c' (h hc'),
    fun c hc c' hc' => hT.place c (h hc) c' (h hc'),
    fun c hc c' hc' => hT.pos c (h hc) c' (h hc'), ?_⟩
  intro c hc u e hu hcu hs
  rcases Finset.mem_union.1 hc with hc | hc
  · exact hC.clear c hc u e hu hcu (Surv.mono Finset.subset_union_left hs)
  · exact hD.clear c hc u e hu hcu (Surv.mono Finset.subset_union_right hs)

/-- Undo a cut whose interval lies in no other. -/
theorem Drawing.Ok.erase (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : ∀ c' ∈ C, d.own c'.1 = v → c' ≠ c → ¬ Und c' c.1) : d.Ok (C.erase c) v := by
  have hs : C.erase c ⊆ C := Finset.erase_subset _ _
  refine ⟨fun c hc => h.chord c (hs hc), fun c hc c' hc' => h.ends c (hs hc) c' (hs hc'),
    fun c hc c' hc' => h.place c (hs hc) c' (hs hc'),
    fun c hc c' hc' => h.pos c (hs hc) c' (hs hc'), ?_⟩
  intro c' hc' u e hu hcu hsu
  have hc'C := hs hc'
  have hne : c' ≠ c := (Finset.mem_erase.1 hc').1
  apply h.clear c' hc'C u e hu hcu
  intro c'' hc'' e''
  by_cases h3 : c'' = c
  · subst h3
    have e3 : d.own c''.1 = v := e''.trans hu.2
    have h4 := h.pos c' hc'C c'' hc'' e e3
    have h5 := hc c' hc'C e hne
    have h6 := h.chord c'' hc'' e3
    simp only [Link, Und] at h4 h5 hcu
    omega
  · exact hsu c'' (Finset.mem_erase.2 ⟨h3, hc''⟩) e''

/-! ### Chords on one curve -/

section Places

variable [Group Λ] {x : V} {A : Finset V}

theorem Picture.chord_pl (P : Picture G x A d) (h : d.Ok C v) {c : ℕ × ℕ} (hc : c ∈ C)
    (e : d.own c.1 = v) :
    d.pl c.1 % 4 = 0 ∧ d.pl c.2 % 4 = 0 ∧ 0 < d.pl c.1 ∧ 0 < d.pl c.2 ∧
      d.pl c.1 ≠ d.pl c.2 := by
  obtain ⟨h1, h2, h3, -⟩ := h.chord c hc e
  refine ⟨(P.pl_mod _ h2.1).1, (P.pl_mod _ h3.1).1, (P.pl_mod _ h2.1).2, (P.pl_mod _ h3.1).2, ?_⟩
  intro h4
  have := P.pl_inj _ _ h2.1 h3.1 (h2.2.trans h3.2.symm) h4
  omega

theorem Picture.chords_ne (P : Picture G x A d) (h : d.Ok C v) {c c' : ℕ × ℕ} (hc : c ∈ C)
    (hc' : c' ∈ C) (e : d.own c.1 = v) (e' : d.own c'.1 = v) (hne : c ≠ c') :
    d.pl c.1 ≠ d.pl c'.1 ∧ d.pl c.1 ≠ d.pl c'.2 ∧ d.pl c.2 ≠ d.pl c'.1 ∧
      d.pl c.2 ≠ d.pl c'.2 := by
  obtain ⟨-, h2, h3, -⟩ := h.chord c hc e
  obtain ⟨-, h2', h3', -⟩ := h.chord c' hc' e'
  obtain ⟨n1, n2, n3, n4⟩ := h.ends c hc c' hc' e e' hne
  exact ⟨fun k => n1 (P.pl_inj _ _ h2.1 h2'.1 (h2.2.trans h2'.2.symm) k),
    fun k => n2 (P.pl_inj _ _ h2.1 h3'.1 (h2.2.trans h3'.2.symm) k),
    fun k => n3 (P.pl_inj _ _ h3.1 h2'.1 (h3.2.trans h2'.2.symm) k),
    fun k => n4 (P.pl_inj _ _ h3.1 h3'.1 (h3.2.trans h3'.2.symm) k)⟩

/-- No other chord of the curve lies on the inner side of `c`. -/
def Inner (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (c : ℕ × ℕ) : Prop :=
  c ∈ C ∧ d.own c.1 = v ∧ ∀ c' ∈ C, d.own c'.1 = v → c' ≠ c → ¬ d.Ins c (d.pl c'.1)

theorem exists_inner (P : Picture G x A d) (h : d.Ok C v) :
    ∀ (n : ℕ) (c₀ : ℕ × ℕ), c₀ ∈ C → d.own c₀.1 = v →
      (d.pl c₀.1 - d.pl c₀.2) + (d.pl c₀.2 - d.pl c₀.1) ≤ n →
      ∃ c, Inner d C v c ∧ (∀ z, d.Ins c z → d.Ins c₀ z) ∧
        (c = c₀ ∨ d.Ins c₀ (d.pl c.1)) := by
  intro n
  induction n with
  | zero =>
    intro c₀ hc e hn
    have := P.chord_pl h hc e
    omega
  | succ n ih =>
    intro c₀ hc e hn
    by_cases hin : ∀ c' ∈ C, d.own c'.1 = v → c' ≠ c₀ → ¬ d.Ins c₀ (d.pl c'.1)
    · exact ⟨c₀, ⟨hc, e, hin⟩, fun z hz => hz, Or.inl rfl⟩
    · push Not at hin
      obtain ⟨c', hc', e', hne, h1⟩ := hin
      have h2 := (h.place c₀ hc c' hc' e e').1 h1
      have h3 := P.chord_pl h hc e
      have h4 := P.chord_pl h hc' e'
      have h5 : ∀ z, d.Ins c' z → d.Ins c₀ z := by
        intro z hz
        simp only [Drawing.Ins] at *
        omega
      obtain ⟨c, hc1, hc2, hc3⟩ := ih c' hc' e' (by
        simp only [Drawing.Ins] at h1 h2
        omega)
      refine ⟨c, hc1, fun z hz => h5 z (hc2 z hz), Or.inr ?_⟩
      rcases hc3 with rfl | hc3
      · exact h1
      · exact h5 _ hc3

/-- A place just inside a chord. -/
theorem exists_ins (P : Picture G x A d) (h : d.Ok C v) {c : ℕ × ℕ} (hc : c ∈ C)
    (e : d.own c.1 = v) : ∃ z, z % 4 ≠ 0 ∧ d.Ins c z := by
  have h3 := P.chord_pl h hc e
  refine ⟨min (d.pl c.1) (d.pl c.2) + 1, by omega, ?_⟩
  simp only [Drawing.Ins]
  omega

theorem cap_inner (P : Picture G x A d) (h : d.Ok C v) {c : ℕ × ℕ} (hc : Inner d C v c)
    {z : ℕ} (hz : d.Ins c z) (c' : ℕ × ℕ) : d.Cap C v z c' ↔ c' = c := by
  obtain ⟨hcC, e, hin⟩ := hc
  constructor
  · intro h1
    by_contra hne
    exact hin c' h1.1 h1.2.1 hne ((h1.2.2 c hcC e (Ne.symm hne)).1 hz)
  · rintro rfl
    refine ⟨hcC, e, fun c'' hc'' e'' hne => ?_⟩
    have h1 := hin c'' hc'' e'' hne
    have h2 := h.place c' hcC c'' hc'' e e''
    have h3 := h.place c'' hc'' c' hcC e'' e
    have h4 := P.chord_pl h hcC e
    have h5 := P.chord_pl h hc'' e''
    have h6 := P.chords_ne h hcC hc'' e e'' (Ne.symm hne)
    simp only [Drawing.Ins] at *
    omega

theorem inner_ess (P : Picture G x A d) (h : d.Ok C v) {c : ℕ × ℕ} (hc : Inner d C v c)
    {z : ℕ} (hz4 : z % 4 ≠ 0) (hz : d.Ins c z) : d.cls v C z ≠ none :=
  P.leaf v C z c h hz4 (cap_inner P h hc hz)

theorem cls_same (P : Picture G x A d) (h : d.Ok C v) {z z' : ℕ} (hz : z % 4 ≠ 0)
    (hz' : z' % 4 ≠ 0) (hs : d.Same C v z z') : d.cls v C z = d.cls v C z' :=
  P.congr v C C z z' h h hz hz'
    (fun _ => ⟨Drawing.Cap.of_same hs, Drawing.Cap.of_same hs.symm⟩)
    (fun c hc => hs c hc.1 hc.2.1)

/-! ### Adding one chord -/

omit [Group Λ] in
theorem Drawing.Ok.of_insert_other {c : ℕ × ℕ} (e : d.own c.1 ≠ v) (h : d.Ok C v) :
    d.Ok (insert c C) v := by
  have key : ∀ c' ∈ insert c C, d.own c'.1 = v → c' ∈ C := by
    intro c' hc' e'
    rcases Finset.mem_insert.1 hc' with rfl | h'
    · exact absurd e' e
    · exact h'
  refine ⟨fun c hc e => h.chord c (key c hc e) e,
    fun c hc c' hc' e e' => h.ends c (key c hc e) c' (key c' hc' e') e e',
    fun c hc c' hc' e e' => h.place c (key c hc e) c' (key c' hc' e') e e',
    fun c hc c' hc' e e' => h.pos c (key c hc e) c' (key c' hc' e') e e', ?_⟩
  intro c' hc' u e' hu hcu hs
  exact h.clear c' (key c' hc' e') u e' hu hcu (hs.mono (Finset.subset_insert _ _))

omit [Group Λ] in
theorem same_insert_other {c : ℕ × ℕ} (e : d.own c.1 ≠ v) {z z' : ℕ} :
    d.Same (insert c C) v z z' ↔ d.Same C v z z' := by
  refine ⟨Drawing.Same.mono (Finset.subset_insert _ _), fun h c' hc' e' => ?_⟩
  rcases Finset.mem_insert.1 hc' with rfl | h'
  · exact absurd e' e
  · exact h c' h' e'

omit [Group Λ] in
theorem cap_insert_other {c : ℕ × ℕ} (e : d.own c.1 ≠ v) {z : ℕ} (c' : ℕ × ℕ) :
    d.Cap (insert c C) v z c' ↔ d.Cap C v z c' := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Finset.mem_insert.1 h1 with rfl | h'
    · exact absurd h2 e
    · exact ⟨h', h2, fun c'' h'' => h3 c'' (Finset.mem_insert_of_mem h'')⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finset.mem_insert_of_mem h1, h2, fun c'' h'' e'' => ?_⟩
    rcases Finset.mem_insert.1 h'' with rfl | h'
    · exact absurd e'' e
    · exact h3 c'' h' e''

theorem cls_insert_other (P : Picture G x A d) (h : d.Ok C v) {c : ℕ × ℕ}
    (e : d.own c.1 ≠ v) {z : ℕ} (hz : z % 4 ≠ 0) :
    d.cls v (insert c C) z = d.cls v C z :=
  P.congr v _ _ z z (h.of_insert_other e) h hz hz (fun c' => cap_insert_other e c')
    (fun _ _ => Iff.rfl)

omit [Group Λ] in
theorem cap_of_insert {c c' : ℕ × ℕ} {z : ℕ} (h : d.Cap (insert c C) v z c') :
    d.Cap C v z c' ∨ (c' = c ∧ (c ∈ C ∨ d.Same C v z (d.pl c.1))) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases Finset.mem_insert.1 h1 with rfl | h'
  · by_cases hcC : c' ∈ C
    · exact Or.inr ⟨rfl, Or.inl hcC⟩
    · refine Or.inr ⟨rfl, Or.inr fun c'' h'' e'' => ?_⟩
      exact h3 c'' (Finset.mem_insert_of_mem h'') e'' (fun k => hcC (k ▸ h''))
  · exact Or.inl ⟨h', h2, fun c'' h'' => h3 c'' (Finset.mem_insert_of_mem h'')⟩

omit [Group Λ] in
theorem ins_itv (c : ℕ × ℕ) (z : ℕ) : d.Ins c z ↔ Itv (d.pl c.1) (d.pl c.2) z := Iff.rfl

/-- A cut on another curve of the system changes nothing at `z`. -/
theorem cls_insert_away (P : Picture G x A d) {c : ℕ × ℕ} (hcC : c ∉ C)
    (h : d.Ok C v) (h' : d.Ok (insert c C) v) (e : d.own c.1 = v) {z : ℕ} (hz : z % 4 ≠ 0)
    (hn : ¬ d.Same C v z (d.pl c.1)) : d.cls v (insert c C) z = d.cls v C z := by
  refine P.congr v _ _ z z h' h hz hz (fun c' => ⟨fun k => ?_, fun k => ?_⟩) (fun _ _ => Iff.rfl)
  · rcases cap_of_insert k with k | ⟨-, k | k⟩
    · exact k
    · exact absurd k hcC
    · exact absurd k hn
  · obtain ⟨k1, k2, k3⟩ := k
    refine ⟨Finset.mem_insert_of_mem k1, k2, fun c'' h'' e'' hne => ?_⟩
    rcases Finset.mem_insert.1 h'' with rfl | h2
    · unfold Drawing.Same at hn
      simp only [not_forall] at hn
      obtain ⟨b, hb, eb, hb2⟩ := hn
      have hcI := Finset.mem_insert_self c'' C
      have hbI : b ∈ insert c'' C := Finset.mem_insert_of_mem hb
      have hc'I : c' ∈ insert c'' C := Finset.mem_insert_of_mem k1
      have hbc : b ≠ c'' := fun k => hcC (k ▸ hb)
      have p1 := h'.place b hbI c'' hcI eb e
      have p2 := h'.place c'' hcI b hbI e eb
      have p3 := h'.place c'' hcI c' hc'I e k2
      have p4 := h'.place c' hc'I c'' hcI k2 e
      have q1 := P.chord_pl h' hbI eb
      have q2 := P.chord_pl h' hcI e
      have q3 := P.chord_pl h' hc'I k2
      have q4 := P.chords_ne h' hbI hcI eb e hbc
      have q5 := P.chords_ne h' hc'I hcI k2 e (Ne.symm hne)
      have p5 := h'.place b hbI c' hc'I eb k2
      have n3 : (d.pl b.1 = d.pl c'.1 ∧ d.pl b.2 = d.pl c'.2) ∨
          (d.pl b.1 ≠ d.pl c'.1 ∧ d.pl b.1 ≠ d.pl c'.2 ∧ d.pl b.2 ≠ d.pl c'.1 ∧
            d.pl b.2 ≠ d.pl c'.2) ∧ (d.Ins b (d.pl c'.1) ↔ d.Ins b (d.pl c'.2)) ∧
            (d.Ins b z ↔ d.Ins b (d.pl c'.1)) := by
        by_cases hbc' : b = c'
        · subst hbc'; exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P.chords_ne h' hbI hc'I eb k2 hbc', p5, k3 b hb eb hbc'⟩
      simp only [ins_itv] at n3 p1 p2 p3 hb2 ⊢
      exact three_itv _ _ _ _ _ _ _ q1.2.2.2.2 q2.2.2.2.2 q3.2.2.2.2 q5 n3 p1 p2 p3 hb2
    · exact k3 c'' h2 e'' hne

/-- Both sides of a new chord carry a place of the curve that is cut. -/
theorem exists_side (P : Picture G x A d) {c : ℕ × ℕ} (hcC : c ∉ C)
    (h' : d.Ok (insert c C) v) (e : d.own c.1 = v) (z : ℕ) :
    ∃ z', z' % 4 ≠ 0 ∧ d.Same C v z' (d.pl c.1) ∧ (d.Ins c z ↔ ¬ d.Ins c z') := by
  have hcI := Finset.mem_insert_self c C
  have q2 := P.chord_pl h' hcI e
  have key : ∀ z', (z' = min (d.pl c.1) (d.pl c.2) + 1 ∨ z' = max (d.pl c.1) (d.pl c.2) + 1) →
      d.Same C v z' (d.pl c.1) := by
    intro z' hz' b hb eb
    have hbI : b ∈ insert c C := Finset.mem_insert_of_mem hb
    have hbc : b ≠ c := fun k => hcC (k ▸ hb)
    have p1 := h'.place b hbI c hcI eb e
    have q1 := P.chord_pl h' hbI eb
    have q4 := P.chords_ne h' hbI hcI eb e hbc
    simp only [Drawing.Ins] at *
    omega
  by_cases hz : d.Ins c z
  · refine ⟨_, ?_, key _ (Or.inr rfl), ?_⟩
    · omega
    · simp only [hz, true_iff]
      simp only [Drawing.Ins]; omega
  · refine ⟨_, ?_, key _ (Or.inl rfl), ?_⟩
    · omega
    · simp only [hz, false_iff, not_not]
      simp only [Drawing.Ins]; omega

/-- An essential curve that is cut leaves an essential child. -/
theorem ess_insert (P : Picture G x A d) {c : ℕ × ℕ} (hcC : c ∉ C)
    (h : d.Ok C v) (h' : d.Ok (insert c C) v) {z : ℕ} (hz : z % 4 ≠ 0)
    (hs : d.cls v C z ≠ none) :
    ∃ z', z' % 4 ≠ 0 ∧ d.Same C v z z' ∧ d.cls v (insert c C) z' ≠ none := by
  by_cases e : d.own c.1 = v
  · by_cases hn : d.Same C v z (d.pl c.1)
    · by_cases h0 : d.cls v (insert c C) z = none
      · obtain ⟨z', h1, h2, h3⟩ := exists_side P hcC h' e z
        have hzz := hn.trans h2.symm
        refine ⟨z', h1, hzz, ?_⟩
        rw [P.cut v C c z z' hcC e h h' hz h1 hn h2 h3 h0, ← cls_same P h hz h1 hzz]
        exact hs
      · exact ⟨z, hz, Drawing.Same.refl z, h0⟩
    · exact ⟨z, hz, Drawing.Same.refl z, by rwa [cls_insert_away P hcC h h' e hz hn]⟩
  · exact ⟨z, hz, Drawing.Same.refl z, by rwa [cls_insert_other P h e hz]⟩

end Places

end DiskGraphs
