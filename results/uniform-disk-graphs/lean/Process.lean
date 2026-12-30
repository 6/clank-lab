/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The process that cuts along shortest returns, and why disjoint pairs persist.
-/
import Chords

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {C D T : Finset (ℕ × ℕ)} {v w : V}

section Places

variable [Group Λ] {x : V} {A : Finset V}

/-! ### Returns and the process -/

/-- The part of the guide from `p` to `q` is a return of a current curve of `v`. -/
structure Ret (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v : V) (p q : ℕ) : Prop where
  lt : p < q
  hitp : d.Hit v p
  hitq : d.Hit v q
  survp : d.Surv C p
  survq : d.Surv C q
  same : d.Same C v (d.pl p) (d.pl q)
  lift : d.H v (d.pl p) = d.H v (d.pl q)

/-- A return that contains no other return, of any curve. -/
structure MinRet (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop where
  ret : Ret d C (d.own c.1) c.1 c.2
  min : ∀ v p q, Ret d C v p q → c.1 ≤ p → q ≤ c.2 → p = c.1 ∧ q = c.2

theorem Inv.dj (P : Picture G x A d) (h : Inv G d C) (hvw : G.Adj v w) (z z' : ℕ) :
    d.Dj C v z w z' where
  arcs s t hs := (P.cr_adj v w hvw s t hs).elim
  left c u hc hu hs _ hcu := (h.apart v w hvw).clear c hc.1 u hc.2.1 hu hcu hs
  right c u hc hu hs _ hcu := (h.apart w v hvw.symm).clear c hc.1 u hc.2.1 hu hcu hs
  caps c c' hc hc' hl := ((h.apart v w hvw).pos c hc.1 c' hc'.1 hc.2.1 hc'.2.1 hl).elim

omit [Group Λ] in
/-- Among the returns there is one that contains no other. -/
theorem exists_minRet {p q : ℕ} (h : Ret d C v p q) : ∃ c, MinRet d C c := by
  classical
  have hex : ∃ n, ∃ v p q, Ret d C v p q ∧ q - p = n := ⟨_, v, p, q, h, rfl⟩
  obtain ⟨v', p', q', h1, h2⟩ := Nat.find_spec hex
  refine ⟨(p', q'), ?_, ?_⟩
  · have := h1.hitp.2
    simp only [this]; exact h1
  · intro v'' p'' q'' h3 h4 h5
    have h6 := Nat.find_min' hex ⟨v'', p'', q'', h3, rfl⟩
    have h7 := h3.lt
    have h8 := h1.lt
    simp only at h4 h5
    simp only
    omega

theorem exists_ret (P : Picture G x A d) (h : Inv G d C) {u : ℕ} (hu : u < d.N)
    (hs : d.Surv C u) : ∃ v p q, Ret d C v p q := by
  have hh : d.Hit (d.own u) u := ⟨hu, rfl⟩
  obtain ⟨u', h1, h2, h3, h4, h5⟩ := P.guide_pair (d.own u) C u (h.ok _) hh hs
  rcases Nat.lt_or_gt_of_ne h1 with k | k
  · exact ⟨_, u', u, k, h2, hh, h3, hs, h4.symm, h5.symm⟩
  · exact ⟨_, u, u', k, hh, h2, hs, h3, h4, h5⟩

omit [Group Λ] in
theorem ret_of_pair {u u' : ℕ} (hne : u' ≠ u) (h1 : d.Hit w u) (h2 : d.Hit w u')
    (s1 : d.Surv C u) (s2 : d.Surv C u') (hs : d.Same C w (d.pl u) (d.pl u'))
    (hl : d.H w (d.pl u) = d.H w (d.pl u')) :
    Ret d C w u u' ∨ Ret d C w u' u := by
  rcases Nat.lt_or_gt_of_ne hne with k | k
  · exact Or.inr ⟨k, h2, h1, s2, s1, hs.symm, hl.symm⟩
  · exact Or.inl ⟨k, h1, h2, s1, s2, hs, hl⟩

/-- No strand of the same curve or of an adjacent one survives inside a shortest return. -/
theorem clear_of_min (P : Picture G x A d) (h : Inv G d C) {c : ℕ × ℕ} (hc : MinRet d C c)
    (hw : w = d.own c.1 ∨ G.Adj (d.own c.1) w) {u : ℕ} (hu : d.Hit w u) (hcu : Und c u) :
    ¬ d.Surv C u := by
  intro hs
  have r := hc.ret
  have main : ∃ u', u' ≠ u ∧ c.1 < u' ∧ u' < c.2 ∧ d.Hit w u' ∧ d.Surv C u' ∧
      d.Same C w (d.pl u) (d.pl u') ∧ d.H w (d.pl u) = d.H w (d.pl u') := by
    apply P.guide_between (d.own c.1) w C c.1 c.2 u (h.ok _) (h.ok _) r.hitp r.hitq hu
      r.survp r.survq hs r.same r.lift hcu.1 hcu.2
    rcases hw with rfl | hw
    · refine Or.inl ⟨rfl, fun hsame hl => ?_⟩
      have := hc.min _ _ _ ⟨hcu.1, r.hitp, hu, r.survp, hs, hsame, hl.symm⟩ le_rfl hcu.2.le
      have := hcu.2
      omega
    · exact Or.inr ⟨hw.ne, h.dj P hw _ _⟩
  obtain ⟨u', h1, h2, h3, h4, h5, h6, h7⟩ := main
  have h8 := hcu.1
  have h9 := hcu.2
  rcases ret_of_pair h1 hu h4 hs h5 h6 h7 with k | k
  · have := hc.min _ _ _ k h8.le h3.le
    omega
  · have := hc.min _ _ _ k h2.le h9.le
    omega

omit [Group Λ] in
theorem MinRet.not_mem {c : ℕ × ℕ} (hc : MinRet d C c) : c ∉ C := fun h =>
  (hc.ret.survp c h rfl).1 rfl

theorem Inv.insert (P : Picture G x A d) (h : Inv G d C) {c : ℕ × ℕ} (hc : MinRet d C c) :
    Inv G d (insert c C) := by
  have r := hc.ret
  have hcC := hc.not_mem
  have hsub : C ⊆ Insert.insert c C := Finset.subset_insert _ _
  -- old chords never pass over an end of the new one
  have old : ∀ c' ∈ C, (d.own c'.1 = d.own c.1 ∨ G.Adj (d.own c'.1) (d.own c.1)) →
      ¬ Und c' c.1 ∧ ¬ Und c' c.2 := by
    intro c' hc' hw
    rcases hw with e | hw
    · exact ⟨fun k => (h.ok _).clear c' hc' _ e r.hitp k r.survp,
        fun k => (h.ok _).clear c' hc' _ e r.hitq k r.survq⟩
    · exact ⟨fun k => (h.apart _ _ hw).clear c' hc' _ rfl r.hitp k r.survp,
        fun k => (h.apart _ _ hw).clear c' hc' _ rfl r.hitq k r.survq⟩
  have oldlt : ∀ c' ∈ C, c'.1 < c'.2 := fun c' hc' => ((h.ok _).chord c' hc' rfl).1
  have hne : ∀ c' ∈ C, c.1 ≠ c'.1 ∧ c.1 ≠ c'.2 ∧ c.2 ≠ c'.1 ∧ c.2 ≠ c'.2 := by
    intro c' hc'
    have k := (h.ok _).chord c' hc' rfl
    by_cases e : d.own c'.1 = d.own c.1
    · have a := r.survp c' hc' e
      have b := r.survq c' hc' (e.trans r.hitq.2.symm)
      exact ⟨a.1, a.2, b.1, b.2⟩
    · refine ⟨fun m => e (by rw [m]), fun m => e ?_, fun m => e ?_, fun m => e ?_⟩
      · rw [m]; exact k.2.2.1.2.symm
      · rw [← m]; exact r.hitq.2
      · rw [← k.2.2.1.2, ← m]; exact r.hitq.2
  have link : ∀ c' ∈ C, (d.own c'.1 = d.own c.1 ∨ G.Adj (d.own c'.1) (d.own c.1)) →
      ¬ Link c c' ∧ ¬ Link c' c := by
    intro c' hc' hw
    have a := old c' hc' hw
    have b := hne c' hc'
    have e := oldlt c' hc'
    have f := r.lt
    simp only [Link, Und] at *
    omega
  refine ⟨fun v => ?_, fun v w hvw => ⟨?_, ?_⟩⟩
  · by_cases e : d.own c.1 = v
    swap
    · exact (h.ok v).of_insert_other e
    subst e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c' hc' e
      rcases Finset.mem_insert.1 hc' with rfl | h'
      · exact ⟨r.lt, r.hitp, r.hitq, r.lift⟩
      · exact (h.ok _).chord c' h' e
    · intro c₁ h₁ c₂ h₂ e₁ e₂ n
      rcases Finset.mem_insert.1 h₁ with rfl | m₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | m₂
      · exact absurd rfl n
      · exact hne c₂ m₂
      · have := hne c₁ m₁
        exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
      · exact (h.ok _).ends c₁ m₁ c₂ m₂ e₁ e₂ n
    · have cross : ∀ c' ∈ C, d.own c'.1 = d.own c.1 →
          (d.Ins c (d.pl c'.1) ↔ d.Ins c (d.pl c'.2)) := by
        intro c' hc' e'
        have a := r.same c' hc' e'
        have b := P.chord_pl (h.ok _) hc' e'
        have b' := hne c' hc'
        have k := (h.ok _).chord c' hc' e'
        have i0 : d.pl c.1 ≠ d.pl c.2 := fun m => r.lt.ne (P.pl_inj _ _ r.hitp.1 r.hitq.1 r.hitq.2.symm m)
        have i1 : d.pl c.1 ≠ d.pl c'.1 := fun m => b'.1 (P.pl_inj _ _ r.hitp.1 k.2.1.1 k.2.1.2.symm m)
        have i2 : d.pl c.1 ≠ d.pl c'.2 := fun m => b'.2.1 (P.pl_inj _ _ r.hitp.1 k.2.2.1.1 k.2.2.1.2.symm m)
        have i3 : d.pl c.2 ≠ d.pl c'.1 := fun m => b'.2.2.1 (P.pl_inj _ _ r.hitq.1 k.2.1.1
          (r.hitq.2.trans k.2.1.2.symm) m)
        have i4 : d.pl c.2 ≠ d.pl c'.2 := fun m => b'.2.2.2 (P.pl_inj _ _ r.hitq.1 k.2.2.1.1
          (r.hitq.2.trans k.2.2.1.2.symm) m)
        simp only [Drawing.Ins] at *
        omega
      intro c₁ h₁ c₂ h₂ e₁ e₂
      rcases Finset.mem_insert.1 h₁ with rfl | m₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | m₂
      · simp [Drawing.Ins]
      · exact cross c₂ m₂ e₂
      · exact r.same c₁ m₁ e₁
      · exact (h.ok _).place c₁ m₁ c₂ m₂ e₁ e₂
    · intro c₁ h₁ c₂ h₂ e₁ e₂
      rcases Finset.mem_insert.1 h₁ with rfl | m₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | m₂
      · simp [Link, Und]
      · exact (link c₂ m₂ (Or.inl e₂)).1
      · exact (link c₁ m₁ (Or.inl e₁)).2
      · exact (h.ok _).pos c₁ m₁ c₂ m₂ e₁ e₂
    · intro c₁ h₁ u e₁ hu hcu hs
      rcases Finset.mem_insert.1 h₁ with rfl | m₁
      · exact clear_of_min P h hc (Or.inl rfl) hu hcu (hs.mono hsub)
      · exact (h.ok _).clear c₁ m₁ u e₁ hu hcu (hs.mono hsub)
  · intro c₁ h₁ c₂ h₂ e₁ e₂
    rcases Finset.mem_insert.1 h₁ with rfl | m₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | m₂
    · exact absurd (e₁.symm.trans e₂) hvw.ne
    · exact (link c₂ m₂ (Or.inr (by rw [e₁, e₂]; exact hvw.symm))).1
    · exact (link c₁ m₁ (Or.inr (by rw [e₁, e₂]; exact hvw))).2
    · exact (h.apart v w hvw).pos c₁ m₁ c₂ m₂ e₁ e₂
  · intro c₁ h₁ u e₁ hu hcu hs
    rcases Finset.mem_insert.1 h₁ with rfl | m₁
    · exact clear_of_min P h hc (Or.inr (by rw [e₁]; exact hvw)) hu hcu (hs.mono hsub)
    · exact (h.apart v w hvw).clear c₁ m₁ u e₁ hu hcu (hs.mono hsub)

/-! ### A disjoint pair stays disjoint -/

theorem Drawing.Dj.symm (P : Picture G x A d) (hC : d.Ok C v) (hC' : d.Ok C w) (hvw : v ≠ w)
    {z z' : ℕ} (h : d.Dj C v z w z') : d.Dj C w z' v z where
  arcs s t hs h1 h2 := h.arcs t s (P.cr_symm _ _ _ _ hs) h2 h1
  left := h.right
  right := h.left
  caps c c' hc hc' hl k := by
    refine h.caps c' c hc' hc ?_ k.symm
    have a := hC'.chord c hc.1 hc.2.1
    have b := hC.chord c' hc'.1 hc'.2.1
    have n1 : c.1 ≠ c'.1 := fun m => hvw (by rw [← hc'.2.1, ← m, hc.2.1])
    have n2 : c.1 ≠ c'.2 := fun m => hvw (by rw [← b.2.2.1.2, ← m, hc.2.1])
    have n3 : c.2 ≠ c'.1 := fun m => hvw (by rw [← hc'.2.1, ← m, a.2.2.1.2])
    have n4 : c.2 ≠ c'.2 := fun m => hvw (by rw [← b.2.2.1.2, ← m, a.2.2.1.2])
    have a1 := a.1
    have b1 := b.1
    simp only [Link, Und] at *
    omega

/-- A cut of `v` along a shortest return of an earlier stage `T` keeps `v` disjoint from a
curve of `w`. -/
theorem dj_insert (P : Picture G x A d) (hvw : v ≠ w) {c : ℕ × ℕ} (hTC : T ⊆ C)
    (hc : MinRet d T c) (e : d.own c.1 = v) (hcC : c ∉ C) (hv : d.Ok C v) (hw : d.Ok C w)
    (hv' : d.Ok (insert c C) v) {z z' : ℕ} (h : d.Dj C v z w z') :
    d.Dj (insert c C) v z w z' := by
  have hsub : C ⊆ insert c C := Finset.subset_insert _ _
  have hcI := Finset.mem_insert_self c C
  have ew : d.own c.1 ≠ w := fun k => hvw (e.symm.trans k)
  have r := hc.ret
  have k := hv'.chord c hcI e
  have s12 : d.Surv C c.1 ∧ d.Surv C c.2 := by
    constructor
    · intro c' h' e'
      have := hv'.ends c hcI c' (hsub h') e (e'.trans e) (fun m => hcC (m ▸ h'))
      exact ⟨this.1, this.2.1⟩
    · intro c' h' e'
      have := hv'.ends c hcI c' (hsub h') e (e'.trans k.2.2.1.2) (fun m => hcC (m ▸ h'))
      exact ⟨this.2.2.1, this.2.2.2⟩
  have hsame : d.Same C v (d.pl c.1) (d.pl c.2) := fun c' h' e' =>
    hv'.place c' (hsub h') c hcI e' e
  refine ⟨fun s t hs h1 h2 => h.arcs s t hs (h1.mono hsub) (h2.mono hsub), ?_, ?_, ?_⟩
  · intro c₁ u hc₁ hu hs hsw hcu
    rcases cap_of_insert hc₁ with k1 | ⟨rfl, k1 | k1⟩
    · exact h.left c₁ u k1 hu (hs.mono hsub) (hsw.mono hsub) hcu
    · exact hcC k1
    · have hD := h.of_same k1 (hsw.mono hsub)
      obtain ⟨u', h1, h2, h3, h4, h5, h6, h7⟩ := P.guide_between v w C c₁.1 c₁.2 u hv hw k.2.1
        k.2.2.1 hu s12.1 s12.2 (hs.mono hsub) hsame k.2.2.2 hcu.1 hcu.2 (Or.inr ⟨hvw, hD⟩)
      have h8 := hcu.1
      have h9 := hcu.2
      rcases ret_of_pair h1 hu h4 ((hs.mono hsub).mono hTC) (h5.mono hTC) (h6.mono hTC) h7
        with m | m
      · have := hc.min _ _ _ m h8.le h3.le
        omega
      · have := hc.min _ _ _ m h2.le h9.le
        omega
  · intro c₁ u hc₁ hu hs hsv hcu
    exact h.right c₁ u ((cap_insert_other ew c₁).1 hc₁) hu (hs.mono hsub) (hsv.mono hsub) hcu
  · intro c₁ c₂ hc₁ hc₂ hl
    have hc₂' := (cap_insert_other ew c₂).1 hc₂
    rcases cap_of_insert hc₁ with k1 | ⟨rfl, k1 | k1⟩
    · exact h.caps c₁ c₂ k1 hc₂' hl
    · exact (hcC k1).elim
    · exfalso
      have a := h.right c₂ c₁.1 hc₂' k.2.1 s12.1 k1
      have b := h.right c₂ c₁.2 hc₂' k.2.2.1 s12.2 (k1.trans hsame)
      have k2 := hw.chord c₂ hc₂'.1 hc₂'.2.1
      have n1 : c₁.1 ≠ c₂.1 := fun m => ew (by rw [m, hc₂'.2.1])
      have n2 : c₁.1 ≠ c₂.2 := fun m => ew (by rw [m, k2.2.2.1.2])
      have n3 : c₁.2 ≠ c₂.1 := fun m => hvw (by rw [← k.2.2.1.2, m, hc₂'.2.1])
      have n4 : c₁.2 ≠ c₂.2 := fun m => hvw (by rw [← k.2.2.1.2, m, k2.2.2.1.2])
      have a1 := k.1
      have b1 := k2.1
      simp only [Link, Und] at *
      omega

/-- An essential pair of curves of `v` and `w` that is disjoint in the drawing. -/
def Pair (d : Drawing V Λ) (C : Finset (ℕ × ℕ)) (v w : V) : Prop :=
  ∃ z z', z % 4 ≠ 0 ∧ z' % 4 ≠ 0 ∧ d.cls v C z ≠ none ∧ d.cls w C z' ≠ none ∧
    d.Dj C v z w z'

theorem Pair.symm (P : Picture G x A d) (hC : d.Ok C v) (hC' : d.Ok C w) (hvw : v ≠ w)
    (h : Pair d C v w) : Pair d C w v := by
  obtain ⟨z, z', h1, h2, h3, h4, h5⟩ := h
  exact ⟨z', z, h2, h1, h4, h3, h5.symm P hC hC' hvw⟩

theorem Pair.insert (P : Picture G x A d) (hvw : v ≠ w) {c : ℕ × ℕ} (hTC : T ⊆ C)
    (hc : MinRet d T c) (e : d.own c.1 = v) (hcC : c ∉ C) (hv : d.Ok C v) (hw : d.Ok C w)
    (hv' : d.Ok (insert c C) v) (h : Pair d C v w) : Pair d (insert c C) v w := by
  obtain ⟨z, z', h1, h2, h3, h4, h5⟩ := h
  have ew : d.own c.1 ≠ w := fun k => hvw (e.symm.trans k)
  obtain ⟨z₁, k1, k2, k3⟩ := ess_insert P hcC hv hv' h1 h3
  refine ⟨z₁, z', k1, h2, k3, by rwa [cls_insert_other P hw ew h2], ?_⟩
  exact dj_insert P hvw hTC hc e hcC hv hw hv' (h5.of_same k2 (Drawing.Same.refl z'))

/-- The stages of the process. -/
inductive Hist (d : Drawing V Λ) : Finset (ℕ × ℕ) → Prop
  | nil : Hist d ∅
  | cut {C c} : Hist d C → MinRet d C c → Hist d (insert c C)

theorem Hist.inv (P : Picture G x A d) (h : Hist d C) : Inv G d C := by
  induction h with
  | nil => exact Inv.empty
  | cut _ hc ih => exact ih.insert P hc

/-- **Persistence.** Do the cuts in `D` first and the others after them. A disjoint essential
pair that exists after `D` still exists at the end. -/
theorem Pair.persist (P : Picture G x A d) (hvw : v ≠ w) (hT : Inv G d T) (hD : Inv G d D)
    (hDT : D ⊆ T) (h : Pair d D v w) :
    ∀ S, Hist d S → S ⊆ T → Pair d (D ∪ S) v w := by
  intro S hS
  induction hS with
  | nil => intro _; simpa using h
  | @cut C c hC hc ih =>
    intro hsub
    have hCT : C ⊆ T := (Finset.subset_insert _ _).trans hsub
    have h1 := ih hCT
    have ok : ∀ v, d.Ok (D ∪ C) v := fun v =>
      (hT.ok v).union (hD.ok v) ((hC.inv P).ok v) hDT hCT
    have ok' : ∀ v, d.Ok (D ∪ Insert.insert c C) v := fun v =>
      (hT.ok v).union (hD.ok v) (((Hist.cut hC hc).inv P).ok v) hDT hsub
    rw [Finset.union_insert] at *
    by_cases hcC : c ∈ D ∪ C
    · rwa [Finset.insert_eq_of_mem hcC]
    by_cases e : d.own c.1 = v
    · exact h1.insert P hvw Finset.subset_union_right hc e hcC (ok v) (ok w) (ok' v)
    by_cases e' : d.own c.1 = w
    · exact ((h1.symm P (ok v) (ok w) hvw).insert P hvw.symm Finset.subset_union_right hc e' hcC
        (ok w) (ok v) (ok' w)).symm P (ok' w) (ok' v) hvw.symm
    · obtain ⟨z, z', k1, k2, k3, k4, k5⟩ := h1
      have hs := Finset.subset_insert c (D ∪ C)
      refine ⟨z, z', k1, k2, by rwa [cls_insert_other P (ok v) e k1],
        by rwa [cls_insert_other P (ok w) e' k2], ?_⟩
      exact ⟨fun s t hs' a b => k5.arcs s t hs' (a.mono hs) (b.mono hs),
        fun c₁ u a b g f => k5.left c₁ u ((cap_insert_other e _).1 a) b (g.mono hs) (f.mono hs),
        fun c₁ u a b g f => k5.right c₁ u ((cap_insert_other e' _).1 a) b (g.mono hs)
          (f.mono hs),
        fun c₁ c₂ a b => k5.caps c₁ c₂ ((cap_insert_other e _).1 a) ((cap_insert_other e' _).1 b)⟩

end Places

end DiskGraphs
