/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Two curves with one cap each cross at most twice.
-/
import Process

namespace DiskGraphs

open Drawing

variable {V : Type*} {Λ : Type*} {G : SimpleGraph V} {d : Drawing V Λ}
variable {C D : Finset (ℕ × ℕ)} {v w : V}

theorem Near.symm {a b : V} (h : Near G a b) : Near G b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- No vertex is equal or adjacent to both `a` and `b`. -/
def Far (G : SimpleGraph V) (a b : V) : Prop := ∀ y, Near G y a → ¬ Near G y b

variable [Group Λ] {x : V} {A : Finset V} {E M B : V}

omit [Group Λ] in
/-- All cuts lie inside the interval of a cut `J` of a neighbor, so no strand survives below
them. -/
theorem not_surv (h : Inv G d C) {J : ℕ × ℕ} (hJ : J ∈ C) (hEM : G.Adj M E)
    (hM : d.own J.1 = M) {u : ℕ} (hu : d.Hit E u) (hJu : Und J u) : ¬ d.Surv C u :=
  (h.apart M E hEM).clear J hJ u hM hu hJu

theorem und_of_inside {J c : ℕ × ℕ} (hJ : J.1 ≤ c.1 ∧ c.2 ≤ J.2) {u : ℕ} (h : Und c u) :
    Und J u := by simp only [Und] at *; omega

omit [Group Λ] in
theorem surv_of_ins (h : d.Ok C v) {c : ℕ × ℕ} (hc : Inner d C v c) {u : ℕ} (hu : d.Hit v u)
    (hi : d.Ins c (d.pl u)) : d.Surv C u := by
  intro c' hc' e
  have e' := e.trans hu.2
  by_cases hne : c' = c
  · subst hne
    constructor <;> rintro rfl <;> simp only [Drawing.Ins] at hi <;> omega
  · have h1 := hc.2.2 c' hc' e' hne
    have h2 := h.place c hc.1 c' hc' hc.2.1 e'
    constructor <;> rintro rfl
    · exact h1 hi
    · exact h1 (h2.2 hi)

omit [Group Λ] in
theorem ins_btw {c : ℕ × ℕ} {s s' t : ℕ} (h : d.Ins c s) (h' : d.Ins c s') (hb : Mid s t s') :
    d.Ins c t := by simp only [Drawing.Ins, Mid] at *; omega

/-- **Lemma 2.** Two crossings of the retained arcs on one pair of lifts give a meridian that
misses both `M` and a curve of its system. -/
theorem same_lift_eq (P : Picture G x A d) (h : Inv G d C) {a : ℕ × ℕ} (ha : a ∈ C)
    (haM : d.own a.1 = M) (hin : ∀ c ∈ C, a.1 ≤ c.1 ∧ c.2 ≤ a.2) (hME : G.Adj M E)
    (hMB : G.Adj M B) (hEB : E ≠ B) {ce cb : ℕ × ℕ} (hce : Inner d C E ce)
    (hcb : Inner d C B cb) {zk : ℕ} (hzk : zk % 4 ≠ 0) {k : V} (hk : d.cls M C zk = some k)
    (hfar : Far G M k) :
    ∀ (n s t s' t' : ℕ), (s - s') + (s' - s) ≤ n → d.Cr E B s t → d.Cr E B s' t' →
      d.Ins ce s → d.Ins ce s' → d.Ins cb t → d.Ins cb t' →
      d.H E s * (d.H B t)⁻¹ = d.H E s' * (d.H B t')⁻¹ → s = s' := by
  intro n
  induction n with
  | zero => intro s t s' t' hn; intros; omega
  | succ n ih =>
    intro s t s' t' hn hs hs' is is' it it' hval
    by_contra hne
    have simple : ∀ s₁ t₁, d.Cr E B s₁ t₁ → Mid s s₁ s' → ¬ Mid t t₁ t' := by
      intro s₁ t₁ h₁ hb hb'
      have i1 := ins_btw is is' hb
      have j1 := ins_btw it it' hb'
      by_cases hv : d.H E s₁ * (d.H B t₁)⁻¹ = d.H E s * (d.H B t)⁻¹
      · have := ih s t s₁ t₁ (by simp only [Mid] at hb; omega) hs h₁ is i1 it j1 hv.symm
        simp only [Mid] at hb; omega
      · have t4 := (P.cr_mod _ _ _ _ hs).2
        have hsame : ∀ t₂, d.Ins cb t₂ → d.Same C B t t₂ := by
          intro t₂ h₂ c hc e
          by_cases hcc : c = cb
          · subst hcc; exact iff_of_true it h₂
          · have q1 := (cap_inner P (h.ok B) hcb it cb).2 rfl
            have q2 := (cap_inner P (h.ok B) hcb h₂ cb).2 rfl
            exact (q1.2.2 c hc e hcc).trans (q2.2.2 c hc e hcc).symm
        obtain ⟨s₂, t₂, n2, c2, m2, b2, v2⟩ := P.arc_between E B C t cb s t s' t' s₁ t₁ hEB
          (h.ok B) (by omega) (cap_inner P (h.ok B) hcb it)
          (fun u hu hbu hcu => not_surv h ha hME haM hu
            (und_of_inside (hin cb hcb.1) hcu)
            (surv_of_ins (h.ok E) hce hu (ins_btw is is' hbu)))
          hs hs' h₁ (hsame t it) (hsame t' it') (hsame t₁ j1) hb hval hv
        have j2 : d.Ins cb t₂ := (m2 cb hcb.1 hcb.2.1).1 it
        have := ih s₁ t₁ s₂ t₂ (by simp only [Mid] at hb b2; omega) h₁ c2 i1
          (ins_btw is is' b2) j1 j2 v2.symm
        exact n2 this.symm
    obtain ⟨y, hy⟩ := P.dehn E B s t s' t' hEB hs hs' hne hval simple
    have hMA : M ∈ A := by
      have := (h.ok M).chord a ha haM
      rw [← haM]; exact P.own_mem _ this.2.1.1
    have hMx : M ≠ x := by
      have := (h.ok M).chord a ha haM
      rw [← haM]; exact P.guide_free _ this.2.1.1
    refine hfar y ?_ ?_
    · refine hy M hMA ∅ 1 M hMx hME.ne hMB.ne ((Inv.empty (G := G)).ok M) (by omega) ?_ ?_ ?_ ?_
        (P.whole M hMA ∅ 1 (by simp))
      · exact fun s₁ t₁ hc => (P.cr_adj M E hME _ _ hc).elim
      · exact fun s₁ t₁ hc => (P.cr_adj M B hMB _ _ hc).elim
      · exact fun c u hc => by simp [Drawing.Cap] at hc
      · exact fun c u hc => by simp [Drawing.Cap] at hc
    · refine hy M hMA C zk k hMx hME.ne hMB.ne (h.ok M) hzk ?_ ?_ ?_ ?_ hk
      · exact fun s₁ t₁ hc => (P.cr_adj M E hME _ _ hc).elim
      · exact fun s₁ t₁ hc => (P.cr_adj M B hMB _ _ hc).elim
      · exact fun c u hc hu hbu hcu => not_surv h ha hME haM hu
          (und_of_inside (hin c hc.1) hcu)
          (surv_of_ins (h.ok E) hce hu (ins_btw is is' hbu))
      · exact fun c u hc hu hbu hcu => not_surv h ha hMB haM hu
          (und_of_inside (hin c hc.1) hcu)
          (surv_of_ins (h.ok B) hcb hu (ins_btw it it' hbu))

/-- **Lemma 3.** The retained arcs of two curves with one cap each cross at most once. -/
theorem crossing_unique (P : Picture G x A d) (h : Inv G d C) {a : ℕ × ℕ} (ha : a ∈ C)
    (haM : d.own a.1 = M) (hin : ∀ c ∈ C, a.1 ≤ c.1 ∧ c.2 ≤ a.2) (hME : G.Adj M E)
    (hMB : G.Adj M B) (hEB : E ≠ B) {ce cb : ℕ × ℕ} (hce : Inner d C E ce)
    (hcb : Inner d C B cb) {zk : ℕ} (hzk : zk % 4 ≠ 0) {k : V} (hk : d.cls M C zk = some k)
    (hfar : Far G M k) {s t s' t' : ℕ} (hs : d.Cr E B s t) (hs' : d.Cr E B s' t')
    (is : d.Ins ce s) (is' : d.Ins ce s') (it : d.Ins cb t) (it' : d.Ins cb t') :
    s = s' ∧ t = t' := by
  have L2 := same_lift_eq P h ha haM hin hME hMB hEB hce hcb hzk hk hfar
  have key : ∀ s t, d.Cr E B s t → d.Ins ce s → d.Ins cb t →
      d.H E s * (d.H B t)⁻¹ = d.H E (d.pl ce.1) * (d.H B (d.pl cb.1))⁻¹ := by
    intro s t hs is it
    have m := P.cr_mod _ _ _ _ hs
    obtain ⟨q', hne, hq, hv⟩ := P.cross_pair E B C s t (Sum.inl (s, t)) hEB (h.ok E) (h.ok B)
      (by omega) (by omega)
      (fun c u hc hu hsu _ hcu => not_surv h ha hMB haM hu (und_of_inside (hin c hc.1) hcu) hsu)
      (fun c u hc hu hsu _ hcu => not_surv h ha hME haM hu (und_of_inside (hin c hc.1) hcu) hsu)
      ⟨hs, Drawing.Same.refl s, Drawing.Same.refl t⟩
    rcases q' with ⟨s₁, t₁⟩ | ⟨c, c'⟩
    · obtain ⟨h1, h2, h3⟩ := hq
      simp only at h1 h2 h3
      have e := L2 _ s t s₁ t₁ le_rfl hs h1 is ((h2 ce hce.1 hce.2.1).1 is) it
        ((h3 cb hcb.1 hcb.2.1).1 it) hv.symm
      have e' := (P.cr_inj _ _ _ _ _ _ hs h1).1 e
      exact absurd (by rw [e, e']) hne
    · obtain ⟨h1, h2, -, -⟩ := hq
      have e := (cap_inner P (h.ok E) hce is c).1 h1
      have e' := (cap_inner P (h.ok B) hcb it c').1 h2
      subst e; subst e'
      exact hv.symm
  have e := L2 _ s t s' t' le_rfl hs hs' is is' it it'
    ((key s t hs is it).trans (key s' t' hs' is' it').symm)
  exact ⟨e, (P.cr_inj _ _ _ _ _ _ hs hs').1 e⟩

end DiskGraphs
