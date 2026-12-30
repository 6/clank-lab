/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Parity for two curves: conditions 20 and 21 of a picture.
-/
import Guide

open Set Topology

namespace DiskGraphs

universe u

/-- Two caps whose intervals alternate cross once, at the middle of the common part. -/
theorem mid_dep {p q p' q' : ℝ} (h1 : p < p') (h2 : p' < q) (h3 : q < q') :
    ∃ ε > 0, ∀ X, |X - (p' + q) / 2| < ε →
      dep p q X = q - X ∧ dep p' q' X = X - p' := by
  refine ⟨min (p' - p) (q' - q) / 2, by
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h3); linarith, fun X hX => ?_⟩
  have a := min_le_left (p' - p) (q' - q)
  have b := min_le_right (p' - p) (q' - q)
  have := abs_lt.1 hX
  exact ⟨min_eq_right (by linarith), min_eq_left (by linarith)⟩

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}

omit [T2Space S] in
/-- A cap runs over the whole interval of its chord. -/
theorem capX_surj {Λ : Type*} {d : Drawing V Λ} {Ψ : ℕ → ℝ × ℝ → S} {γ : ℝ → S} {L : ℝ}
    (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v)
    {c : ℕ × ℕ} (hc : On d C v c) {X : ℝ} (hX : X ∈ Ioo (ξ c.1) (ξ c.2)) :
    ∃ t ∈ Ico 0 L, t ∈ Cut d z c ∧ capX d ξ L z c t = X := by
  obtain ⟨-, -, lo4, gp, hiL, l, l'⟩ := chord_facts P Q h hc
  have key : ∀ a b : ℝ, (a = ξ c.1 ∧ b = ξ c.2) ∨ (a = ξ c.2 ∧ b = ξ c.1) →
      ∃ σ ∈ Ioo (0 : ℝ) 1, a + (b - a) * σ = X := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have : 0 < ξ c.2 - ξ c.1 := by linarith [hX.1, hX.2]
      refine ⟨(X - ξ c.1) / (ξ c.2 - ξ c.1), ⟨div_pos (by linarith [hX.1]) this,
        (div_lt_one this).2 (by linarith [hX.2])⟩, ?_⟩
      rw [mul_div_cancel₀ _ this.ne']; ring
    · have : 0 < ξ c.2 - ξ c.1 := by linarith [hX.1, hX.2]
      refine ⟨(ξ c.2 - X) / (ξ c.2 - ξ c.1), ⟨div_pos (by linarith [hX.2]) this,
        (div_lt_one this).2 (by linarith [hX.1])⟩, ?_⟩
      rw [← neg_sub (ξ c.2) (ξ c.1), neg_mul, mul_div_cancel₀ _ this.ne']; ring
  by_cases j : d.Ins c z
  · have M0 : 0 < L - d.hi c + d.lo c + 2 := by linarith
    obtain ⟨σ, s1, e⟩ := key (ξ (d.eHi c)) (ξ (d.eLo c)) (by
      rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp)
    have t0 : 0 < σ * (L - d.hi c + d.lo c + 2) := mul_pos s1.1 M0
    have t1 : σ * (L - d.hi c + d.lo c + 2) < L - d.hi c + d.lo c + 2 := by nlinarith [s1.2]
    by_cases k : d.hi c - 1 + σ * (L - d.hi c + d.lo c + 2) < L
    · refine ⟨_, ⟨by linarith, k⟩, Or.inl ⟨j, Or.inr (by linarith)⟩, ?_⟩
      unfold capX frac
      rw [if_pos j, if_pos j, if_neg (by linarith), ← e]
      congr 2
      field_simp; ring
    · refine ⟨d.hi c - 1 + σ * (L - d.hi c + d.lo c + 2) - L, ⟨by linarith, by linarith⟩,
        Or.inl ⟨j, Or.inl (by linarith)⟩, ?_⟩
      unfold capX frac
      rw [if_pos j, if_pos j, if_pos (by linarith), ← e]
      congr 2
      field_simp; ring
  · have M0 : (0 : ℝ) < d.hi c - d.lo c + 2 := by linarith
    obtain ⟨σ, s1, e⟩ := key (ξ (d.eLo c)) (ξ (d.eHi c)) (by
      rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp)
    have t0 : 0 < σ * (d.hi c - d.lo c + 2) := mul_pos s1.1 M0
    have t1 : σ * (d.hi c - d.lo c + 2) < d.hi c - d.lo c + 2 := by nlinarith [s1.2]
    refine ⟨d.lo c - 1 + σ * (d.hi c - d.lo c + 2), ⟨by linarith, by linarith⟩,
      Or.inr ⟨j, by linarith, by linarith⟩, ?_⟩
    unfold capX frac
    rw [if_neg j, if_neg j, ← e]
    congr 2
    field_simp; ring

/-- The point of the guide over which two alternating caps cross. -/
noncomputable def midX (ξ : ℕ → ℝ) (c c' : ℕ × ℕ) : ℝ :=
  if c.1 < c'.1 then (ξ c'.1 + ξ c.2) / 2 else (ξ c.1 + ξ c'.2) / 2

/-- Time `t` on the curve of the first region and time `s` on the curve of the second region
are at the crossing `q`. -/
def At (d : Drawing V (deck p)) (ξ : ℕ → ℝ) (L : V → ℝ) (v w : V) (z z' : ℕ) (t s : ℝ) :
    (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ)) → Prop
  | .inl q => t = q.1 ∧ s = q.2
  | .inr q => (t ∈ Cut d z q.1 ∧ capX d ξ (L v) z q.1 t = midX ξ q.1 q.2) ∧
      (s ∈ Cut d z' q.2 ∧ capX d ξ (L w) z' q.2 s = midX ξ q.1 q.2)

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The caps near their crossing. -/
theorem Scene.mid (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x) (hw : w ∈ A)
    (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w) {c c' : ℕ × ℕ} (hc : On d C v c)
    (hc' : On d C w c') (lk : Drawing.Link c c') :
    midX ξ c c' ∈ Ioo (ξ c.1) (ξ c.2) ∧ midX ξ c c' ∈ Ioo (ξ c'.1) (ξ c'.2) ∧
    ∃ ε > 0, ∃ κ : ℝ, κ ≠ 0 ∧ ∀ X, |X - midX ξ c c'| < ε →
      dep (ξ c.1) (ξ c.2) X - dep (ξ c'.1) (ξ c'.2) X = κ * (X - midX ξ c c') := by
  have Q := Z.pos v hv vx
  obtain ⟨l, h1, h2, -⟩ := h.chord c hc.1 hc.2
  obtain ⟨l', h1', h2', -⟩ := h'.chord c' hc'.1 hc'.2
  have ne : ∀ {a b : ℕ}, d.Hit v a → d.Hit w b → a ≠ b := by
    intro a b ha hb e; exact vw (by rw [← ha.2, ← hb.2, e])
  have n1 := ne h1 h1'
  have n2 := ne h1 h2'
  have n3 := ne h2 h1'
  have n4 := ne h2 h2'
  unfold Drawing.Link Drawing.Und at lk
  have co := Q.coord_lt
  by_cases k : c.1 < c'.1
  · have r1 : c'.1 < c.2 := by omega
    have r2 : c.2 < c'.2 := by omega
    have a1 := co _ _ k h1'.1
    have a2 := co _ _ r1 h2.1
    have a3 := co _ _ r2 h2'.1
    have e : midX ξ c c' = (ξ c'.1 + ξ c.2) / 2 := if_pos k
    rw [e]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    obtain ⟨ε, ε0, H⟩ := mid_dep a1 a2 a3
    refine ⟨ε, ε0, -2, by norm_num, fun X hX => ?_⟩
    obtain ⟨b1, b2⟩ := H X hX
    rw [b1, b2]; ring
  · have r0 : c'.1 < c.1 := by omega
    have r1 : c.1 < c'.2 := by omega
    have r2 : c'.2 < c.2 := by omega
    have a1 := co _ _ r0 h1.1
    have a2 := co _ _ r1 h2'.1
    have a3 := co _ _ r2 h2.1
    have e : midX ξ c c' = (ξ c.1 + ξ c'.2) / 2 := if_neg k
    rw [e]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    obtain ⟨ε, ε0, H⟩ := mid_dep a1 a2 a3
    refine ⟨ε, ε0, 2, by norm_num, fun X hX => ?_⟩
    obtain ⟨b1, b2⟩ := H X hX
    rw [b1, b2]; ring

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Every crossing of the record is at a time. -/
theorem Scene.exists_at (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w)
    {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (hq : d.IsX C v z w z' q) :
    ∃ t ∈ Ico 0 (L v), ∃ s ∈ Ico 0 (L w), At d ξ L v w z z' t s q := by
  rcases q with q | q
  · obtain ⟨-, -, -, mL, nL, -⟩ := (Z.cr _ _ _ _).1 hq.1
    exact ⟨q.1, ⟨Nat.cast_nonneg _, mL⟩, q.2, ⟨Nat.cast_nonneg _, nL⟩, rfl, rfl⟩
  · obtain ⟨hc, hc', lk, -⟩ := hq
    have oc : On d C v q.1 := ⟨hc.1, hc.2.1⟩
    have oc' : On d C w q.2 := ⟨hc'.1, hc'.2.1⟩
    obtain ⟨m1, m2, -⟩ := Z.mid hv vx hw wx vw h h' oc oc' lk
    obtain ⟨t, ht, a⟩ := capX_surj (z := z) (Z.places v hv vx) (Z.pos v hv vx).toTrack h oc m1
    obtain ⟨s, hs, b⟩ := capX_surj (z := z') (Z.places w hw wx) (Z.pos w hw wx).toTrack h' oc' m2
    exact ⟨t, ht, s, hs, a, b⟩

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The time is determined by the crossing. -/
theorem Scene.at_uniq (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (hq : d.IsX C v z w z' q) {t s t' s' : ℝ}
    (ht : t ∈ Ico 0 (L v)) (ht' : t' ∈ Ico 0 (L v)) (a : At d ξ L v w z z' t s q)
    (a' : At d ξ L v w z z' t' s' q) : t = t' := by
  rcases q with q | q
  · exact a.1.trans a'.1.symm
  · exact capX_inj (Z.places v hv vx) (Z.pos v hv vx).toTrack h ⟨hq.1.1, hq.1.2.1⟩
      ⟨cut_subset _ _ a.1.1, ht⟩ ⟨cut_subset _ _ a'.1.1, ht'⟩ (a.1.2.trans a'.1.2.symm)

/-- At a crossing the lifts of the two curves meet, for the pair of lifts to which it belongs. -/
theorem Scene.at_lift (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w)
    {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (hq : d.IsX C v z w z' q) {t s : ℝ}
    (ht : t ∈ Ico 0 (L v)) (hs : s ∈ Ico 0 (L w)) (a : At d ξ L v w z z' t s q) :
    crv' d Φ' ξ γ' L C v z t = d.val v w q • crv' d Φ' ξ γ' L C w z' s ∧
      crv d Φ ξ γ L C v z t = crv d Φ ξ γ L C w z' s := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have G' := Z.good hp hi dehn hw wx h' (z := z')
  rw [← per_eq G.len G.closed (Ico_subset_Icc_self ht),
    ← per_eq G.len G.closed' (Ico_subset_Icc_self ht),
    ← per_eq G'.len G'.closed (Ico_subset_Icc_self hs),
    ← per_eq G'.len G'.closed' (Ico_subset_Icc_self hs)]
  rcases q with q | q
  · obtain ⟨-, m2, n2, mL, nL, e⟩ := (Z.cr _ _ _ _).1 hq.1
    obtain ⟨rfl, rfl⟩ := a
    obtain ⟨a1, a2⟩ := (Z.near_cr hp hi dehn hv vx h m2 mL hq.2.1).self_of_nhds
    obtain ⟨b1, b2⟩ := (Z.near_cr hp hi dehn hw wx h' n2 nL hq.2.2).self_of_nhds
    rw [a1, a2, b1, b2]
    exact ⟨Z.cr_label _ _ _ _ hq.1, e⟩
  · obtain ⟨hc, hc', lk, ab⟩ := hq
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := a
    obtain ⟨-, -, ε, ε0, κ, -, K⟩ := Z.mid hv vx hw wx vw h h' ⟨hc.1, hc.2.1⟩ ⟨hc'.1, hc'.2.1⟩ lk
    have K0 := K (midX ξ q.1 q.2) (by simpa using ε0)
    rw [sub_self, mul_zero, sub_eq_zero] at K0
    obtain ⟨α, -, na⟩ := Z.near_cap hp hi dehn hv vx h hc ht a1
    obtain ⟨β, -, nb⟩ := Z.near_cap hp hi dehn hw wx h' hc' hs b1
    obtain ⟨X, eX, -, c1, c2⟩ := na.self_of_nhds
    obtain ⟨Y, eY, -, d1, d2⟩ := nb.self_of_nhds
    rw [sub_self, mul_zero, add_zero, a2] at eX
    rw [sub_self, mul_zero, add_zero, b2] at eY
    have cc : capH d ξ z q.1 X = capH d ξ z' q.2 Y := by
      unfold capH; rw [eX, eY, K0, propext ab]
    rw [c1, c2, d1, d2, ← cc, eX, eY, smul_smul]
    refine ⟨?_, rfl⟩
    simp only [Drawing.val, inv_mul_cancel_right]

/-- Two curves of regions without a strand of one under a cap of the other meet at the
crossings of the record. -/
theorem Scene.at_of (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w)
    (f1 : ∀ c u, d.Cap C v z c → d.Hit w u → d.Surv C u → d.Same C w z' (d.pl u) →
      ¬ Drawing.Und c u)
    (f2 : ∀ c u, d.Cap C w z' c → d.Hit v u → d.Surv C u → d.Same C v z (d.pl u) →
      ¬ Drawing.Und c u) {g : deck p} {t s : ℝ}
    (ht : t ∈ Ico 0 (L v)) (hs : s ∈ Ico 0 (L w))
    (e : crv' d Φ' ξ γ' L C v z t = g • crv' d Φ' ξ γ' L C w z' s) :
    ∃ q, d.IsX C v z w z' q ∧ At d ξ L v w z z' t s q ∧ d.val v w q = g := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have G' := Z.good hp hi dehn hw wx h' (z := z')
  have e1 : crv d Φ ξ γ L C v z t = crv d Φ ξ γ L C w z' s := by
    refine hi.injective ?_
    rw [← G.lift t (Ico_subset_Icc_self ht), ← G'.lift s (Ico_subset_Icc_self hs), e,
      deck_proj (p := p)]
  have fin : ∀ q, d.IsX C v z w z' q → At d ξ L v w z z' t s q →
      ∃ q, d.IsX C v z w z' q ∧ At d ξ L v w z z' t s q ∧ d.val v w q = g := by
    intro q hq a
    refine ⟨q, hq, a, ?_⟩
    have := (Z.at_lift hp hi dehn hv vx hw wx vw h h' hq ht hs a).1
    exact deck_free hp (this.symm.trans e)
  rcases Z.meet hv vx hw wx vw h h' ht hs e1 with ⟨m, n, a, b, c, s1, s2⟩ |
    ⟨c, u, hc, -, hu, sv, sa, un, -⟩ | ⟨c, u, hc, -, hu, sv, sa, un, -⟩ |
    ⟨c, c', hc, mt, hc', ms, lk, ab, m⟩
  · exact fin (.inl (m, n)) ⟨c, s1, s2⟩ ⟨a, b⟩
  · exact absurd un (f1 c u hc hu sv sa)
  · exact absurd un (f2 c u hc hu sv sa)
  · have hq : d.IsX C v z w z' (.inr (c, c')) := ⟨hc, hc', lk, ab⟩
    obtain ⟨t₀, ht₀, s₀, hs₀, a⟩ := Z.exists_at hv vx hw wx vw h h' hq
    have mm : capX d ξ (L v) z c t = midX ξ c c' := by
      unfold midX
      rcases m with ⟨m, k, -⟩ | ⟨m, k, -⟩
      · rw [m, if_pos k]
      · rw [m, if_neg (by omega)]
    have tt : t = t₀ := capX_inj (Z.places v hv vx) (Z.pos v hv vx).toTrack h ⟨hc.1, hc.2.1⟩
      ⟨mt, ht⟩ ⟨cut_subset _ _ a.1.1, ht₀⟩ (mm.trans a.1.2.symm)
    subst tt
    have := (Z.at_lift hp hi dehn hv vx hw wx vw h h' hq ht hs₀ a).2
    have ss : s = s₀ := G'.inj hs hs₀ (e1.symm.trans this)
    subst ss
    exact fin _ hq a

/-- At a crossing the curves pass from one side to the other. -/
theorem Scene.at_pass (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w)
    {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (hq : d.IsX C v z w z' q) {t s : ℝ}
    (ht : t ∈ Ico 0 (L v)) (hs : s ∈ Ico 0 (L w)) (a : At d ξ L v w z z' t s q) :
    Pass (crv d Φ ξ γ L C w z' '' Ico 0 (L w)) (per (crv d Φ ξ γ L C v z) (L v)) t := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have e := (Z.at_lift hp hi dehn hv vx hw wx vw h h' hq ht hs a).2
  rcases q with q | q
  · obtain ⟨-, m2, n2, mL, nL, -⟩ := (Z.cr _ _ _ _).1 hq.1
    obtain ⟨rfl, rfl⟩ := a
    exact Z.pass_cr hp hi dehn h' hq.1 hq.2.2 (per_cont G.len G.cont G.closed)
      ((Z.near_cr hp hi dehn hv vx h m2 mL hq.2.1).mono fun _ k => k.1)
  · obtain ⟨hc, hc', lk, ab⟩ := hq
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := a
    obtain ⟨-, -, ε, ε0, κ, κ0, K⟩ := Z.mid hv vx hw wx vw h h' ⟨hc.1, hc.2.1⟩ ⟨hc'.1, hc'.2.1⟩ lk
    obtain ⟨α, α0, na⟩ := Z.near_cap hp hi dehn hv vx h hc ht a1
    rw [a2] at na
    refine Z.pass_cap hp hi dehn hw wx h' hc' hs b1 (per_cont G.len G.cont G.closed)
      (f := fun r => (midX ξ q.1 q.2 + α * (r - t), capH d ξ z q.1 (midX ξ q.1 q.2 + α * (r - t))))
      ?_ ((per_eq G.len G.closed (Ico_subset_Icc_self ht)).trans e) ?_
    · filter_upwards [na] with r hr
      obtain ⟨X, rfl, k1, k2, -⟩ := hr
      exact ⟨k1, k2⟩
    · have α1 : 0 < |α| := abs_pos.2 α0
      refine ⟨ε / (2 * |α|), by positivity, fun r hr r' hr' E => ?_⟩
      have val : ∀ r ∈ Icc (t - ε / (2 * |α|)) (t + ε / (2 * |α|)),
          capH d ξ z q.1 (midX ξ q.1 q.2 + α * (r - t)) -
            capH d ξ z' q.2 (midX ξ q.1 q.2 + α * (r - t)) =
          - sg (d.Above q.2 z') * (κ * (α * (r - t))) := by
        intro r hr
        have := K (midX ξ q.1 q.2 + α * (r - t)) (by
          rw [add_sub_cancel_left, abs_mul]
          have : |r - t| ≤ ε / (2 * |α|) := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
          calc |α| * |r - t| ≤ |α| * (ε / (2 * |α|)) := by gcongr
            _ = ε / 2 := by field_simp
            _ < ε := by linarith)
        rw [add_sub_cancel_left] at this
        rw [← this]
        unfold capH; rw [propext ab]; ring
      simp only at E
      rw [val r hr, val r' hr'] at E
      have s0 : - sg (d.Above q.2 z') ≠ 0 := by
        rcases sg_cases (d.Above q.2 z') with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] <;> norm_num
      have := mul_left_cancel₀ α0 (mul_left_cancel₀ κ0 (mul_left_cancel₀ s0 E))
      linarith

/-- Condition 20. -/
theorem Scene.cross_pair (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w)
    (f1 : ∀ c u, d.Cap C v z c → d.Hit w u → d.Surv C u → d.Same C w z' (d.pl u) →
      ¬ Drawing.Und c u)
    (f2 : ∀ c u, d.Cap C w z' c → d.Hit v u → d.Surv C u → d.Same C v z (d.pl u) →
      ¬ Drawing.Und c u) {q : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))} (hq : d.IsX C v z w z' q) :
    ∃ q', q' ≠ q ∧ d.IsX C v z w z' q' ∧ d.val v w q' = d.val v w q := by
  classical
  have G := Z.good hp hi dehn hv vx h (z := z)
  have G' := Z.good hp hi dehn hw wx h' (z := z')
  obtain ⟨H, HH⟩ := Z.sides hp hi dehn hw wx h' z'
  let g := d.val v w q
  -- the crossings of this pair of lifts
  let U := ((Finset.range (⌈L v⌉₊ + 1) ×ˢ Finset.range (⌈L w⌉₊ + 1)).disjSum (C ×ˢ C)).filter
    fun q' => d.IsX C v z w z' q' ∧ d.val v w q' = g
  have mU : ∀ q', q' ∈ U ↔ d.IsX C v z w z' q' ∧ d.val v w q' = g := by
    intro q'
    simp only [U, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨k, -⟩
    rcases q' with q' | q'
    · obtain ⟨-, -, -, mL, nL, -⟩ := (Z.cr _ _ _ _).1 k.1
      rw [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have a := mL.le.trans (Nat.le_ceil (L v))
      have b := nL.le.trans (Nat.le_ceil (L w))
      constructor <;> [exact Nat.lt_succ_of_le (by exact_mod_cast a);
        exact Nat.lt_succ_of_le (by exact_mod_cast b)]
    · rw [Finset.inr_mem_disjSum, Finset.mem_product]
      exact ⟨k.1.1, k.2.1.1⟩
  have ex : ∀ q' : U, ∃ t ∈ Ico 0 (L v), ∃ s ∈ Ico 0 (L w), At d ξ L v w z z' t s q'.1 :=
    fun q' => Z.exists_at hv vx hw wx vw h h' ((mU _).1 q'.2).1
  choose τ hτ σ hσ hat using ex
  have ev := HH.even (y := per (crv d Φ ξ γ L C v z) (L v))
    (c := fun t => g⁻¹ • per (crv' d Φ' ξ γ' L C v z) (L v) t) G.len
    (per_cont G.len G.cont G.closed) ((per_cont G.len G.cont' G.closed').const_smul _)
    (per_add G.len) (fun t => by beta_reduce; rw [per_add G.len]) (fun t => by
      beta_reduce
      rw [deck_proj (p := p)]
      obtain ⟨n, s, hs, rfl⟩ := per_base G.len t
      rw [per_int G.len, per_int G.len, per_eq G.len G.closed (Ico_subset_Icc_self hs),
        per_eq G.len G.closed' (Ico_subset_Icc_self hs), G.lift s (Ico_subset_Icc_self hs)])
    (Finset.univ.image τ) (by
      intro t ht
      beta_reduce
      rw [per_eq G.len G.closed' (Ico_subset_Icc_self ht), Finset.mem_image]
      constructor
      · rintro ⟨s, hs, e⟩
        have e' : crv' d Φ' ξ γ' L C v z t = g • crv' d Φ' ξ γ' L C w z' s := by
          rw [e, smul_inv_smul]
        obtain ⟨s', hs', e''⟩ : ∃ s' ∈ Ico 0 (L w), crv' d Φ' ξ γ' L C w z' s =
            crv' d Φ' ξ γ' L C w z' s' := by
          rcases eq_or_lt_of_le hs.2 with r | r
          · exact ⟨0, ⟨le_rfl, G'.len⟩, by rw [r, G'.closed']⟩
          · exact ⟨s, ⟨hs.1, r⟩, rfl⟩
        rw [e''] at e'
        obtain ⟨q', k1, k2, k3⟩ := Z.at_of hp hi dehn hv vx hw wx vw h h' f1 f2 ht hs' e'
        exact ⟨⟨q', (mU q').2 ⟨k1, k3⟩⟩, Finset.mem_univ _,
          Z.at_uniq hv vx h k1 (hτ _) ht (hat _) k2⟩
      · rintro ⟨q', -, rfl⟩
        refine ⟨σ q', Ico_subset_Icc_self (hσ q'), ?_⟩
        obtain ⟨k1, k2⟩ := (mU _).1 q'.2
        rw [(Z.at_lift hp hi dehn hv vx hw wx vw h h' k1 (hτ q') (hσ q') (hat q')).1, k2,
          inv_smul_smul]) (by
      intro t ht
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 ht
      exact hτ q') (by
      intro t ht
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 ht
      exact Z.at_pass hp hi dehn hv vx hw wx vw h h' ((mU _).1 q'.2).1 (hτ q') (hσ q') (hat q'))
  obtain ⟨t, ht, ne⟩ := other_mem ev (Finset.mem_image_of_mem τ
    (Finset.mem_univ (⟨q, (mU q).2 ⟨hq, rfl⟩⟩ : U)))
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨k1, k2⟩ := (mU _).1 q'.2
  exact ⟨q', fun r => ne (congrArg τ (Subtype.ext r)), k1, k2⟩

end DiskGraphs
