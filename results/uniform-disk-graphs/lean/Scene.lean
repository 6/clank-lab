/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A finite family of meridians in good position with respect to one of them, the guide, together
with lifts to the universal cover of the 3-manifold.
-/
import Signs

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*}

/-- Everything that is drawn: the record `d`, the strip `Φ` along the guide `x` with its lift
`Φ'`, and the curves `γ v` with their lifts. -/
structure Scene (p : E → M) (i : C(S, M)) (A : Finset V) (x : V) (d : Drawing V (deck p))
    (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) (Φ' : ℝ × ℝ → E) (ξ : ℕ → ℝ) (γ : V → ℝ → S)
    (γ' : V → ℝ → E) (L : V → ℝ) : Prop where
  strip : Φ.source = Strip
  own_mem : ∀ u < d.N, d.own u ∈ A
  guide_free : ∀ u < d.N, d.own u ≠ x
  places : ∀ v ∈ A, v ≠ x → Places d v
  pos : ∀ v ∈ A, v ≠ x → Position d v Φ ξ (γ v) (L v)
  lifted : ∀ v ∈ A, v ≠ x → Lifted p i d v Φ Φ' ξ (γ v) (γ' v) (L v)
  period : ∀ v ∈ A, ∀ t, γ v (t + L v) = γ v t
  flat : ∀ v ∈ A, ∀ t, FlatAt (range (γ v)) (γ v t)
  /-- crossings of two curves other than the guide -/
  cr : ∀ v w s t, d.Cr v w s t ↔ (v ∈ A ∧ w ∈ A ∧ v ≠ x ∧ w ≠ x ∧ v ≠ w) ∧
    s % 4 = 2 ∧ t % 4 = 2 ∧ (s : ℝ) < L v ∧ (t : ℝ) < L w ∧ γ v s = γ w t
  meets : ∀ v ∈ A, ∀ w ∈ A, v ≠ x → w ≠ x → v ≠ w → ∀ s ∈ Ico 0 (L v), ∀ t ∈ Ico 0 (L w),
    γ v s = γ w t → ∃ m n : ℕ, s = m ∧ t = n ∧ m % 4 = 2 ∧ n % 4 = 2
  cross : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → ∀ P, P ∈ range (γ v) → P ∈ range (γ w) →
    CrossAt (range (γ v)) (range (γ w)) P
  cr_label : ∀ v w s t, d.Cr v w s t → γ' v s = (d.H v s * (d.H w t)⁻¹) • γ' w t
  /-- the guide -/
  guide_len : 1 ≤ L x
  guide : ∀ r ∈ Ioo (0 : ℝ) 1, γ x r = Φ (r, 0) ∧ γ' x r = Φ' (r, 0)
  guide_only : ∀ t, ∀ q ∈ Strip, γ x t = Φ q → q.2 = 0
  guide_hits : ∀ v ∈ A, v ≠ x → ∀ t ∈ Icc 0 (L x), ∀ s, γ x t = γ v s →
    ∃ u, d.Hit v u ∧ t = ξ u
  guide_cont : Continuous (γ x)
  guide_cont' : Continuous (γ' x)
  guide_lift : ∀ t, p (γ' x t) = i (γ x t)
  guide_closed : γ' x 0 = γ' x (L x)

variable {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}

/-- The curve of the region of `z`, on the interval `[0, L v]`. -/
noncomputable abbrev crv (d : Drawing V (deck p)) (Φ : OpenPartialHomeomorph (ℝ × ℝ) S)
    (ξ : ℕ → ℝ) (γ : V → ℝ → S) (L : V → ℝ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) : ℝ → S :=
  drawn d (fun _ => Φ) ξ (γ v) (L v) C v z

/-- Its lift. -/
noncomputable abbrev crv' (d : Drawing V (deck p)) (Φ' : ℝ × ℝ → E) (ξ : ℕ → ℝ)
    (γ' : V → ℝ → E) (L : V → ℝ) (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) : ℝ → E :=
  drawn d (strips d v Φ') ξ (γ' v) (L v) C v z

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem Scene.sg_abs (q : Prop) : |sg q| = 1 := by
  rcases sg_cases q with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> norm_num

/-- What is known about the curve of a region. -/
structure Good (p : E → M) (i : C(S, M)) (g : ℝ → S) (g' : ℝ → E) (L : ℝ) : Prop where
  len : 0 < L
  cont : ContinuousOn g (Icc 0 L)
  inj : InjOn g (Ico 0 L)
  closed : g 0 = g L
  cont' : ContinuousOn g' (Icc 0 L)
  closed' : g' 0 = g' L
  lift : ∀ t ∈ Icc 0 L, p (g' t) = i (g t)

theorem Scene.good (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v) :
    Good p i (crv d Φ ξ γ L C v z) (crv' d Φ' ξ γ' L C v z) (L v) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have R := Z.lifted v hv vx
  have T := R.track hp Q.toTrack
  have s := signs hp hi dehn P Q R Z.strip (Z.flat v hv) h
  exact ⟨Q.len, drawn_cont P Q.toTrack h (fun _ _ => rfl) s, drawn_inj P Q h,
    drawn_closed P Q.toTrack h Q.closed, drawn_cont P T h (strips_chord h) s,
    drawn_closed P T h R.closed, fun t ht => drawn_lift P Q.toTrack R h ht⟩

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A point of the curve `v` that is close to the guide is close to a hit. The curves other than
the guide run in fibers inside the strip. -/
theorem Scene.fib (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x) {u : ℕ}
    (hu : d.Hit v u) {t : ℝ} (ht : |t - d.pl u| < 2) :
    γ v t = Φ (ξ u, sg (d.up u) * (t - d.pl u)) ∧
      (ξ u, sg (d.up u) * (t - d.pl u)) ∈ Strip := by
  have t' := abs_lt.1 ht
  have Q := Z.pos v hv vx
  have := Q.fiber u hu (t - d.pl u) t'
  rw [add_sub_cancel] at this
  refine ⟨this, Q.coord _ hu.1, ?_⟩
  rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> constructor <;> simp only <;>
    linarith [t'.1, t'.2]

/-- How two curves of regions meet: at a crossing of the original curves, where a cap of one
crosses a fiber of the other, or where two caps cross. -/
theorem Scene.meet (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x) (hw : w ∈ A)
    (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w) {t s : ℝ} (ht : t ∈ Ico 0 (L v))
    (hs : s ∈ Ico 0 (L w)) (e : crv d Φ ξ γ L C v z t = crv d Φ ξ γ L C w z' s) :
    (∃ m n : ℕ, t = m ∧ s = n ∧ d.Cr v w m n ∧ d.Same C v z m ∧ d.Same C w z' n) ∨
    (∃ c u, d.Cap C v z c ∧ t ∈ CutC d z c ∧ d.Hit w u ∧ d.Surv C u ∧
      d.Same C w z' (d.pl u) ∧ Drawing.Und c u ∧ |s - d.pl u| ≤ 1) ∨
    (∃ c u, d.Cap C w z' c ∧ s ∈ CutC d z' c ∧ d.Hit v u ∧ d.Surv C u ∧
      d.Same C v z (d.pl u) ∧ Drawing.Und c u ∧ |t - d.pl u| ≤ 1) ∨
    (∃ c c', d.Cap C v z c ∧ t ∈ CutC d z c ∧ d.Cap C w z' c' ∧ s ∈ CutC d z' c' ∧
      Drawing.Link c c' ∧ (d.Above c z ↔ d.Above c' z') ∧
      (capX d ξ (L v) z c t = (ξ c'.1 + ξ c.2) / 2 ∧ c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2 ∨
        capX d ξ (L v) z c t = (ξ c.1 + ξ c'.2) / 2 ∧ c'.1 < c.1 ∧ c.1 < c'.2 ∧ c'.2 < c.2)) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have P' := Z.places w hw wx
  have Q' := Z.pos w hw wx
  have tI := Ico_subset_Icc_self ht
  have sI := Ico_subset_Icc_self hs
  -- a cap against a curve that is not cut off
  have capfib : ∀ {v w : V}, v ∈ A → v ≠ x → w ∈ A → w ≠ x → v ≠ w → d.Ok C v → d.Ok C w →
      ∀ {z z' : ℕ} {t s : ℝ}, t ∈ Icc 0 (L v) → s ∈ Icc 0 (L w) → ∀ c, d.Cap C v z c →
      t ∈ CutC d z c → (∀ e, d.Cap C w z' e → s ∉ CutC d z' e) →
      crv d Φ ξ γ L C v z t = crv d Φ ξ γ L C w z' s →
      ∃ u, d.Hit w u ∧ d.Surv C u ∧ d.Same C w z' (d.pl u) ∧ Drawing.Und c u ∧
        |s - d.pl u| ≤ 1 := by
    intro v w hv vx hw wx vw h h' z z' t s tI sI c hc mt ns e
    have P := Z.places v hv vx
    have Q := Z.pos v hv vx
    have P' := Z.places w hw wx
    have Q' := Z.pos w hw wx
    have oc : On d C v c := ⟨hc.1, hc.2.1⟩
    obtain ⟨X, eX, a, b, y0, y1, x0, x1⟩ := capPath_spec P Q.toTrack h oc mt tI
    obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h oc
    have e1 : crv d Φ ξ γ L C v z t = Φ (X, sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) X)) := by
      rw [← eX]; exact drawn_cap P h hc mt
    have ms := strip_mem (d.Above c z) y0 y1 x0 x1
    rcases drawn_strip P' Q' h' sI ms (e.symm.trans e1) with ⟨f, hf, mf, -⟩ | ⟨-, u, hu, au, qe, sm⟩
    · exact absurd mf (ns f hf)
    have small : |sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) X)| ≤ 1 := by
      rw [abs_mul, Scene.sg_abs, one_mul, abs_of_pos (by linarith)]; linarith
    obtain ⟨sv, sa⟩ := sm small
    have xe : X = ξ u := congrArg Prod.fst qe
    have ye : sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) X) = sg (d.up u) * (s - d.pl u) :=
      congrArg Prod.snd qe
    have hc1 := (h.chord c hc.1 hc.2.1).2.1
    have hc2 := (h.chord c hc.1 hc.2.1).2.2.1
    have n1 : u ≠ c.1 := fun r => vw (by rw [← hc1.2, ← hu.2, r])
    have n2 : u ≠ c.2 := fun r => vw (by rw [← hc2.2, ← hu.2, r])
    refine ⟨u, hu, sv, sa, ⟨?_, ?_⟩, ?_⟩
    · by_contra q
      have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) n1) (l.trans l')
      linarith
    · by_contra q
      have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) n2.symm) hu.1
      linarith
    · have := congrArg abs ye
      rw [abs_mul (sg (d.up u)), Scene.sg_abs, one_mul] at this
      rw [← this]; exact small
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c <;>
    by_cases k' : ∃ c, d.Cap C w z' c ∧ s ∈ CutC d z' c
  · -- two caps
    obtain ⟨c, hc, mt⟩ := k
    obtain ⟨c', hc', ms⟩ := k'
    have oc : On d C v c := ⟨hc.1, hc.2.1⟩
    have oc' : On d C w c' := ⟨hc'.1, hc'.2.1⟩
    right; right; right
    refine ⟨c, c', hc, mt, hc', ms, ?_⟩
    obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h oc
    obtain ⟨-, -, -, -, -, q, q'⟩ := chord_facts P' Q'.toTrack h' oc'
    obtain ⟨a, b⟩ := capX_mem P Q.toTrack h oc mt tI
    obtain ⟨a', b'⟩ := capX_mem P' Q'.toTrack h' oc' ms sI
    have p1 := Q.coord _ (l.trans l')
    have p2 := Q.coord _ l'
    have p1' := Q.coord _ (q.trans q')
    have p2' := Q.coord _ q'
    obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
    obtain ⟨y0', y1'⟩ := dep_mem p1'.1 p2'.2 a' b'
    have e1 : crv d Φ ξ γ L C v z t = _ :=
      (drawn_cap P h hc mt).trans (capPath_eq P Q.toTrack h oc t)
    have e2 : crv d Φ ξ γ L C w z' s = _ :=
      (drawn_cap P' h' hc' ms).trans (capPath_eq P' Q'.toTrack h' oc' s)
    rw [e1, e2] at e
    have E' := Q.strip_inj (strip_mem _ y0 y1 (by linarith) (by linarith))
      (strip_mem _ y0' y1' (by linarith) (by linarith)) e
    have xx := congrArg Prod.fst E'
    have yy := congrArg Prod.snd E'
    simp only at xx yy
    rw [← xx] at yy a' b' y0' y1'
    have side : (d.Above c z ↔ d.Above c' z') ∧ dep (ξ c.1) (ξ c.2) (capX d ξ (L v) z c t) =
        dep (ξ c'.1) (ξ c'.2) (capX d ξ (L v) z c t) := by
      rcases sg_cases (d.Above c z) with ⟨r0, r⟩ | ⟨r0, r⟩ <;>
        rcases sg_cases (d.Above c' z') with ⟨r0', r'⟩ | ⟨r0', r'⟩ <;> rw [r, r'] at yy <;>
        first
          | exact ⟨iff_of_true r0 r0', by linarith⟩
          | exact ⟨iff_of_false r0 r0', by linarith⟩
          | (exfalso; linarith)
    have hc1 := (h.chord c hc.1 hc.2.1).2.1.2
    have hc2 := (h.chord c hc.1 hc.2.1).2.2.1.2
    have hc1' := (h'.chord c' hc'.1 hc'.2.1).2.1.2
    have hc2' := (h'.chord c' hc'.1 hc'.2.1).2.2.1.2
    have ne : ∀ a b : ℕ, a < d.N → b < d.N → d.own a = v → d.own b = w → ξ a ≠ ξ b := by
      intro a b ha hb oa ob
      have hab : a ≠ b := by rintro rfl; exact vw (oa.symm.trans ob)
      rcases lt_or_gt_of_ne hab with q | q
      · exact (Q.coord_lt _ _ q hb).ne
      · exact (Q.coord_lt _ _ q ha).ne'
    have c1 : c.1 < d.N := l.trans l'
    have c1' : c'.1 < d.N := q.trans q'
    rcases dep_ne (ne _ _ c1 c1' hc1 hc1') (ne _ _ l' q' hc2 hc2') a b a' b' side.2 with
      ⟨w1, w2, w3, w4⟩ | ⟨w1, w2, w3, w4⟩ | r | r
    · rw [coord_iff Q c1 c1'] at w1
      rw [coord_iff Q c1' l'] at w2
      rw [coord_iff Q l' q'] at w3
      refine ⟨?_, side.1, .inl ⟨w4, w1, w2, w3⟩⟩
      unfold Drawing.Link Drawing.Und; omega
    · rw [coord_iff Q c1' c1] at w1
      rw [coord_iff Q c1 q'] at w2
      rw [coord_iff Q q' l'] at w3
      refine ⟨?_, side.1, .inr ⟨w4, w1, w2, w3⟩⟩
      unfold Drawing.Link Drawing.Und; omega
    · exact absurd r (ne _ _ c1 q' hc1 hc2')
    · exact absurd r.symm (ne _ _ l' c1' hc2 hc1')
  · obtain ⟨c, hc, mt⟩ := k
    push Not at k'
    obtain ⟨u, r⟩ := capfib hv vx hw wx vw h h' tI sI c hc mt k' e
    exact Or.inr (Or.inl ⟨c, u, hc, mt, r⟩)
  · obtain ⟨c, hc, mt⟩ := k'
    push Not at k
    obtain ⟨u, r⟩ := capfib hw wx hv vx vw.symm h' h sI tI c hc mt k e.symm
    exact Or.inr (Or.inr (Or.inl ⟨c, u, hc, mt, r⟩))
  · push Not at k k'
    have e1 : crv d Φ ξ γ L C v z t = γ v t := drawn_off k
    have e2 : crv d Φ ξ γ L C w z' s = γ w s := drawn_off k'
    rw [e1, e2] at e
    obtain ⟨m, n, rfl, rfl, m2, n2⟩ := Z.meets v hv w hw vx wx vw t ht s hs e
    refine Or.inl ⟨m, n, rfl, rfl, (Z.cr v w m n).2 ⟨⟨hv, hw, vx, wx, vw⟩, m2, n2, ht.2, hs.2, e⟩,
      ?_, ?_⟩
    · by_contra q
      obtain ⟨f, hf, mf⟩ := other_on P h (far_two P h m2) q (t := m) (by simp)
      exact k f hf mf
    · by_contra q
      obtain ⟨f, hf, mf⟩ := other_on P' h' (far_two P' h' n2) q (t := n) (by simp)
      exact k' f hf mf

end DiskGraphs
