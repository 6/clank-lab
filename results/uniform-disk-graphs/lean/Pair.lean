/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Condition 22 of a picture: two arcs of two original curves that close up over the 3-manifold
form an essential curve that bounds a disk.
-/
import Cuts

open Set Topology

namespace DiskGraphs

universe u

/-- Only the chords of a curve matter for it. -/
theorem alone {V Λ : Type*} {d : Drawing V Λ} {w : V} {C : Finset (ℕ × ℕ)} (h : d.Ok C w) :
    ∃ D : Finset (ℕ × ℕ), (∀ c ∈ D, d.own c.1 = w) ∧ d.Ok D w ∧
      (∀ z b, d.Same D w z b ↔ d.Same C w z b) ∧ (∀ z c, d.Cap D w z c ↔ d.Cap C w z c) ∧
      ∀ u, d.Hit w u → (d.Surv D u ↔ d.Surv C u) := by
  classical
  let D := C.filter fun c => d.own c.1 = w
  have mD : ∀ c, c ∈ D ↔ c ∈ C ∧ d.own c.1 = w := fun c => Finset.mem_filter
  have sv : ∀ u, d.Hit w u → (d.Surv D u ↔ d.Surv C u) := fun u hu =>
    ⟨fun q c hc hv => q c ((mD c).2 ⟨hc, hv.trans hu.2⟩) hv, fun q c hc hv => q c ((mD c).1 hc).1 hv⟩
  refine ⟨D, fun c hc => ((mD c).1 hc).2, ?_, fun z b =>
    ⟨fun q c hc hv => q c ((mD c).2 ⟨hc, hv⟩) hv, fun q c hc hv => q c ((mD c).1 hc).1 hv⟩,
    fun z c => ⟨fun q => ⟨((mD c).1 q.1).1, q.2.1, fun c' hc' hv => q.2.2 c' ((mD c').2 ⟨hc', hv⟩) hv⟩,
      fun q => ⟨(mD c).2 ⟨q.1, q.2.1⟩, q.2.1, fun c' hc' hv => q.2.2 c' ((mD c').1 hc').1 hv⟩⟩, sv⟩
  exact
    { chord := fun c hc => h.chord c ((mD c).1 hc).1
      ends := fun c hc c' hc' => h.ends c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      place := fun c hc c' hc' => h.place c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      pos := fun c hc c' hc' => h.pos c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      clear := fun c hc u hv hu un s => h.clear c ((mD c).1 hc).1 u hv hu un ((sv u hu).1 s) }

variable {S M E F : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ} {q : F → S}

/-- The curve of a region against an original curve. -/
theorem Scene.meet_whole (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) {t s : ℝ} (ht : t ∈ Ico 0 (L v))
    (hs : s ∈ Ico 0 (L w)) (e : crv d Φ ξ γ L C v z t = γ w s) :
    (∃ m n : ℕ, t = m ∧ s = n ∧ d.Cr v w m n ∧ d.Same C v z m) ∨
    (∃ c u, d.Cap C v z c ∧ t ∈ CutC d z c ∧ d.Hit w u ∧ Drawing.Und c u ∧
      |s - d.pl u| ≤ 1) := by
  obtain ⟨D, own, ok, sm, cp, -⟩ := alone h
  have nw : ∀ c ∈ D, d.own c.1 ≠ w := fun c hc q => vw ((own c hc).symm.trans q)
  have okw : d.Ok D w :=
    { chord := fun c hc q => absurd q (nw c hc)
      ends := fun c hc _ _ q => absurd q (nw c hc)
      place := fun c hc _ _ q => absurd q (nw c hc)
      pos := fun c hc _ _ q => absurd q (nw c hc)
      clear := fun c hc _ q => absurd q (nw c hc) }
  have e1 : crv d Φ ξ γ L D v z = crv d Φ ξ γ L C v z :=
    drawn_congr (Z.places v hv vx) ok h (cp z) fun _ _ => Iff.rfl
  have e2 : crv d Φ ξ γ L D w 0 = γ w := crv_whole nw
  rw [← e1, ← e2] at e
  rcases Z.meet hv vx hw wx vw ok okw ht hs e with ⟨m, n, a, b, c, f, -⟩ |
    ⟨c, u, a, b, k, -, -, f, g⟩ | ⟨c, -, a, -⟩ | ⟨-, c, -, -, a, -⟩
  · exact Or.inl ⟨m, n, a, b, c, (sm _ _).1 f⟩
  · exact Or.inr ⟨c, u, (cp z c).1 a, b, k, f, g⟩
  · exact absurd a.2.1 (nw c a.1)
  · exact absurd a.2.1 (nw c a.1)

omit [LocallyPathConnectedSpace F] in
/-- The closed curve made of two arcs. -/
theorem Known.pair (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (sq : Function.Surjective q)
    {s t s' t' : ℕ} (c0 : d.Cr v w s t) (c1 : d.Cr v w s' t') (ss : s < s')
    (e : d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹)
    (no : ∀ s₁ t₁, d.Cr v w s₁ t₁ → Drawing.Mid s s₁ s' → ¬ Drawing.Mid t t₁ t') :
    ∃ f : Loop S, f.Simple ∧ (i.comp f).Nullhomotopic ∧ ¬ f.Nullhomotopic ∧
      range f ⊆ γ v '' Icc s s' ∪ γ w '' {r | (t ≤ r ∧ r ≤ t') ∨ (t' ≤ r ∧ r ≤ t)} := by
  obtain ⟨⟨hv, hw, vx, wx, vw⟩, s2, t2, sL, tL, est⟩ := (Z.cr _ _ _ _).1 c0
  obtain ⟨-, s2', t2', sL', tL', est'⟩ := (Z.cr _ _ _ _).1 c1
  have Q := Z.pos v hv vx
  have Q' := Z.pos w hw wx
  have R := Z.lifted v hv vx
  have R' := Z.lifted w hw wx
  have ssR : (s : ℝ) < s' := by exact_mod_cast ss
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have t0' : (0 : ℝ) ≤ t' := Nat.cast_nonneg _
  have tt : (t : ℝ) ≠ t' := by
    intro w; exact ss.ne ((Z.cr_inj c0 c1).2 (by exact_mod_cast w))
  obtain ⟨σ, ℓ, hσ, ℓ0, ht⟩ : ∃ σ ℓ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < ℓ ∧ (t : ℝ) = t' + σ * ℓ := by
    rcases lt_or_gt_of_ne tt with q | q
    · exact ⟨-1, t' - t, Or.inr rfl, by linarith, by ring⟩
    · exact ⟨1, t - t', Or.inl rfl, by linarith, by ring⟩
  -- lifts to the universal cover of the surface
  obtain ⟨o, ho⟩ := sq (γ v s')
  obtain ⟨a, ca, a0, la⟩ := lift_line hq Q.cont s' ho
  obtain ⟨b, cb, b0, lb⟩ := lift_line hq Q'.cont t' (ho.trans est')
  let k := d.H v s * (d.H w t)⁻¹
  let τ : ℝ → ℝ := fun r => t' + σ * (r - s')
  have τin : ∀ r ∈ Icc (s' : ℝ) (s' + ℓ), ((t : ℝ) ≤ τ r ∧ τ r ≤ t') ∨ ((t' : ℝ) ≤ τ r ∧ τ r ≤ t) := by
    intro r hr
    simp only [τ]
    rcases hσ with rfl | rfl
    · right; constructor <;> linarith [hr.1, hr.2]
    · left; constructor <;> linarith [hr.1, hr.2]
  have τI : ∀ r ∈ Icc (s' : ℝ) (s' + ℓ), τ r ∈ Ico 0 (L w) := by
    intro r hr
    rcases τin r hr with q | q
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  obtain ⟨R₀, cR, R1, R2⟩ := glue_cont (a := (s : ℝ)) (b := s') (c := s' + ℓ)
    (f := fun r => (γ v r, γ' v r, a r)) (g := fun r => (γ w (τ r), k • γ' w (τ r), b (τ r)))
    ssR.le (by linarith)
    (Q.cont.prodMk (R.cont.prodMk ca)).continuousOn
    ((Q'.cont.comp (by fun_prop)).prodMk (((R'.cont.comp (by fun_prop)).const_smul k).prodMk
      (cb.comp (by fun_prop)))).continuousOn (by
        have : τ s' = t' := by simp [τ]
        beta_reduce
        rw [this, est', a0, b0, Z.cr_label _ _ _ _ c1, ← e])
  let l : ℝ := s' + ℓ - s
  have l0 : 0 < l := by simp only [l]; linarith
  have sh : ∀ r ∈ Icc 0 l, (s : ℝ) + r ∈ Icc (s : ℝ) (s' + ℓ) := fun r hr =>
    ⟨by linarith [hr.1], by have := hr.2; simp only [l] at this; linarith⟩
  have cR' : ContinuousOn (fun r => R₀ (s + r)) (Icc 0 l) :=
    cR.comp (by fun_prop) sh
  have split : ∀ r ∈ Icc (s : ℝ) (s' + ℓ),
      (r ∈ Icc (s : ℝ) s' ∧ R₀ r = (γ v r, γ' v r, a r)) ∨
      (r ∈ Ioc (s' : ℝ) (s' + ℓ) ∧ R₀ r = (γ w (τ r), k • γ' w (τ r), b (τ r))) := by
    intro r hr
    by_cases q : r ≤ s'
    · exact Or.inl ⟨⟨hr.1, q⟩, R1 ⟨hr.1, q⟩⟩
    · push Not at q; exact Or.inr ⟨⟨q, hr.2⟩, R2 ⟨q.le, hr.2⟩⟩
  have τe : τ (s' + ℓ) = t := by simp only [τ]; rw [ht]; ring
  have E0 : R₀ (s + 0) = (γ v s, γ' v s, a s) := by
    rw [add_zero]; exact R1 ⟨le_rfl, ssR.le⟩
  have El : R₀ (s + l) = (γ w t, k • γ' w t, b t) := by
    have : (s : ℝ) + l = s' + ℓ := by simp only [l]; ring
    rw [this, ← τe]; exact R2 ⟨by linarith, le_rfl⟩
  -- the two arcs meet only at their ends
  have mix : ∀ r ∈ Icc (s : ℝ) s', ∀ r' ∈ Ioo (s' : ℝ) (s' + ℓ), γ v r ≠ γ w (τ r') := by
    intro r hr r' hr' w'
    obtain ⟨m, n, m1, n1, m2, n2⟩ := Z.meets v hv w hw vx wx vw r ⟨by linarith [hr.1],
      by linarith [hr.2]⟩ _ (τI r' (Ioo_subset_Icc_self hr')) w'
    have rI : r < L v := by linarith [hr.2]
    have cr : d.Cr v w m n := (Z.cr v w m n).2 ⟨⟨hv, hw, vx, wx, vw⟩, m2, n2, by rw [← m1]; exact rI,
      by rw [← n1]; exact (τI r' (Ioo_subset_Icc_self hr')).2, by rw [← m1, ← n1]; exact w'⟩
    have nt : (n : ℝ) ≠ t ∧ (n : ℝ) ≠ t' := by
      rw [← n1]; simp only [τ]; rw [ht]
      rcases hσ with rfl | rfl <;> constructor <;> intro q <;> linarith [hr'.1, hr'.2]
    have nt1 : n ≠ t := fun q => nt.1 (by rw [q])
    have nt2 : n ≠ t' := fun q => nt.2 (by rw [q])
    have ms1 : m ≠ s := fun q => nt1 ((Z.cr_inj cr c0).1 q)
    have ms2 : m ≠ s' := fun q => nt2 ((Z.cr_inj cr c1).1 q)
    have h1 : s ≤ m := by have := hr.1; rw [m1] at this; exact_mod_cast this
    have h2 : m ≤ s' := by have := hr.2; rw [m1] at this; exact_mod_cast this
    refine no m n cr (Or.inl ⟨by omega, by omega⟩) ?_
    rcases τin r' (Ioo_subset_Icc_self hr') with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [n1] at q q'
    · have q : t ≤ n := by exact_mod_cast q
      have q' : n ≤ t' := by exact_mod_cast q'
      exact Or.inl ⟨by omega, by omega⟩
    · have q : t' ≤ n := by exact_mod_cast q
      have q' : n ≤ t := by exact_mod_cast q'
      exact Or.inr ⟨by omega, by omega⟩
  have inj : ∀ r ∈ Ico (s : ℝ) (s' + ℓ), ∀ r' ∈ Ico (s : ℝ) (s' + ℓ), (R₀ r).1 = (R₀ r').1 →
      r = r' := by
    intro r hr r' hr' q
    rcases split r (Ico_subset_Icc_self hr) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases split r' (Ico_subset_Icc_self hr') with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2] at q
    · exact Q.inj ⟨by linarith [a1.1], by linarith [a1.2]⟩ ⟨by linarith [b1.1], by linarith [b1.2]⟩ q
    · exact absurd q (mix r a1 r' ⟨b1.1, hr'.2⟩)
    · exact absurd q.symm (mix r' b1 r ⟨a1.1, hr.2⟩)
    · have := Q'.inj (τI r (Ioc_subset_Icc_self a1)) (τI r' (Ioc_subset_Icc_self b1)) q
      simp only [τ] at this
      rcases hσ with rfl | rfl <;> linarith
  have lab : γ' v s = k • γ' w t := Z.cr_label _ _ _ _ c0
  have G : Good p i (fun r => (R₀ (s + r)).1) (fun r => (R₀ (s + r)).2.1) l :=
    { len := l0
      cont := continuous_fst.comp_continuousOn cR'
      inj := by
        intro r hr r' hr' q
        have := inj (s + r) ⟨(sh r (Ico_subset_Icc_self hr)).1, by
          have := hr.2; simp only [l] at this; linarith⟩ (s + r')
          ⟨(sh r' (Ico_subset_Icc_self hr')).1, by
            have := hr'.2; simp only [l] at this; linarith⟩ q
        linarith
      closed := by beta_reduce; rw [E0, El]; exact est
      cont' := (continuous_fst.comp continuous_snd).comp_continuousOn cR'
      closed' := by beta_reduce; rw [E0, El]; exact lab
      lift := by
        intro r hr
        beta_reduce
        rcases split _ (sh r hr) with ⟨-, a2⟩ | ⟨-, a2⟩ <;> rw [a2]
        · exact R.lift _
        · change p (k • _) = _
          rw [deck_proj (p := p)]; exact R'.lift _ }
  obtain ⟨f, f1, f2, f3, f4⟩ := G.loop hp
  refine ⟨f, f2, f4, fun n => ?_, ?_⟩
  · have := null_ends hq G.len G.cont G.closed f1 n (a := fun r => (R₀ (s + r)).2.2)
      ((continuous_snd.comp continuous_snd).comp_continuousOn cR') (by
        intro r hr
        beta_reduce
        rcases split _ (sh r hr) with ⟨-, a2⟩ | ⟨-, a2⟩ <;> rw [a2]
        · exact la _
        · exact lb _)
    beta_reduce at this
    rw [E0, El] at this
    have this : b t = a s := this
    have two := K.once v hv w hw vw F q hq a b ca cb la lb ⟨⟨s, rfl⟩, t, this⟩
      ⟨⟨s', rfl⟩, t', b0.trans a0.symm⟩
    have := congrArg q two
    rw [la, la] at this
    exact ssR.ne (Q.inj ⟨s0, sL⟩ ⟨by linarith, sL'⟩ this)
  · rw [f3]
    rintro _ ⟨r, hr, rfl⟩
    beta_reduce
    rcases split _ (sh r (Ico_subset_Icc_self hr)) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a2]
    · exact Or.inl ⟨_, a1, rfl⟩
    · exact Or.inr ⟨_, τin _ (Ioc_subset_Icc_self a1), rfl⟩

omit [LocallyPathConnectedSpace F] in
/-- Condition 22. -/
theorem Known.dehn (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (dl : DiskTheorems i) (hq : IsCoveringMap q)
    (sq : Function.Surjective q) {s t s' t' : ℕ} (c0 : d.Cr v w s t) (c1 : d.Cr v w s' t')
    (ss : s ≠ s') (e : d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹)
    (no : ∀ s₁ t₁, d.Cr v w s₁ t₁ → Drawing.Mid s s₁ s' → ¬ Drawing.Mid t t₁ t') :
    ∃ y : DiskVertex i, ∀ m ∈ A, ∀ C z a, m ≠ x → m ≠ v → m ≠ w → d.Ok C m → z % 4 ≠ 0 →
      (∀ s₁ t₁, d.Cr m v s₁ t₁ → ¬ d.Same C m z s₁) →
      (∀ s₁ t₁, d.Cr m w s₁ t₁ → ¬ d.Same C m z s₁) →
      (∀ c u, d.Cap C m z c → d.Hit v u → Drawing.Mid s (d.pl u) s' → ¬ Drawing.Und c u) →
      (∀ c u, d.Cap C m z c → d.Hit w u → Drawing.Mid t (d.pl u) t' → ¬ Drawing.Und c u) →
      d.cls m C z = some a → Near (diskGraph i) y a := by
  obtain ⟨f, f1, f2, f3, f4⟩ : ∃ f : Loop S, f.Simple ∧ (i.comp f).Nullhomotopic ∧
      ¬ f.Nullhomotopic ∧ range f ⊆ γ v '' {r | ((s : ℝ) ≤ r ∧ r ≤ s') ∨ ((s' : ℝ) ≤ r ∧ r ≤ s)} ∪
        γ w '' {r | ((t : ℝ) ≤ r ∧ r ≤ t') ∨ ((t' : ℝ) ≤ r ∧ r ≤ t)} := by
    rcases lt_or_gt_of_ne ss with k | k
    · obtain ⟨f, f1, f2, f3, f4⟩ := K.pair Z hp hq sq c0 c1 k e no
      exact ⟨f, f1, f2, f3, f4.trans (union_subset_union_left _ (image_mono fun r hr => Or.inl hr))⟩
    · obtain ⟨f, f1, f2, f3, f4⟩ := K.pair Z hp hq sq c1 c0 k e.symm fun a b c m m' =>
        no a b c m.symm m'.symm
      refine ⟨f, f1, f2, f3, f4.trans (union_subset_union (image_mono fun r hr => Or.inr hr)
        (image_mono fun r hr => hr.symm))⟩
  refine ⟨Quot.mk _ ⟨f, f1, f3, dl.1 f f1 f3 f2⟩, ?_⟩
  intro m hm C z a mx mv mw h _ n1 n2 n3 n4 ha
  rw [K.cls m hm] at ha
  refine near_of_disjoint (classOf_some.2 ⟨⟨f, f1, f3, dl.1 f f1 f3 f2⟩, rfl, rfl⟩) ha
    (disjoint_left.2 ?_)
  rintro P hP ⟨r, hr, e⟩
  obtain ⟨⟨hv, hw, vx, wx, vw⟩, s2, t2, sL, tL, -⟩ := (Z.cr _ _ _ _).1 c0
  obtain ⟨-, s2', t2', sL', tL', -⟩ := (Z.cr _ _ _ _).1 c1
  -- the same argument for both arcs
  have arc : ∀ {w' : DiskVertex i} {j j' : ℕ}, w' ∈ A → w' ≠ x → m ≠ w' → j % 4 = 2 → j' % 4 = 2 →
      (j : ℝ) < L w' → (j' : ℝ) < L w' → (∀ s₁ t₁, d.Cr m w' s₁ t₁ → ¬ d.Same C m z s₁) →
      (∀ c u, d.Cap C m z c → d.Hit w' u → Drawing.Mid j (d.pl u) j' → ¬ Drawing.Und c u) →
      P ∉ γ w' '' {r | ((j : ℝ) ≤ r ∧ r ≤ j') ∨ ((j' : ℝ) ≤ r ∧ r ≤ j)} := by
    rintro w' j j' hw' wx' mw' j2 j2' jL jL' n1 n2 ⟨r', hr', e'⟩
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have j0' : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have rI : r' ∈ Ico 0 (L w') := by
      rcases hr' with q | q <;> constructor <;> linarith [q.1, q.2]
    rcases Z.meet_whole hm mx hw' wx' mw' h hr rI (e.trans e'.symm) with ⟨a, b, -, -, c, f⟩ |
      ⟨c, u, a, -, hu, un, small⟩
    · exact n1 a b c f
    · refine n2 c u a hu ?_ un
      have := ((Z.places w' hw' wx').mod u hu).1
      obtain ⟨k1, k2⟩ := abs_le.1 small
      rcases hr' with ⟨q, q'⟩ | ⟨q, q'⟩
      · have h1 : j ≤ d.pl u + 1 := by
          have : (j : ℝ) ≤ d.pl u + 1 := by linarith
          exact_mod_cast this
        have h2 : d.pl u ≤ j' + 1 := by
          have : (d.pl u : ℝ) ≤ j' + 1 := by linarith
          exact_mod_cast this
        exact Or.inl ⟨by omega, by omega⟩
      · have h1 : j' ≤ d.pl u + 1 := by
          have : (j' : ℝ) ≤ d.pl u + 1 := by linarith
          exact_mod_cast this
        have h2 : d.pl u ≤ j + 1 := by
          have : (d.pl u : ℝ) ≤ j + 1 := by linarith
          exact_mod_cast this
        exact Or.inr ⟨by omega, by omega⟩
  rcases f4 hP with k | k
  · exact arc hv vx mv s2 s2' sL sL' n1 n3 k
  · exact arc hw wx mw t2 t2' tL tL' n2 n4 k

end DiskGraphs
