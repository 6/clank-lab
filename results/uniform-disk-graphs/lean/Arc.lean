/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Parity for an arc of one curve against a curve with one cap: condition 21 of a picture.
-/
import Cross

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}

theorem Scene.arc_lt (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (nv : ∀ c ∈ C, d.own c.1 ≠ v) (h' : d.Ok C w)
    {s t s' t' s₁ t₁ : ℕ}
    (free : ∀ c u, d.Cap C w z' c → d.Hit v u → s < d.pl u → d.pl u < s' → ¬ Drawing.Und c u)
    (c0 : d.Cr v w s t) (c1 : d.Cr v w s' t') (c2 : d.Cr v w s₁ t₁)
    (r0 : d.Same C w z' t) (r1 : d.Same C w z' t') (r2 : d.Same C w z' t₁)
    (l1 : s < s₁) (l2 : s₁ < s')
    (e : d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹)
    (n : d.H v s₁ * (d.H w t₁)⁻¹ ≠ d.H v s * (d.H w t)⁻¹) :
    ∃ s₂ t₂, s₂ ≠ s₁ ∧ d.Cr v w s₂ t₂ ∧ d.Same C w z' t₂ ∧ (s < s₂ ∧ s₂ < s') ∧
      d.H v s₂ * (d.H w t₂)⁻¹ = d.H v s₁ * (d.H w t₁)⁻¹ := by
  classical
  obtain ⟨⟨hv, hw, vx, wx, vw⟩, m0, n0, sL, tL, -⟩ := (Z.cr _ _ _ _).1 c0
  obtain ⟨-, m1, n1, sL', tL', -⟩ := (Z.cr _ _ _ _).1 c1
  have h : d.Ok C v := ⟨fun c hc k => absurd k (nv c hc), fun c hc _ _ k => absurd k (nv c hc),
    fun c hc _ _ k => absurd k (nv c hc), fun c hc _ _ k => absurd k (nv c hc),
    fun c hc _ k => absurd k (nv c hc)⟩
  have nc : ∀ c, ¬ d.Cap C v 0 c := fun c hc => nv c hc.1 hc.2.1
  have all : ∀ r, d.Same C v 0 r := fun r c hc k => absurd k (nv c hc)
  have cv : crv d Φ ξ γ L C v 0 = γ v := by
    funext r; exact drawn_off fun c hc => absurd hc (nc c)
  have cv' : crv' d Φ' ξ γ' L C v 0 = γ' v := by
    funext r; exact drawn_off fun c hc => absurd hc (nc c)
  have Q := Z.pos v hv vx
  have P := Z.places v hv vx
  have R := Z.lifted v hv vx
  have G' := Z.good hp hi dehn hw wx h' (z := z')
  obtain ⟨H, HH⟩ := Z.sides hp hi dehn hw wx h' z'
  set g := d.H v s * (d.H w t)⁻¹ with hg
  set g₁ := d.H v s₁ * (d.H w t₁)⁻¹ with hg₁
  -- a crossing of the record is a common point of the lifts
  have atc : ∀ {a b : ℕ}, d.Cr v w a b → d.Same C w z' b → (b : ℝ) ∈ Icc 0 (L w) ∧
      γ' v a = (d.H v a * (d.H w b)⁻¹) • crv' d Φ' ξ γ' L C w z' b := by
    intro a b k r
    obtain ⟨-, -, b2, aL, bL, -⟩ := (Z.cr _ _ _ _).1 k
    have mb : (b : ℝ) ∈ Icc 0 (L w) := ⟨Nat.cast_nonneg _, bL.le⟩
    refine ⟨mb, ?_⟩
    have := (Z.near_cr hp hi dehn hw wx h' b2 bL r).self_of_nhds.2
    rw [per_eq G'.len G'.closed' mb] at this
    rw [this]; exact Z.cr_label _ _ _ _ k
  -- the translate of the second curve through the two ends
  have avoid : ∀ r ∈ Icc 0 (L w), (g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' r ∉
      crv' d Φ' ξ γ' L C w z' '' Icc 0 (L w) := by
    rintro r hr ⟨r', hr', k⟩
    have := G'.free hp hi hr hr' k.symm
    exact n (inv_mul_eq_one.1 this)
  obtain ⟨tI, e0⟩ := atc c0 r0
  obtain ⟨tI', e1⟩ := atc c1 r1
  have a0 : g₁⁻¹ • γ' v s = (g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' t := by rw [e0, smul_smul]
  have a1 : g₁⁻¹ • γ' v s' = (g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' t' := by
    rw [e1, smul_smul, ← e]
  have same : H (g₁⁻¹ • γ' v s) ↔ H (g₁⁻¹ • γ' v s') := by
    rw [a0, a1]
    have cc : ContinuousOn (fun r => (g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' r) (Icc 0 (L w)) :=
      G'.cont'.const_smul _
    have good : ∀ r ∈ Icc 0 (L w), p ((g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' r) ∈ range i ∧
        (g₁⁻¹ * g) • crv' d Φ' ξ γ' L C w z' r ∉ crv' d Φ' ξ γ' L C w z' '' Icc 0 (L w) :=
      fun r hr => ⟨by rw [deck_proj (p := p), G'.lift r hr]; exact ⟨_, rfl⟩, avoid r hr⟩
    rcases le_total (t : ℝ) t' with q | q
    · have sub : Icc (t : ℝ) t' ⊆ Icc 0 (L w) := Icc_subset_Icc tI.1 tI'.2
      exact HH.const _ _ _ q (cc.mono sub) fun r hr => good r (sub hr)
    · have sub : Icc (t' : ℝ) t ⊆ Icc 0 (L w) := Icc_subset_Icc tI'.1 tI.2
      exact (HH.const _ _ _ q (cc.mono sub) fun r hr => good r (sub hr)).symm
  let U := (Finset.range s').filter fun r => s < r ∧ ∃ b, d.Cr v w r b ∧ d.Same C w z' b ∧
    d.H v r * (d.H w b)⁻¹ = g₁
  have mU : ∀ r, r ∈ U ↔ (s < r ∧ r < s') ∧ ∃ b, d.Cr v w r b ∧ d.Same C w z' b ∧
      d.H v r * (d.H w b)⁻¹ = g₁ := by
    intro r; simp only [U, Finset.mem_filter, Finset.mem_range]; tauto
  have s01 : (s : ℝ) ≤ s' := by exact_mod_cast (l1.trans l2).le
  have cnt := HH.count (y := γ v) (c := fun r => g₁⁻¹ • γ' v r) Q.cont (R.cont.const_smul _)
    (fun r => by beta_reduce; rw [deck_proj (p := p), R.lift]) s (U.image (Nat.cast : ℕ → ℝ)) s'
    s01 (by
      intro r hr
      obtain ⟨m, k, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨⟨k1, k2⟩, -⟩ := (mU m).1 k
      exact ⟨by exact_mod_cast k1, by exact_mod_cast k2⟩) (by
      intro r hr
      have rI : r ∈ Ico 0 (L v) := ⟨(Nat.cast_nonneg s).trans hr.1, hr.2.trans_lt sL'⟩
      rw [Finset.mem_image]
      constructor
      · rintro ⟨b, hb, k⟩
        have k' : γ' v r = g₁ • crv' d Φ' ξ γ' L C w z' b := by rw [k, smul_inv_smul]
        obtain ⟨b', hb', k2⟩ : ∃ b' ∈ Ico 0 (L w), crv' d Φ' ξ γ' L C w z' b =
            crv' d Φ' ξ γ' L C w z' b' := by
          rcases eq_or_lt_of_le hb.2 with q | q
          · exact ⟨0, ⟨le_rfl, G'.len⟩, by rw [q, G'.closed']⟩
          · exact ⟨b, ⟨hb.1, q⟩, rfl⟩
        rw [k2] at k'
        have k3 : crv d Φ ξ γ L C v 0 r = crv d Φ ξ γ L C w z' b' := by
          rw [cv]
          refine hi.injective ?_
          rw [← R.lift r, k', deck_proj (p := p), G'.lift _ (Ico_subset_Icc_self hb')]
        rcases Z.meet hv vx hw wx vw h h' rI hb' k3 with ⟨m, n', rfl, rfl, q, -, q'⟩ |
          ⟨c, u, hc, -⟩ | ⟨c, u, hc, -, hu, -, -, un, au⟩ | ⟨c, c', hc, -⟩
        · have lab : d.H v m * (d.H w n')⁻¹ = g₁ :=
            deck_free hp ((atc q q').2.symm.trans k')
          have ms : m ≠ s := by
            rintro rfl
            refine avoid _ tI ?_
            rw [← a0]
            exact ⟨_, (atc q q').1, by rw [k', inv_smul_smul]⟩
          have ms' : m ≠ s' := by
            rintro rfl
            refine avoid _ tI' ?_
            rw [← a1]
            exact ⟨_, (atc q q').1, by rw [k', inv_smul_smul]⟩
          have b1 : s ≤ m := by exact_mod_cast hr.1
          have b2 : m ≤ s' := by exact_mod_cast hr.2
          exact ⟨m, (mU m).2 ⟨⟨by omega, by omega⟩, n', q, q', lab⟩, rfl⟩
        · exact absurd hc (nc c)
        · exfalso
          have m4 := (P.mod u hu).1
          have au' := abs_le.1 au
          have b1 : s ≤ d.pl u + 1 := by
            have : (s : ℝ) ≤ d.pl u + 1 := by linarith [hr.1]
            exact_mod_cast this
          have b2 : d.pl u ≤ s' + 1 := by
            have : (d.pl u : ℝ) ≤ s' + 1 := by linarith [hr.2]
            exact_mod_cast this
          exact free c u hc hu (by omega) (by omega) un
        · exact absurd hc (nc c)
      · rintro ⟨m, k, rfl⟩
        obtain ⟨-, b, k1, k2, k3⟩ := (mU m).1 k
        refine ⟨b, (atc k1 k2).1, ?_⟩
        rw [(atc k1 k2).2, k3, inv_smul_smul]) (by
      intro r hr
      obtain ⟨m, k, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨-, b, k1, k2, k3⟩ := (mU m).1 k
      exact Z.pass_cr hp hi dehn h' k1 k2 Q.cont (Filter.Eventually.of_forall fun _ => rfl))
  have ev := cnt.1 same
  obtain ⟨r, hr, ne⟩ := other_mem ev (a := (s₁ : ℝ)) (Finset.mem_image_of_mem _
    ((mU s₁).2 ⟨⟨l1, l2⟩, t₁, c2, r2, rfl⟩))
  obtain ⟨m, k, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨k0, b, k1, k2, k3⟩ := (mU m).1 k
  exact ⟨m, b, fun q => ne (by rw [q]), k1, k2, k0, k3⟩

/-- Condition 21. -/
theorem Scene.arc_between (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (h' : d.Ok C w) {k : ℕ × ℕ}
    {s t s' t' s₁ t₁ : ℕ} (hk : ∀ c', d.Cap C w z' c' ↔ c' = k)
    (free : ∀ u, d.Hit v u → Drawing.Mid s (d.pl u) s' → ¬ Drawing.Und k u)
    (c0 : d.Cr v w s t) (c1 : d.Cr v w s' t') (c2 : d.Cr v w s₁ t₁)
    (r0 : d.Same C w z' t) (r1 : d.Same C w z' t') (r2 : d.Same C w z' t₁)
    (l : Drawing.Mid s s₁ s')
    (e : d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹)
    (n : d.H v s₁ * (d.H w t₁)⁻¹ ≠ d.H v s * (d.H w t)⁻¹) :
    ∃ s₂ t₂, s₂ ≠ s₁ ∧ d.Cr v w s₂ t₂ ∧ d.Same C w z' t₂ ∧ Drawing.Mid s s₂ s' ∧
      d.H v s₂ * (d.H w t₂)⁻¹ = d.H v s₁ * (d.H w t₁)⁻¹ := by
  classical
  have vw : v ≠ w := ((Z.cr _ _ _ _).1 c0).1.2.2.2.2
  -- only the chords of the second curve matter
  let D := C.filter fun c => d.own c.1 = w
  have mD : ∀ c, c ∈ D ↔ c ∈ C ∧ d.own c.1 = w := fun c => Finset.mem_filter
  have nv : ∀ c ∈ D, d.own c.1 ≠ v := fun c hc q => vw (q.symm.trans ((mD c).1 hc).2)
  have sm : ∀ b, d.Same D w z' b ↔ d.Same C w z' b := fun b =>
    ⟨fun q c hc hv => q c ((mD c).2 ⟨hc, hv⟩) hv, fun q c hc hv => q c ((mD c).1 hc).1 hv⟩
  have cp : ∀ c, d.Cap D w z' c → d.Cap C w z' c := fun c q =>
    ⟨((mD c).1 q.1).1, q.2.1, fun c' hc' hv => q.2.2 c' ((mD c').2 ⟨hc', hv⟩) hv⟩
  have ok : d.Ok D w :=
    { chord := fun c hc => h'.chord c ((mD c).1 hc).1
      ends := fun c hc c' hc' => h'.ends c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      place := fun c hc c' hc' => h'.place c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      pos := fun c hc c' hc' => h'.pos c ((mD c).1 hc).1 c' ((mD c').1 hc').1
      clear := fun c hc u hv hu un sv => h'.clear c ((mD c).1 hc).1 u hv hu un
        fun e he hv' => sv e ((mD e).2 ⟨he, hv'.trans hu.2⟩) hv' }
  have fr : ∀ c u, d.Cap D w z' c → d.Hit v u → Drawing.Mid s (d.pl u) s' →
      ¬ Drawing.Und c u := by
    intro c u hc hu m
    rw [(hk c).1 (cp c hc)]; exact free u hu m
  rcases l with ⟨l1, l2⟩ | ⟨l1, l2⟩
  · obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := Z.arc_lt hp hi dehn nv ok
      (fun c u hc hu q q' => fr c u hc hu (Or.inl ⟨q, q'⟩)) c0 c1 c2 ((sm _).2 r0) ((sm _).2 r1)
      ((sm _).2 r2) l1 l2 e n
    exact ⟨a, b, k1, k2, (sm _).1 k3, Or.inl k4, k5⟩
  · obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := Z.arc_lt hp hi dehn nv ok
      (fun c u hc hu q q' => fr c u hc hu (Or.inr ⟨q, q'⟩)) c1 c0 c2 ((sm _).2 r1) ((sm _).2 r0)
      ((sm _).2 r2) l1 l2 e.symm (by rw [← e]; exact n)
    exact ⟨a, b, k1, k2, (sm _).1 k3, Or.inr k4, k5⟩

end DiskGraphs
