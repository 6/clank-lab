/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Parity for the guide: conditions 18 and 19 of a picture.
-/
import Pass

open Set Topology

namespace DiskGraphs

universe u

section Congr

variable {V Λ S : Type*} [TopologicalSpace S] {d : Drawing V Λ} {C C' : Finset (ℕ × ℕ)} {v : V}
  {Ψ : ℕ → ℝ × ℝ → S} {ξ : ℕ → ℝ} {γ : ℝ → S} {L : ℝ} {z z' : ℕ}

/-- The curve of a region is determined by its caps. -/
theorem drawn_congr (P : Places d v) (h : d.Ok C v) (h' : d.Ok C' v)
    (e : ∀ c, d.Cap C v z c ↔ d.Cap C' v z' c)
    (j : ∀ c, d.Cap C v z c → (d.Ins c z ↔ d.Ins c z')) :
    drawn d Ψ ξ γ L C v z = drawn d Ψ ξ γ L C' v z' := by
  have cut : ∀ c, d.Cap C v z c → CutC d z c = CutC d z' c := by
    intro c hc
    ext t; simp only [CutC, Set.mem_setOf_eq, j c hc]
  funext t
  by_cases k : ∃ c, d.Cap C v z c ∧ t ∈ CutC d z c
  · obtain ⟨c, hc, m⟩ := k
    rw [drawn_cap P h hc m, drawn_cap P h' ((e c).1 hc) (by rw [← cut c hc]; exact m)]
    have a : d.Above c z ↔ d.Above c z' := by unfold Drawing.Above; rw [j c hc]
    have f : frac d L z c t = frac d L z' c t := by
      unfold frac
      by_cases q : d.Ins c z
      · rw [if_pos q, if_pos ((j c hc).1 q)]
      · rw [if_neg q, if_neg fun q' => q ((j c hc).2 q')]
    have sa : sg (d.Above c z) = sg (d.Above c z') := by rw [propext a]
    unfold capPath
    rw [f, sa]
    by_cases q : d.Ins c z
    · rw [if_pos q, if_pos ((j c hc).1 q)]
    · rw [if_neg q, if_neg fun q' => q ((j c hc).2 q')]
  · push Not at k
    rw [drawn_off k, drawn_off fun c hc => by rw [← cut c ((e c).2 hc)]; exact k c ((e c).2 hc)]

omit [TopologicalSpace S] in
theorem cap_same (s : d.Same C v z z') (c : ℕ × ℕ) : d.Cap C v z c ↔ d.Cap C v z' c := by
  unfold Drawing.Cap
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun e he hv n => (s e he hv).symm.trans (h3 e he hv n)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun e he hv n => (s e he hv).trans (h3 e he hv n)⟩

theorem drawn_same (P : Places d v) (h : d.Ok C v) (s : d.Same C v z z') :
    drawn d Ψ ξ γ L C v z = drawn d Ψ ξ γ L C v z' :=
  drawn_congr P h h (cap_same s) fun c hc => s c hc.1 hc.2.1

end Congr

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A hit is between the first and the last time of its curve, which then is at the hit only at
its place. -/
theorem Scene.at_hit (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x) {u : ℕ}
    (hu : d.Hit v u) : (d.pl u : ℝ) ∈ Ioo 0 (L v) ∧ γ v (d.pl u) = Φ (ξ u, 0) ∧
      γ' v (d.pl u) = d.H v (d.pl u) • Φ' (ξ u, 0) ∧
      ∀ s ∈ Icc 0 (L v), γ v s = Φ (ξ u, 0) → s = d.pl u := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have m := P.mod u hu
  have m4 : (4 : ℝ) ≤ d.pl u := by exact_mod_cast (by omega : 4 ≤ d.pl u)
  have mL := Q.place_lt u hu
  have e := (Z.fib hv vx hu (t := d.pl u) (by simp)).1
  rw [sub_self, mul_zero] at e
  refine ⟨⟨by linarith, by linarith⟩, e, (Z.lifted v hv vx).label u hu, fun s hs es => ?_⟩
  have mI : (d.pl u : ℝ) ∈ Ico 0 (L v) := ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hs.2 with r | r
  · rw [r, ← Q.closed, ← e] at es
    have := Q.inj ⟨le_rfl, Q.len⟩ mI es
    linarith
  · exact Q.inj ⟨hs.1, r⟩ mI (es.trans e.symm)

omit [T2Space S] [T2Space E] in
/-- Lifts of the given curves are periodic. -/
theorem Scene.lift_per (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p) (hv : v ∈ A)
    (t : ℝ) : γ' v (t + L v) = γ' v t := by
  by_cases vx : v = x
  · subst vx
    exact congrFun (lift_unique hp (f := fun t => γ' v (t + L v)) (g := γ' v)
      (Z.guide_cont'.comp (by fun_prop)) Z.guide_cont'
      (fun a => by beta_reduce; rw [Z.guide_lift, Z.guide_lift, Z.period v hv]) 0
      (by beta_reduce; rw [zero_add]; exact Z.guide_closed.symm)) t
  · have R := Z.lifted v hv vx
    exact congrFun (lift_unique hp (f := fun t => γ' v (t + L v)) (g := γ' v)
      (R.cont.comp (by fun_prop)) R.cont
      (fun a => by beta_reduce; rw [R.lift, R.lift, Z.period v hv]) 0
      (by beta_reduce; rw [zero_add]; exact R.closed.symm)) t

/-- The points of a lift of the guide on the lift of the curve of a region are the hits of the
region with the right label. -/
theorem Scene.guide_mem (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v)
    (g : deck p) {r : ℝ} (hr : r ∈ Icc 0 (L x)) :
    g • γ' x r ∈ crv' d Φ' ξ γ' L C v z '' Icc 0 (L v) ↔
      ∃ u, d.Hit v u ∧ d.Surv C u ∧ d.Same C v z (d.pl u) ∧ d.H v (d.pl u) = g ∧ r = ξ u := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have G := Z.good hp hi dehn hv vx h (z := z)
  constructor
  · rintro ⟨s, hs, e⟩
    have e1 : crv d Φ ξ γ L C v z s = γ x r := by
      refine hi.injective ?_
      rw [← G.lift s hs, e, deck_proj (p := p), Z.guide_lift]
    by_cases k : ∃ c, d.Cap C v z c ∧ s ∈ CutC d z c
    · -- a cap does not meet the guide
      exfalso
      obtain ⟨c, hc, m⟩ := k
      obtain ⟨X, eX, a, b, y0, y1, x0, x1⟩ := capPath_spec P Q.toTrack h ⟨hc.1, hc.2.1⟩ m hs
      have := Z.guide_only r _ (strip_mem (d.Above c z) y0 y1 x0 x1)
        (by rw [← e1, ← eX]; exact drawn_cap P h hc m)
      simp only at this
      rcases sg_cases (d.Above c z) with ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q] at this <;> linarith
    · push Not at k
      have e2 : crv d Φ ξ γ L C v z s = γ v s := drawn_off k
      obtain ⟨u, hu, ru⟩ := Z.guide_hits v hv vx r hr s (by rw [← e1, e2])
      have cu := Q.coord u hu.1
      obtain ⟨-, a2, a3, a4⟩ := Z.at_hit hv vx hu
      have su : s = d.pl u := a4 s hs (by rw [← e2, e1, ru, (Z.guide _ cu).1])
      have ms : ((ξ u, (0 : ℝ)) : ℝ × ℝ) ∈ Strip := ⟨cu, by norm_num⟩
      rcases drawn_strip P Q h hs ms (by rw [← a2, ← su]; exact e2) with
        ⟨c, hc, m, -⟩ | ⟨-, u', hu', -, qe, sm⟩
      · exact absurd m (k c hc)
      · have uu : u' = u := by
          have xe : ξ u = ξ u' := congrArg Prod.fst qe
          by_contra n
          rcases lt_or_gt_of_ne n with q | q
          · exact absurd (Q.coord_lt _ _ q hu.1) (by linarith)
          · exact absurd (Q.coord_lt _ _ q hu'.1) (by linarith)
        subst uu
        obtain ⟨sv, sa⟩ := sm (by simp)
        refine ⟨u', hu, sv, sa, ?_, ru⟩
        have e3 : crv' d Φ' ξ γ' L C v z s = γ' v s := drawn_off k
        rw [e3, su, a3, ru, (Z.guide _ cu).2] at e
        exact deck_free hp e
  · rintro ⟨u, hu, sv, sa, rfl, rfl⟩
    have cu := Q.coord u hu.1
    obtain ⟨a1, -, -, -⟩ := Z.at_hit hv vx hu
    refine ⟨d.pl u, Ioo_subset_Icc_self a1, ?_⟩
    have := (Z.near_hit hp hi dehn hv vx h hu sv sa (s := d.pl u) (by simp)).2.2
    rw [per_eq G.len G.closed' (Ioo_subset_Icc_self a1), sub_self, mul_zero] at this
    rw [this, (Z.guide _ cu).2]

/-- The sides of the curve of a region. -/
theorem Scene.sides (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v) (z : ℕ) :
    ∃ H, Sides p i (crv d Φ ξ γ L C v z '' Ico 0 (L v))
      (crv' d Φ' ξ γ' L C v z '' Icc 0 (L v)) H := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  exact sides_of hp hi dehn G.len G.cont G.inj G.closed G.cont' G.closed' G.lift

/-- Condition 18. -/
theorem Scene.guide_pair (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hx : x ∈ A) (h : d.Ok C v) {u : ℕ}
    (hu : d.Hit v u) (sv : d.Surv C u) :
    ∃ u', u' ≠ u ∧ d.Hit v u' ∧ d.Surv C u' ∧ d.Same C v (d.pl u) (d.pl u') ∧
      d.H v (d.pl u) = d.H v (d.pl u') := by
  classical
  have hv : v ∈ A := hu.2 ▸ Z.own_mem u hu.1
  have vx : v ≠ x := hu.2 ▸ Z.guide_free u hu.1
  have Q := Z.pos v hv vx
  obtain ⟨H, HH⟩ := Z.sides hp hi dehn hv vx h (d.pl u)
  let U := (Finset.range d.N).filter fun u' => d.Hit v u' ∧ d.Surv C u' ∧
    d.Same C v (d.pl u) (d.pl u') ∧ d.H v (d.pl u') = d.H v (d.pl u)
  have mU : ∀ u', u' ∈ U ↔ d.Hit v u' ∧ d.Surv C u' ∧ d.Same C v (d.pl u) (d.pl u') ∧
      d.H v (d.pl u') = d.H v (d.pl u) := by
    intro u'
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun k => k.2, fun k => ⟨k.1.1, k⟩⟩
  have L1 := Z.guide_len
  have ev := HH.even (y := γ x) (c := fun t => d.H v (d.pl u) • γ' x t) (L := L x) (by linarith)
    Z.guide_cont (Z.guide_cont'.const_smul _) (Z.period x hx)
    (fun t => by beta_reduce; rw [Z.lift_per hp hx]) (fun t => by
      beta_reduce; rw [deck_proj (p := p), Z.guide_lift]) (U.image ξ) (by
      intro t ht
      rw [Z.guide_mem hp hi dehn hv vx h _ (Ico_subset_Icc_self ht), Finset.mem_image]
      constructor
      · rintro ⟨u', a, b, c, e, rfl⟩; exact ⟨u', (mU u').2 ⟨a, b, c, e⟩, rfl⟩
      · rintro ⟨u', a, rfl⟩
        obtain ⟨a, b, c, e⟩ := (mU u').1 a
        exact ⟨u', a, b, c, e, rfl⟩) (by
      intro t ht
      obtain ⟨u', a, rfl⟩ := Finset.mem_image.1 ht
      have := Q.coord u' ((mU u').1 a).1.1
      exact ⟨this.1.le, by linarith⟩) (by
      intro t ht
      obtain ⟨u', a, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨a, b, c, -⟩ := (mU u').1 a
      exact Z.pass_guide hp hi dehn hv vx h a b c)
  obtain ⟨t, ht, ne⟩ := other_mem ev (a := ξ u) (Finset.mem_image_of_mem _
    ((mU u).2 ⟨hu, sv, fun _ _ _ => Iff.rfl, rfl⟩))
  obtain ⟨u', a, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨a, b, c, e⟩ := (mU u').1 a
  exact ⟨u', fun w => ne (by rw [w]), a, b, c, e.symm⟩

/-- Two curves that are disjoint in the drawing are disjoint. -/
theorem Scene.dj (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x) (hw : w ∈ A)
    (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) (h' : d.Ok C w) (D : d.Dj C v z w z') {t s : ℝ}
    (ht : t ∈ Ico 0 (L v)) (hs : s ∈ Ico 0 (L w)) :
    crv d Φ ξ γ L C v z t ≠ crv d Φ ξ γ L C w z' s := by
  intro e
  rcases Z.meet hv vx hw wx vw h h' ht hs e with ⟨m, n, -, -, c, s1, s2⟩ |
    ⟨c, u, hc, -, hu, sv, sa, un, -⟩ | ⟨c, u, hc, -, hu, sv, sa, un, -⟩ |
    ⟨c, c', hc, -, hc', -, l, ab, -⟩
  · exact D.arcs m n c s1 s2
  · exact D.left c u hc hu sv sa un
  · exact D.right c u hc hu sv sa un
  · exact D.caps c c' hc hc' l ab

omit [T2Space E] [LocallyPathConnectedSpace E] [T2Space S] in
/-- A covering transformation that takes a point of a lift to the same lift is trivial. -/
theorem Good.free (hp : IsCoveringMap p) (hi : IsEmbedding i) {g : ℝ → S} {g' : ℝ → E} {L : ℝ}
    (G : Good p i g g' L) {k : deck p} {t s : ℝ} (ht : t ∈ Icc 0 L) (hs : s ∈ Icc 0 L)
    (e : k • g' t = g' s) : k = 1 := by
  have e1 : g t = g s := by
    refine hi.injective ?_
    rw [← G.lift t ht, ← G.lift s hs, ← e, deck_proj (p := p)]
  have red : ∀ t ∈ Icc 0 L, ∃ t' ∈ Ico 0 L, g t = g t' ∧ g' t = g' t' := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with r | r
    · exact ⟨0, ⟨le_rfl, G.len⟩, by rw [r, G.closed], by rw [r, G.closed']⟩
    · exact ⟨t, ⟨ht.1, r⟩, rfl, rfl⟩
  obtain ⟨t', ht', a1, a2⟩ := red t ht
  obtain ⟨s', hs', b1, b2⟩ := red s hs
  have : t' = s' := G.inj ht' hs' (by rw [← a1, ← b1, e1])
  rw [a2, b2, this] at e
  exact deck_free hp (e.trans (one_smul _ _).symm)

/-- Condition 19. -/
theorem Scene.guide_between (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (h : d.Ok C v) (h' : d.Ok C w)
    {a b u : ℕ} (ha : d.Hit v a) (hb : d.Hit v b) (hu : d.Hit w u) (sa : d.Surv C a)
    (sb : d.Surv C b) (su : d.Surv C u) (sab : d.Same C v (d.pl a) (d.pl b))
    (lab : d.H v (d.pl a) = d.H v (d.pl b)) (au : a < u) (ub : u < b)
    (D : (v = w ∧ (d.Same C v (d.pl a) (d.pl u) → d.H v (d.pl u) ≠ d.H v (d.pl a))) ∨
      (v ≠ w ∧ d.Dj C v (d.pl a) w (d.pl u))) :
    ∃ u', u' ≠ u ∧ a < u' ∧ u' < b ∧ d.Hit w u' ∧ d.Surv C u' ∧
      d.Same C w (d.pl u) (d.pl u') ∧ d.H w (d.pl u) = d.H w (d.pl u') := by
  classical
  have hv : v ∈ A := ha.2 ▸ Z.own_mem a ha.1
  have vx : v ≠ x := ha.2 ▸ Z.guide_free a ha.1
  have hw : w ∈ A := hu.2 ▸ Z.own_mem u hu.1
  have wx : w ≠ x := hu.2 ▸ Z.guide_free u hu.1
  have Q := Z.pos v hv vx
  have G := Z.good hp hi dehn hv vx h (z := d.pl a)
  have G' := Z.good hp hi dehn hw wx h' (z := d.pl u)
  obtain ⟨H, HH⟩ := Z.sides hp hi dehn hw wx h' (d.pl u)
  have L1 := Z.guide_len
  have ca := Q.coord a ha.1
  have cb := Q.coord b hb.1
  let μ := d.H w (d.pl u)
  let ν := μ * (d.H v (d.pl a))⁻¹
  -- a translate of the first curve joins the ends and avoids the lift of the second
  have avoid : ∀ t ∈ Icc 0 (L v), ν • crv' d Φ' ξ γ' L C v (d.pl a) t ∉
      crv' d Φ' ξ γ' L C w (d.pl u) '' Icc 0 (L w) := by
    rintro t ht ⟨s, hs, e⟩
    have e1 : crv d Φ ξ γ L C w (d.pl u) s = crv d Φ ξ γ L C v (d.pl a) t := by
      refine hi.injective ?_
      rw [← G.lift t ht, ← G'.lift s hs, e, deck_proj (p := p)]
    have red : ∀ {g : ℝ → S} {K t : ℝ}, 0 < K → g 0 = g K → t ∈ Icc 0 K →
        ∃ t' ∈ Ico 0 K, g t = g t' := by
      intro g K t K0 gK ht
      rcases eq_or_lt_of_le ht.2 with r | r
      · exact ⟨0, ⟨le_rfl, K0⟩, by rw [r, gK]⟩
      · exact ⟨t, ⟨ht.1, r⟩, rfl⟩
    obtain ⟨t', ht', a1⟩ := red G.len G.closed ht
    obtain ⟨s', hs', b1⟩ := red G'.len G'.closed hs
    rw [a1, b1] at e1
    rcases D with ⟨vw, D⟩ | ⟨vw, D⟩
    · subst vw
      by_cases q : d.Same C v (d.pl a) (d.pl u)
      · have ee : crv' d Φ' ξ γ' L C v (d.pl u) = crv' d Φ' ξ γ' L C v (d.pl a) :=
          (drawn_same (Z.places v hv vx) h q).symm
        rw [ee] at e
        have := G.free hp hi ht hs e.symm
        exact D q (mul_inv_eq_one.1 this)
      · exact drawn_disjoint (Z.places v hv vx) Q h q ht' hs' e1.symm
    · exact Z.dj hv vx hw wx vw h h' D ht' hs' e1.symm
  -- where the guide starts and ends
  have ends : ∀ b, d.Hit v b → d.Surv C b → d.Same C v (d.pl a) (d.pl b) →
      d.H v (d.pl a) = d.H v (d.pl b) → (d.pl b : ℝ) ∈ Icc 0 (L v) ∧
      ν • crv' d Φ' ξ γ' L C v (d.pl a) (d.pl b) = μ • γ' x (ξ b) := by
    intro b hb sb sab lab
    have cb := Q.coord b hb.1
    have bI := Ioo_subset_Icc_self (Z.at_hit hv vx hb).1
    refine ⟨bI, ?_⟩
    have := (Z.near_hit hp hi dehn hv vx h hb sb sab (s := d.pl b) (by simp)).2.2
    rw [per_eq G.len G.closed' bI, sub_self, mul_zero, ← lab] at this
    rw [this, (Z.guide _ cb).2, smul_smul]
    simp only [ν, inv_mul_cancel_right]
  obtain ⟨aI, ea⟩ := ends a ha sa (fun _ _ _ => Iff.rfl) rfl
  obtain ⟨bI, eb⟩ := ends b hb sb sab lab
  have lift' : ∀ t ∈ Icc 0 (L v), p (ν • crv' d Φ' ξ γ' L C v (d.pl a) t) ∈ range i := by
    intro t ht; rw [deck_proj (p := p), G.lift t ht]; exact ⟨_, rfl⟩
  have same : H (μ • γ' x (ξ a)) ↔ H (μ • γ' x (ξ b)) := by
    rw [← ea, ← eb]
    have cc : ContinuousOn (fun t => ν • crv' d Φ' ξ γ' L C v (d.pl a) t) (Icc 0 (L v)) :=
      G.cont'.const_smul _
    rcases le_total (d.pl a : ℝ) (d.pl b) with q | q
    · have sub : Icc (d.pl a : ℝ) (d.pl b) ⊆ Icc 0 (L v) :=
        Icc_subset_Icc aI.1 bI.2
      exact HH.const _ _ _ q (cc.mono sub) fun t ht => ⟨lift' t (sub ht), avoid t (sub ht)⟩
    · have sub : Icc (d.pl b : ℝ) (d.pl a) ⊆ Icc 0 (L v) :=
        Icc_subset_Icc bI.1 aI.2
      exact (HH.const _ _ _ q (cc.mono sub) fun t ht => ⟨lift' t (sub ht), avoid t (sub ht)⟩).symm
  let U := (Finset.range d.N).filter fun u' => (a < u' ∧ u' < b) ∧ d.Hit w u' ∧ d.Surv C u' ∧
    d.Same C w (d.pl u) (d.pl u') ∧ d.H w (d.pl u') = μ
  have mU : ∀ u', u' ∈ U ↔ (a < u' ∧ u' < b) ∧ d.Hit w u' ∧ d.Surv C u' ∧
      d.Same C w (d.pl u) (d.pl u') ∧ d.H w (d.pl u') = μ := by
    intro u'
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun k => k.2, fun k => ⟨k.2.1.1, k⟩⟩
  have cnt := HH.count (y := γ x) (c := fun t => μ • γ' x t) Z.guide_cont
    (Z.guide_cont'.const_smul _) (fun t => by beta_reduce; rw [deck_proj (p := p), Z.guide_lift])
    (ξ a) (U.image ξ) (ξ b) (Q.coord_lt _ _ (au.trans ub) hb.1).le (by
      intro t ht
      obtain ⟨u', k, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨⟨k1, k2⟩, k3, -⟩ := (mU u').1 k
      exact ⟨Q.coord_lt _ _ k1 k3.1, Q.coord_lt _ _ k2 hb.1⟩) (by
      intro t ht
      rw [Z.guide_mem hp hi dehn hw wx h' _ ⟨by linarith [ht.1, ca.1], by linarith [ht.2, cb.2]⟩,
        Finset.mem_image]
      constructor
      · rintro ⟨u', k1, k2, k3, k4, rfl⟩
        refine ⟨u', (mU u').2 ⟨⟨?_, ?_⟩, k1, k2, k3, k4⟩, rfl⟩
        · by_contra q
          rcases Nat.lt_or_eq_of_le (not_lt.1 q) with q | q
          · exact absurd (Q.coord_lt _ _ q ha.1) (by linarith [ht.1])
          · refine avoid _ aI ?_
            rw [ea, Z.guide_mem hp hi dehn hw wx h' _ ⟨ca.1.le, by linarith [ca.2]⟩]
            exact ⟨u', k1, k2, k3, k4, by rw [q]⟩
        · by_contra q
          rcases Nat.lt_or_eq_of_le (not_lt.1 q) with q | q
          · exact absurd (Q.coord_lt _ _ q k1.1) (by linarith [ht.2])
          · refine avoid _ bI ?_
            rw [eb, Z.guide_mem hp hi dehn hw wx h' _ ⟨cb.1.le, by linarith [cb.2]⟩]
            exact ⟨u', k1, k2, k3, k4, by rw [q]⟩
      · rintro ⟨u', k, rfl⟩
        obtain ⟨-, k1, k2, k3, k4⟩ := (mU u').1 k
        exact ⟨u', k1, k2, k3, k4, rfl⟩) (by
      intro t ht
      obtain ⟨u', k, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, k1, k2, k3, -⟩ := (mU u').1 k
      exact Z.pass_guide hp hi dehn hw wx h' k1 k2 k3)
  have ev := cnt.1 same
  obtain ⟨t, ht, ne⟩ := other_mem ev (a := ξ u) (Finset.mem_image_of_mem _
    ((mU u).2 ⟨⟨au, ub⟩, hu, su, fun _ _ _ => Iff.rfl, rfl⟩))
  obtain ⟨u', k, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨⟨k1, k2⟩, k3, k4, k5, k6⟩ := (mU u').1 k
  exact ⟨u', fun w => ne (by rw [w]), k1, k2, k3, k4, k5, k6.symm⟩

end DiskGraphs
