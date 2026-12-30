/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Condition 23 of a picture: the disk of a trivial curve, on the surface.
-/
import Trivial

open Set Topology

namespace DiskGraphs

universe u

variable {S M E F : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ} {q : F → S} {ΦF : ℝ × ℝ → F} {U : Set S}

/-- The curve of a region as a set. -/
abbrev img (d : Drawing (DiskVertex i) (deck p)) (Φ : OpenPartialHomeomorph (ℝ × ℝ) S)
    (ξ : ℕ → ℝ) (γ : DiskVertex i → ℝ → S) (L : DiskVertex i → ℝ) (C : Finset (ℕ × ℕ))
    (v : DiskVertex i) (z : ℕ) : Set S := crv d Φ ξ γ L C v z '' Ico 0 (L v)

/-- The fiber through a hit, as a path. -/
theorem Scene.fiber (Z : Scene p i A x d Φ Φ' ξ γ γ' L) {u : ℕ} (hu : d.Hit w u) :
    ∃ f : ℝ → S, Continuous f ∧ ∀ y, |y| < 2 → f y = Φ (ξ u, y) ∧ (ξ u, y) ∈ Strip ∧
      f y = γ w (d.pl u + sg (d.up u) * y) := by
  have hw : w ∈ A := hu.2 ▸ Z.own_mem u hu.1
  have wx : w ≠ x := hu.2 ▸ Z.guide_free u hu.1
  refine ⟨fun y => γ w (d.pl u + sg (d.up u) * y), (Z.pos w hw wx).cont.comp (by fun_prop),
    fun y hy => ?_⟩
  have ss : sg (d.up u) * (sg (d.up u) * y) = y := by
    rcases sg_cases (d.up u) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] <;> ring
  have := Z.fib hw wx hu (t := d.pl u + sg (d.up u) * y) (by
    rw [add_sub_cancel_left, abs_mul, Scene.sg_abs, one_mul]; exact hy)
  rw [add_sub_cancel_left, ss] at this
  exact ⟨this.1, this.2, rfl⟩

/-- Without a cap on one side of the guide the side does not change. -/
theorem Scene.half_free (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (vw : v ≠ w) (h : d.Ok C v)
    (H : Sides (id : S → S) (id : S → S) (img d Φ ξ γ L C v z) (img d Φ ξ γ L C v z) (· ∈ U))
    {u : ℕ} (hu : d.Hit w u) {r : Prop}
    (no : ∀ c, d.Cap C v z c → Drawing.Und c u → ¬ (d.Above c z ↔ r)) :
    Φ (ξ u, sg r) ∈ U ↔ Φ (ξ u, 0) ∈ U := by
  have Q := Z.pos v hv vx
  obtain ⟨f, cf, hf⟩ := Z.fiber hu
  have bd : ∀ t ∈ Icc (0 : ℝ) 1, |sg r * t| < 2 := fun t ht => by
    rw [abs_mul, Scene.sg_abs, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
  have := H.const (fun t => f (sg r * t)) 0 1 zero_le_one (cf.comp (by fun_prop)).continuousOn
    fun t ht => ⟨⟨_, rfl⟩, fun k => by
      beta_reduce at k
      rw [(hf _ (bd t ht)).1] at k
      obtain ⟨c, hc, un, e⟩ := Z.fib_on hv vx vw h hu (bd t ht) k
      refine no c hc un ?_
      have := (Z.capH_at hv vx h hc (r := ξ u) ⟨Q.coord_lt _ _ un.1 hu.1,
        Q.coord_lt _ _ un.2 (h.chord c hc.1 hc.2.1).2.2.1.1⟩).1
      rw [← e] at this
      rcases sg_cases r with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rw [r1] at this <;>
        rcases this with ⟨a, b, -⟩ | ⟨a, b, -⟩
      · exact iff_of_true a r0
      · linarith [ht.1]
      · linarith [ht.1]
      · exact iff_of_false a r0⟩
  beta_reduce at this
  rw [mul_zero, mul_one, (hf 0 (by norm_num)).1, (hf _ (by rw [Scene.sg_abs]; norm_num)).1] at this
  exact this.symm

/-- With one cap on that side it changes. -/
theorem Scene.half_one (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (vw : v ≠ w) (h : d.Ok C v)
    (H : Sides (id : S → S) (id : S → S) (img d Φ ξ γ L C v z) (img d Φ ξ γ L C v z) (· ∈ U))
    {u : ℕ} (hu : d.Hit w u) {r : Prop} {c : ℕ × ℕ} (hc : d.Cap C v z c) (un : Drawing.Und c u)
    (ar : d.Above c z ↔ r)
    (no : ∀ c', d.Cap C v z c' → Drawing.Und c' u → (d.Above c' z ↔ r) → c' = c) :
    Φ (ξ u, sg r) ∈ U ↔ ¬ Φ (ξ u, 0) ∈ U := by
  have Q := Z.pos v hv vx
  obtain ⟨f, cf, hf⟩ := Z.fiber hu
  have bd : ∀ t ∈ Icc (0 : ℝ) 1, |sg r * t| < 2 := fun t ht => by
    rw [abs_mul, Scene.sg_abs, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
  have cd : ∀ {c}, d.Cap C v z c → Drawing.Und c u → ξ u ∈ Ioo (ξ c.1) (ξ c.2) := fun hc un =>
    ⟨Q.coord_lt _ _ un.1 hu.1, Q.coord_lt _ _ un.2 (h.chord _ hc.1 hc.2.1).2.2.1.1⟩
  obtain ⟨s1, s₀, hs, ms, es⟩ := Z.capH_at hv vx h hc (cd hc un)
  have rr : sg r * sg r = 1 := by rcases sg_cases r with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] <;> norm_num
  let t₀ := sg r * capH d ξ z c (ξ u)
  have back : sg r * t₀ = capH d ξ z c (ξ u) := by
    simp only [t₀]; rw [← mul_assoc, rr, one_mul]
  have t01 : 0 < t₀ ∧ t₀ < 1 := by
    simp only [t₀]
    rcases sg_cases r with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rw [r1] <;>
      rcases s1 with ⟨a, b, b'⟩ | ⟨a, b, b'⟩
    · constructor <;> linarith
    · exact absurd (ar.2 r0) a
    · exact absurd (ar.1 a) r0
    · constructor <;> linarith
  have fb : ∀ᶠ s in 𝓝 t₀, (ξ u, sg r * s) ∈ Strip ∧ f (sg r * s) = Φ (ξ u, sg r * s) := by
    filter_upwards [Ioo_mem_nhds t01.1 t01.2] with s hs
    have := hf _ (bd s (Ioo_subset_Icc_self hs))
    exact ⟨this.2.1, this.1⟩
  have cy : Continuous fun t => f (sg r * t) := cf.comp (by fun_prop)
  have ps : Pass (img d Φ ξ γ L C v z) (fun t => f (sg r * t)) t₀ := by
    refine Z.pass_cap hp hi dehn hv vx h hc hs ms cy (f := fun s => (ξ u, sg r * s)) fb ?_
      ⟨1, one_pos, fun s _ s' _ e => ?_⟩
    · rw [es]; beta_reduce
      rw [(hf _ (bd t₀ ⟨t01.1.le, t01.2.le⟩)).1, back]
    · beta_reduce at e
      have : sg r * s = sg r * s' := by simpa using e
      have := congrArg (fun a => sg r * a) this
      beta_reduce at this
      rwa [← mul_assoc, ← mul_assoc, rr, one_mul, one_mul] at this
  have := H.count cy cy (fun _ => rfl) 0 {t₀} 1 zero_le_one
    (fun t ht => by rw [Finset.mem_singleton.1 ht]; exact t01) (fun t ht => by
      rw [Finset.mem_singleton]
      constructor
      · intro k
        beta_reduce at k
        rw [(hf _ (bd t ht)).1] at k
        obtain ⟨c', hc', un', e⟩ := Z.fib_on hv vx vw h hu (bd t ht) k
        have s2 := (Z.capH_at hv vx h hc' (cd hc' un')).1
        rw [← e] at s2
        have : c' = c := by
          refine no c' hc' un' ?_
          rcases sg_cases r with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rw [r1] at s2 <;>
            rcases s2 with ⟨a, b, -⟩ | ⟨a, b, -⟩
          · exact iff_of_true a r0
          · linarith [ht.1]
          · linarith [ht.1]
          · exact iff_of_false a r0
        subst this
        change t = sg r * _
        rw [← e, ← mul_assoc, rr, one_mul]
      · rintro rfl
        exact ⟨s₀, hs, by
          rw [es]; beta_reduce
          rw [(hf _ (bd t₀ ⟨t01.1.le, t01.2.le⟩)).1, back]⟩)
    (fun t ht => by rw [Finset.mem_singleton.1 ht]; exact ps)
  beta_reduce at this
  rw [mul_zero, mul_one, (hf 0 (by norm_num)).1, (hf _ (by rw [Scene.sg_abs]; norm_num)).1,
    Finset.card_singleton] at this
  have : ¬ (Φ (ξ u, 0) ∈ U ↔ Φ (ξ u, sg r) ∈ U) := fun k => by
    have := this.1 k; exact absurd this (by decide)
  tauto

/-- Condition 23. -/
theorem Known.disk (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i) (tb : TrivialBounds S)
    (hx : x ∈ A) (hq : IsCoveringMap q) (sq : Function.Surjective q)
    (cF : ContinuousOn ΦF Strip) (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (h : d.Ok C v)
    (hn : d.cls v C z = none) : ∃ X W, d.Disk C v z X W := by
  have capA : ∀ c, d.Cap C v z c → v ∈ A := fun c hc =>
    (h.chord c hc.1 hc.2.1).2.1.2 ▸ Z.own_mem _ (h.chord c hc.1 hc.2.1).2.1.1
  by_cases hv : v ∈ A
  swap
  · refine ⟨fun _ => False, fun _ _ => False, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun _ _ _ _ _ _ _ _ => Iff.rfl
    · exact fun _ _ _ _ _ _ => Iff.rfl
    · exact fun _ _ _ _ _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact fun _ _ _ _ _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact fun _ _ c _ _ hc => absurd (capA c hc) hv
    · exact fun _ _ c _ _ hc => absurd (capA c hc) hv
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ k => k.elim
    · exact fun _ _ _ c _ _ _ _ _ _ _ hc => absurd (capA c hc) hv
  by_cases vx : v = x
  · subst vx
    rw [K.whole hv (Z.no_chord h)] at hn; cases hn
  have Q := Z.pos v hv vx
  have G := Z.good hp hi dehn hv vx h (z := z)
  obtain ⟨g, g1, g2, g3, g4⟩ := G.loop hp
  rw [K.cls v hv, ← g3, class_none dehn g2 g4] at hn
  obtain ⟨U, IU⟩ := inside_of (tb g g2 hn)
  obtain ⟨σ, cσ, lσ⟩ := IU.lift F q hq sq
  have H := IU.sides
  have sub := IU.sub
  rw [g3] at H sub
  have mem : ∀ {u : ℕ}, u < d.N → d.own u ∈ A ∧ d.own u ≠ x := fun hu =>
    ⟨Z.own_mem _ hu, Z.guide_free _ hu⟩
  -- along a curve
  have run : ∀ {w : DiskVertex i}, w ∈ A → w ≠ x → ∀ {a b : ℝ}, a ≤ b →
      (∀ e ∈ Icc a b, γ w e ∉ img d Φ ξ γ L C v z) → (γ w a ∈ U ↔ γ w b ∈ U) :=
    fun hw wx a b ab k => H.const _ a b ab (Z.pos _ hw wx).cont.continuousOn
      fun e he => ⟨⟨_, rfl⟩, k e he⟩
  -- along the guide
  have seg : ∀ {a b : ℕ}, a < d.N → b < d.N → d.own a ≠ v → d.own b ≠ v →
      (∀ y, Drawing.Mid a y b → d.Hit v y → d.Surv C y → ¬ d.Same C v z (d.pl y)) →
      ∀ r ∈ uIcc (ξ a) (ξ b), Φ (r, 0) ∈ U ↔ Φ (ξ a, 0) ∈ U := by
    intro a b ha hb na nb no r hr
    have m1 := Q.coord a ha
    have m2 := Q.coord b hb
    have ins : ∀ r ∈ uIcc (ξ a) (ξ b), r ∈ Ioo (0 : ℝ) 1 := by
      intro r hr
      rcases le_total (ξ a) (ξ b) with k | k
      · rw [uIcc_of_le k] at hr; exact ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
      · rw [uIcc_of_ge k] at hr; exact ⟨m2.1.trans_le hr.1, hr.2.trans_lt m1.2⟩
    have lt : ∀ {a b : ℕ}, a < d.N → b < d.N → ξ a ≤ ξ b → a ≠ b → a < b := by
      intro a b ha hb l n
      by_contra k
      have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 k) n.symm) ha
      linarith
    have off : ∀ r ∈ uIcc (ξ a) (ξ b), γ x r ∉ img d Φ ξ γ L C v z := by
      rintro r hr ⟨t, ht, e⟩
      rw [(Z.guide r (ins r hr)).1] at e
      rcases drawn_strip (Z.places v hv vx) Q h (Ico_subset_Icc_self ht) (mid_strip (ins r hr)) e
        with ⟨c, -, -, -, -, -, k, -⟩ | ⟨-, y, hy, -, qe, sm⟩
      · simp only [abs_zero] at k; linarith
      · have ry : r = ξ y := congrArg Prod.fst qe
        obtain ⟨sv, sa⟩ := sm (by norm_num)
        subst ry
        have ya : y ≠ a := by rintro rfl; exact na hy.2
        have yb : y ≠ b := by rintro rfl; exact nb hy.2
        refine no y ?_ hy sv sa
        rcases le_total (ξ a) (ξ b) with k | k
        · rw [uIcc_of_le k] at hr
          exact Or.inl ⟨lt ha hy.1 hr.1 ya.symm, lt hy.1 hb hr.2 yb⟩
        · rw [uIcc_of_ge k] at hr
          exact Or.inr ⟨lt hb hy.1 hr.1 yb.symm, lt hy.1 ha hr.2 ya⟩
    have conv : ∀ {r r'}, r ≤ r' → r ∈ uIcc (ξ a) (ξ b) → r' ∈ uIcc (ξ a) (ξ b) →
        (γ x r ∈ U ↔ γ x r' ∈ U) := fun rr hr hr' =>
      H.const _ _ _ rr Z.guide_cont.continuousOn fun e he =>
        ⟨⟨_, rfl⟩, off e (OrdConnected.out ordConnected_uIcc hr hr' he)⟩
    rw [← (Z.guide r (ins r hr)).1, ← (Z.guide _ m1).1]
    rcases le_total r (ξ a) with k | k
    · exact conv k hr left_mem_uIcc
    · exact (conv k left_mem_uIcc hr).symm
  -- the places next to a hit
  have big : ∀ {w : DiskVertex i} {u : ℕ}, d.Hit w u → 4 ≤ d.pl u ∧ (d.pl u : ℝ) + 2 ≤ L w := by
    intro w u hu
    obtain ⟨hw, wx⟩ := mem hu.1
    rw [hu.2] at hw wx
    have := (Z.places w hw wx).mod u hu
    exact ⟨by omega, (Z.pos w hw wx).place_lt u hu⟩
  let W : DiskVertex i → ℕ → Prop := fun w t => w ∈ A ∧ w ≠ x ∧ γ w (min (t : ℝ) (L w)) ∈ U
  have Wh : ∀ {w : DiskVertex i} {u : ℕ}, d.Hit w u →
      (W w (d.pl u + 1) ↔ Φ (ξ u, sg (d.up u)) ∈ U) ∧
      (W w (d.pl u - 1) ↔ Φ (ξ u, -sg (d.up u)) ∈ U) := by
    intro w u hu
    obtain ⟨hw, wx⟩ := mem hu.1
    rw [hu.2] at hw wx
    obtain ⟨b1, b2⟩ := big hu
    have c1 : ((d.pl u + 1 : ℕ) : ℝ) = d.pl u + 1 := by push_cast; ring
    have c2 : ((d.pl u - 1 : ℕ) : ℝ) = d.pl u - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have f1 := (Z.fib hw wx hu (t := (d.pl u : ℝ) + 1) (by norm_num)).1
    have f2 := (Z.fib hw wx hu (t := (d.pl u : ℝ) - 1) (by norm_num)).1
    have e1 : (d.pl u : ℝ) + 1 - d.pl u = 1 := by ring
    have e2 : (d.pl u : ℝ) - 1 - d.pl u = -1 := by ring
    rw [e1, mul_one] at f1
    rw [e2, mul_neg, mul_one] at f2
    constructor
    · simp only [W]; rw [c1, min_eq_left (by linarith), f1]; tauto
    · simp only [W]; rw [c2, min_eq_left (by linarith), f2]; tauto
  have up1 : ∀ {r : Prop}, r → sg r = 1 := fun hr => by
    rcases sg_cases _ with ⟨-, k⟩ | ⟨k, -⟩; exacts [k, absurd hr k]
  have dn1 : ∀ {r : Prop}, ¬ r → sg r = -1 := fun hr => by
    rcases sg_cases _ with ⟨k, -⟩ | ⟨-, k⟩; exacts [absurd k hr, k]
  -- where the curve `w` meets the trivial curve between two hits
  have between : ∀ {w : DiskVertex i} {a b : ℕ}, w ≠ v → d.Hit w a → d.Hit w b →
      (∀ u, d.Hit w u → d.pl a < d.pl u → d.pl u < d.pl b → ∀ c, d.Cap C v z c →
        ¬ Drawing.Und c u) →
      (∀ s t, d.Cr v w s t → d.pl a < t → t < d.pl b → ¬ d.Same C v z s) →
      ∀ e ∈ Icc (d.pl a : ℝ) (d.pl b), γ w e ∈ img d Φ ξ γ L C v z →
        ∃ c u, (u = a ∨ u = b) ∧ d.Cap C v z c ∧ Drawing.Und c u ∧ |e - d.pl u| < 1 ∧
          sg (d.up u) * (e - d.pl u) = capH d ξ z c (ξ u) := by
    intro w a b wv ha hb n1 n2 e he k
    obtain ⟨hw, wx⟩ := mem ha.1
    rw [ha.2] at hw wx
    have P' := Z.places w hw wx
    have m1 := (P'.mod a ha).1
    have m2 := (P'.mod b hb).1
    obtain ⟨-, b2⟩ := big hb
    have a0 : (0 : ℝ) ≤ d.pl a := Nat.cast_nonneg _
    rcases Z.whole_on hv vx hw wx wv.symm h ⟨a0.trans he.1, by linarith [he.2]⟩ k with
      ⟨m, n, rfl, c, s⟩ | ⟨c, u, hc, hu, un, small, y⟩
    · have n4 := ((Z.cr _ _ _ _).1 c).2.2.1
      have k1 : d.pl a ≤ n := by exact_mod_cast he.1
      have k2 : n ≤ d.pl b := by exact_mod_cast he.2
      exact absurd s (n2 m n c (by omega) (by omega))
    · refine ⟨c, u, ?_, hc, un, small, y⟩
      have m3 := (P'.mod u hu).1
      obtain ⟨s1, s2⟩ := abs_lt.1 small
      have k1 : d.pl a < d.pl u + 1 := by
        have : (d.pl a : ℝ) < d.pl u + 1 := by linarith [he.1]
        exact_mod_cast this
      have k2 : d.pl u < d.pl b + 1 := by
        have : (d.pl u : ℝ) < d.pl b + 1 := by linarith [he.2]
        exact_mod_cast this
      by_contra no
      push Not at no
      have q1 : d.pl u ≠ d.pl a := fun q => no.1 (P'.inj _ _ hu ha q)
      have q2 : d.pl u ≠ d.pl b := fun q => no.2 (P'.inj _ _ hu hb q)
      exact n1 u hu (by omega) (by omega) c hc un
  have cd : ∀ {c u}, d.Cap C v z c → u < d.N → Drawing.Und c u → ξ u ∈ Ioo (ξ c.1) (ξ c.2) :=
    fun hc hu un => ⟨Q.coord_lt _ _ un.1 hu, Q.coord_lt _ _ un.2 (h.chord _ hc.1 hc.2.1).2.2.1.1⟩
  have val : ∀ {c u}, d.Cap C v z c → u < d.N → Drawing.Und c u → ∀ {r : Prop},
      (((d.Above c z ↔ r) → 1 / 2 < sg r * capH d ξ z c (ξ u) ∧ sg r * capH d ξ z c (ξ u) < 1) ∧
      (¬ (d.Above c z ↔ r) →
        sg r * capH d ξ z c (ξ u) < -(1 / 2) ∧ -1 < sg r * capH d ξ z c (ξ u))) := by
    intro c u hc hu un r
    have := (Z.capH_at hv vx h hc (cd hc hu un)).1
    rcases sg_cases r with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rw [r1] <;>
      rcases this with ⟨a, b, b'⟩ | ⟨a, b, b'⟩ <;>
      refine ⟨fun k => ?_, fun k => ?_⟩ <;>
      first
        | (exfalso; tauto)
        | (constructor <;> linarith)
  have sq1 : ∀ (r : Prop) (a : ℝ), sg r * (sg r * a) = a := fun r a => by
    rcases sg_cases r with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] <;> ring
  refine ⟨fun u => Φ (ξ u, 0) ∈ U, W, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- guide
    intro u u' hu hu' n n' uu no
    exact (seg hu hu' n n' (fun y my => by
      rcases my with ⟨a, b⟩ | ⟨a, b⟩
      · exact no y a b
      · omega) (ξ u') right_mem_uIcc).symm
  · -- move
    intro w t wv ot n1 n2
    by_cases hw : w ∈ A ∧ w ≠ x
    swap
    · exact iff_of_false (fun k => hw ⟨k.1, k.2.1⟩) (fun k => hw ⟨k.1, k.2.1⟩)
    obtain ⟨hw, wx⟩ := hw
    have Q' := Z.pos w hw wx
    have := H.const (fun e => γ w (min e (L w))) t (t + 2 : ℕ) (by push_cast; linarith)
      (Q'.cont.comp (by fun_prop)).continuousOn fun e he => ⟨⟨_, rfl⟩, fun k => by
        have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        have he2 : e ≤ t + 2 := by have := he.2; push_cast at this; exact this
        rcases Z.whole_on hv vx hw wx wv.symm h
          ⟨le_min (t0.trans he.1) Q'.len.le, min_le_right _ _⟩ k with
          ⟨m, n, e1, c, s⟩ | ⟨c, u, hc, hu, un, small, -⟩
        · obtain ⟨-, -, n4, -, nL, -⟩ := (Z.cr _ _ _ _).1 c
          have ee : e = n := by
            rcases min_choice e (L w) with k | k <;> rw [k] at e1
            · exact e1
            · linarith
          have k1 : t ≤ n := by have := he.1; rw [ee] at this; exact_mod_cast this
          have k2 : n ≤ t + 2 := by rw [ee] at he2; exact_mod_cast he2
          have : n = t + 1 := by omega
          subst this
          exact n2 m c s
        · obtain ⟨-, b2⟩ := big hu
          obtain ⟨s1, s2⟩ := abs_lt.1 small
          have ee : min e (L w) = e := by
            rcases min_choice e (L w) with k | k
            · exact k
            · rw [k] at s2; linarith
          rw [ee] at s1 s2
          have k1 : t < d.pl u + 1 := by
            have : (t : ℝ) < d.pl u + 1 := by linarith [he.1]
            exact_mod_cast this
          have k2 : d.pl u < t + 3 := by
            have : (d.pl u : ℝ) < t + 3 := by linarith
            exact_mod_cast this
          have := ((Z.places w hw wx).mod u hu).1
          exact n1 u hu (by omega)⟩
    exact ⟨fun k => ⟨hw, wx, this.1 k.2.2⟩, fun k => ⟨hw, wx, this.2 k.2.2⟩⟩
  · -- free, above
    intro w u wv hu no
    have := Z.half_free hv vx wv.symm h H hu (r := True) (fun c hc un k => no c hc un (k.2 trivial))
    rw [up1 trivial] at this
    refine ⟨fun k => (Wh hu).1.trans ?_, fun k => (Wh hu).2.trans ?_⟩
    · rw [up1 k]; exact this
    · rw [dn1 k, neg_neg]; exact this
  · -- free, below
    intro w u wv hu no
    have := Z.half_free hv vx wv.symm h H hu (r := False) (fun c hc un k => k.1 (no c hc un))
    rw [dn1 not_false] at this
    refine ⟨fun k => (Wh hu).2.trans ?_, fun k => (Wh hu).1.trans ?_⟩
    · rw [up1 k]; exact this
    · rw [dn1 k]; exact this
  · -- one, above
    intro w u c wv hu hc un ab no
    have := Z.half_one hp hi dehn hv vx wv.symm h H hu (r := True) hc un (iff_of_true ab trivial)
      (fun c' hc' un' k => no c' hc' un' (k.2 trivial))
    rw [up1 trivial] at this
    refine ⟨fun k => (Wh hu).1.trans ?_, fun k => (Wh hu).2.trans ?_⟩
    · rw [up1 k]; exact this
    · rw [dn1 k, neg_neg]; exact this
  · -- one, below
    intro w u c wv hu hc un ab no
    have := Z.half_one hp hi dehn hv vx wv.symm h H hu (r := False) hc un (iff_of_false ab id)
      (fun c' hc' un' k => no c' hc' un' (fun a => k.1 a))
    rw [dn1 not_false] at this
    refine ⟨fun k => (Wh hu).2.trans ?_, fun k => (Wh hu).1.trans ?_⟩
    · rw [up1 k]; exact this
    · rw [dn1 k]; exact this
  · -- a part of the guide
    intro w a b wv ha hb ab _ n1 n2 k1 k2 Xa Xb no
    obtain ⟨hw, wx⟩ := mem ha.1
    rw [ha.2] at hw wx
    have abR : (d.pl a : ℝ) ≤ d.pl b := by exact_mod_cast ab.le
    have off : ∀ e ∈ Icc (d.pl a : ℝ) (d.pl b), γ w e ∉ img d Φ ξ γ L C v z := by
      intro e he k
      obtain ⟨c, u, hu, hc, un, -, y⟩ := between wv ha hb n1 n2 e he k
      have y' := congrArg (fun a => sg (d.up u) * a) y
      beta_reduce at y'
      rw [sq1] at y'
      rcases hu with rfl | rfl
      · have := ((val hc ha.1 un (r := d.up u)).2 (k1 c hc un)).1
        linarith [he.1]
      · have := ((val hc hb.1 un (r := d.up u)).1 (k2 c hc un)).1
        linarith [he.2]
    have wa : γ w (d.pl a) = Φ (ξ a, 0) := (Z.at_hit hw wx ha).2.1
    refine K.no_disk Z hx hq cF lF hw wx cσ lσ ha hb (by rintro rfl; omega) (η := fun _ => 0)
      continuous_const abR (by simp) (by simp) (by simp) (by simp) (fun e he => ?_)
      (fun _ _ => by simp) (fun r hr => ?_)
    · refine (run hw wx he.1 fun e' he' => off e' ⟨he'.1, he'.2.trans he.2⟩).1 ?_
      rw [wa]; exact Xa
    · exact (seg ha.1 hb.1 (fun k => wv (ha.2.symm.trans k)) (fun k => wv (hb.2.symm.trans k))
        no r hr).2 Xa
  · -- a part of a cap
    intro w a b c wv ha hb ab inW n1 n2 hc ua ub ka kb u1 u2
    obtain ⟨hw, wx⟩ := mem ha.1
    rw [ha.2] at hw wx
    have m1 := ((Z.places w hw wx).mod a ha).1
    have m2 := ((Z.places w hw wx).mod b hb).1
    have gap : (d.pl a : ℝ) + 4 ≤ d.pl b := by exact_mod_cast (by omega : d.pl a + 4 ≤ d.pl b)
    obtain ⟨-, b2⟩ := big hb
    have va := (val hc ha.1 ua (r := d.up a)).1 ka
    have vb := (val hc hb.1 ub (r := d.up b)).2 kb
    let e₁ : ℝ := d.pl a + sg (d.up a) * capH d ξ z c (ξ a)
    let e₂ : ℝ := d.pl b + sg (d.up b) * capH d ξ z c (ξ b)
    have d1 : e₁ - d.pl a = sg (d.up a) * capH d ξ z c (ξ a) := by simp only [e₁]; ring
    have d2 : e₂ - d.pl b = sg (d.up b) * capH d ξ z c (ξ b) := by simp only [e₂]; ring
    have onU : ∀ r ∈ Ioo (ξ c.1) (ξ c.2), Φ (r, capH d ξ z c r) ∈ U := by
      intro r hr
      obtain ⟨-, t, ht, -, e⟩ := Z.capH_at hv vx h hc hr
      exact sub ⟨t, ht, e⟩
    have i1 := cd hc ha.1 ua
    have i2 := cd hc hb.1 ub
    have inside : ∀ r ∈ uIcc (ξ a) (ξ b), r ∈ Ioo (ξ c.1) (ξ c.2) := fun r hr =>
      OrdConnected.out (ordConnected_Ioo) i1 i2 |> fun k => by
        rcases le_total (ξ a) (ξ b) with l | l
        · rw [uIcc_of_le l] at hr; exact ⟨i1.1.trans_le hr.1, hr.2.trans_lt i2.2⟩
        · rw [uIcc_of_ge l] at hr; exact ⟨i2.1.trans_le hr.1, hr.2.trans_lt i1.2⟩
    have off : ∀ e ∈ Ioo e₁ e₂, γ w e ∉ img d Φ ξ γ L C v z := by
      intro e he k
      obtain ⟨c', u, hu, hc', un, small, y⟩ := between wv ha hb n1 n2 e
        ⟨by linarith [he.1], by linarith [he.2]⟩ k
      have y' := congrArg (fun a => sg (d.up u) * a) y
      beta_reduce at y'
      rw [sq1] at y'
      obtain ⟨s1, s2⟩ := abs_lt.1 small
      rcases hu with rfl | rfl
      · by_cases k : d.Above c' z ↔ d.up u
        · have := u1 c' hc' un k
          subst this
          linarith [he.1]
        · linarith [((val hc' ha.1 un (r := d.up u)).2 k).1, he.1]
      · by_cases k : d.Above c' z ↔ d.up u
        · linarith [((val hc' hb.1 un (r := d.up u)).1 k).1, he.2]
        · have := u2 c' hc' un k
          subst this
          linarith [he.2]
    have mid1 : γ w (d.pl a + 1) ∈ U := by
      have := (inW (d.pl a + 1) (by omega) (by omega) (by omega)).2.2
      push_cast at this
      rwa [min_eq_left (by linarith)] at this
    refine K.no_disk Z hx hq cF lF hw wx cσ lσ ha hb (by rintro rfl; omega)
      (η := capH d ξ z c) (capH_cont c) (e₁ := e₁) (e₂ := e₂) (by linarith)
      (by rw [d1, sq1]) (by rw [d2, sq1])
      (by rw [d1, abs_lt]; constructor <;> linarith) (by rw [d2, abs_lt]; constructor <;> linarith)
      (fun e he => ?_) (fun r hr => ?_) (fun r hr => onU r (inside r hr))
    · rcases eq_or_lt_of_le he.1 with k | k
      · rw [← k, (Z.fib hw wx ha (by rw [d1, abs_lt]; constructor <;> linarith)).1, d1, sq1]
        exact onU _ i1
      rcases eq_or_lt_of_le he.2 with k' | k'
      · rw [k', (Z.fib hw wx hb (by rw [d2, abs_lt]; constructor <;> linarith)).1, d2, sq1]
        exact onU _ i2
      rcases le_total e (d.pl a + 1) with l | l
      · exact (run hw wx l fun e' he' => off e' ⟨k.trans_le he'.1, by linarith [he'.2]⟩).2 mid1
      · exact (run hw wx l fun e' he' => off e' ⟨by linarith [he'.1], he'.2.trans_lt k'⟩).1 mid1
    · have := (Z.capH_at hv vx h hc (inside r hr)).1
      rw [abs_lt]
      rcases this with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> constructor <;> linarith

end DiskGraphs
