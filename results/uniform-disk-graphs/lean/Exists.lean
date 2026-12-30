/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A finite family of curves in general position gives a scene.
-/
import Guided
import Turn
import Scene

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V}

/-- The curves other than the guide. -/
abbrev Others (A : Finset V) (x : V) := {v : V // v ∈ A ∧ v ≠ x}

theorem exists_scene (hp : IsCoveringMap p) (sp : Function.Surjective p) (hi : IsEmbedding i)
    (dehn : DiskTheorems i) (hx : x ∈ A) (c : V → Loop S) (sc : ∀ v ∈ A, (c v).Simple)
    (fl : ∀ v ∈ A, ∀ t, FlatAt (range (c v)) (c v t))
    (tr : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Transverse (c v) (c w))
    (triple : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, u ≠ v → v ≠ w → u ≠ w → ∀ P,
      ¬ (P ∈ range (c u) ∧ P ∈ range (c v) ∧ P ∈ range (c w)))
    (es : ∀ v ∈ A, ¬ (c v).Nullhomotopic) (nl : ∀ v ∈ A, (i.comp (c v)).Nullhomotopic) :
    ∃ (N : ℕ) (own : ℕ → V) (pl : ℕ → ℕ) (up : ℕ → Prop) (H : V → ℕ → deck p)
      (Cr : V → V → ℕ → ℕ → Prop) (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) (Φ' : ℝ × ℝ → E)
      (ξ : ℕ → ℝ) (γ : V → ℝ → S) (γ' : V → ℝ → E) (L : V → ℝ),
      (∀ v ∈ A, Turn (γ v) (L v) (c v)) ∧
      ∀ cls, Scene p i A x ⟨N, own, pl, up, H, Cr, cls⟩ Φ Φ' ξ γ γ' L := by
  classical
  have meetfin : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → (range (c v) ∩ range (c w)).Finite := by
    intro v hv w hw vw
    refine ((tr v hv w hw vw).1.image fun q => c v q.1).subset ?_
    rintro P ⟨⟨s, rfl⟩, t, ht⟩
    exact ⟨(s, t), ht.symm, rfl⟩
  -- the other points of a curve that lie on curves of the family
  let X : Others A x → Set S := fun w =>
    {P | P ∈ range (c w) ∧ ∃ v ∈ A, v ≠ x ∧ v ≠ w ∧ P ∈ range (c v)}
  have fX : ∀ w, (X w).Finite := by
    intro w
    have : (⋃ v ∈ (A.filter fun v : V => v ≠ (w : V)), range (c w) ∩ range (c v)).Finite := by
      refine Finite.biUnion (Finset.finite_toSet _) fun v hv => ?_
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
      exact meetfin w w.2.1 v a (Ne.symm b)
    refine this.subset ?_
    rintro P ⟨h1, v, hv, -, vw, h2⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv, vw⟩)) ⟨h1, h2⟩
  haveI : Finite (Others A x) := (A.finite_toSet.subset fun v hv => hv.1).to_subtype
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have inf : ∀ v ∈ A, (range (c v)).Infinite := by
    intro v hv
    have : Infinite UnitAddCircle := by
      refine Set.infinite_univ_iff.1 ?_
      rw [← AddCircle.coe_image_Ico_eq (1 : ℝ) 0]
      refine (Ico_infinite (by norm_num)).image fun a ha b hb e =>
        (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).1 e
    exact infinite_range_of_injective (sc v hv)
  -- base points
  have ex0 : ∀ w : Others A x, ∃ P ∈ range (c w), P ∉ X w ∧ P ∉ range (c x) := by
    intro w
    obtain ⟨P, h1, h2⟩ := ((inf w w.2.1).diff ((fX w).union (meetfin w w.2.1 x hx w.2.2))).nonempty
    exact ⟨P, h1, fun k => h2 (Or.inl k), fun k => h2 (Or.inr ⟨h1, k⟩)⟩
  choose P₀ P1 P2 P3 using ex0
  obtain ⟨y, ℓ, Ψ, N, ξ, own', G⟩ := exists_guided hi (g := c x) (sc x hx)
    (dehn.1 _ (sc x hx) (es x hx) (nl x hx)) (fun w : Others A x => c w) (fun w => sc w w.2.1)
    (fun w => tr x hx w w.2.1 (Ne.symm w.2.2)) (fun v w P h h1 h2 => by
      by_contra n
      exact triple v v.2.1 w w.2.1 x hx (fun k => n (Subtype.ext k)) w.2.2 v.2.2 P ⟨h1, h2, h⟩)
    (F := range P₀) (finite_range _) (by rintro P ⟨w, rfl⟩; exact P3 w)
  have Ψi : ∀ q ∈ Wide, ∀ q' ∈ Wide, Ψ q = Ψ q' → q = q' := fun q hq q' hq' e =>
    Ψ.injOn (by rw [G.source]; exact hq) (by rw [G.source]; exact hq') e
  have wide : ∀ u < N, ∀ s ∈ Icc (-2 : ℝ) 2, (ξ u, s) ∈ Wide := fun u hu s hs =>
    ⟨G.coord u hu, by linarith [hs.1], by linarith [hs.2]⟩
  have ξi : ∀ u < N, ∀ u' < N, ξ u = ξ u' → u = u' := by
    intro u hu u' hu' e
    by_contra n
    rcases lt_or_gt_of_ne n with k | k
    · exact (G.coord_lt _ _ k hu').ne e
    · exact (G.coord_lt _ _ k hu).ne' e
  -- parameters for the curves
  let D : Others A x → Type := fun w => {u : ℕ // u < N ∧ own' u = some w}
  have fD : ∀ w, Finite (D w) := fun w =>
    Set.Finite.to_subtype ((finite_lt_nat N).subset fun u hu => hu.1)
  have on : ∀ w (a : D w), ∀ s ∈ Icc (-2 : ℝ) 2, Ψ (ξ a.1, s) ∈ range (c w) := fun w a s hs =>
    (G.fiber _ (wide _ a.2.1 s hs) w).2 ⟨a.1, a.2.1, a.2.2, rfl⟩
  have par := fun w : Others A x => by
    haveI := fD w
    haveI : Finite (X w) := (fX w).to_subtype
    exact exists_param (sc w w.2.1) (A := D w) (B := X w) (fun a s => Ψ (ξ a.1, s))
      (fun a => Ψ.continuousOn.comp (by fun_prop) fun s hs => by
        rw [G.source]; exact wide _ a.2.1 s hs)
      (fun a s hs s' hs' e => congrArg Prod.snd
        (Ψi _ (wide _ a.2.1 s hs) _ (wide _ a.2.1 s' hs') e))
      (on w) (fun P => P.1) (fun P => P.2.1) (P1 w)
      (fun a s hs e => G.avoid _ (wide _ a.2.1 s hs) ⟨w, e.symm⟩)
      (fun P e => P2 w (e ▸ P.2))
      (fun a a' n s hs s' hs' e => n (Subtype.ext (ξi _ a.2.1 _ a'.2.1 (congrArg Prod.fst
        (Ψi _ (wide _ a.2.1 s hs) _ (wide _ a'.2.1 s' hs') e)))))
      (fun a P s hs e => by
        obtain ⟨-, v, hv, vx, vw, hP⟩ := P.2
        rw [← e] at hP
        obtain ⟨u, hu, o, q⟩ := (G.fiber _ (wide _ a.2.1 s hs) ⟨v, hv, vx⟩).1 hP
        have := ξi _ a.2.1 _ hu q
        rw [← this, a.2.2] at o
        exact vw (congrArg Subtype.val (Option.some_injective _ o)).symm)
      Subtype.val_injective
  choose γ₀ L₀ pl₀ up₀ q₀ g1 g2 g3 g4 g5 g6 g7 g8 g9 using par
  -- the record
  let own : ℕ → V := fun u => (own' u).elim x Subtype.val
  let pl : ℕ → ℕ := fun u => if h : ∃ w, u < N ∧ own' u = some w then
    pl₀ h.choose ⟨u, h.choose_spec⟩ else 0
  let up : ℕ → Prop := fun u => ∃ (w : _) (h : u < N ∧ own' u = some w), up₀ w ⟨u, h⟩
  have plw : ∀ w (a : D w), pl a.1 = pl₀ w a := by
    intro w a
    have h : ∃ w, a.1 < N ∧ own' a.1 = some w := ⟨w, a.2⟩
    have e : pl a.1 = pl₀ h.choose ⟨a.1, h.choose_spec⟩ := dif_pos h
    rw [e]
    have hw : h.choose = w := Option.some_injective _ (h.choose_spec.2.symm.trans a.2.2)
    have gen : ∀ (w' : Others A x) (h' : a.1 < N ∧ own' a.1 = some w'), w' = w →
        pl₀ w' ⟨a.1, h'⟩ = pl₀ w a := by
      rintro w' h' rfl; rfl
    exact gen _ _ hw
  have upw : ∀ w (a : D w), up a.1 ↔ up₀ w a := by
    intro w a
    constructor
    · rintro ⟨w', h', k⟩
      have : w' = w := Option.some_injective _ (h'.2.symm.trans a.2.2)
      subst this; exact k
    · intro k; exact ⟨w, a.2, k⟩
  let γ : V → ℝ → S := fun v => if h : v ∈ A ∧ v ≠ x then γ₀ ⟨v, h⟩ else y
  let L : V → ℝ := fun v => if h : v ∈ A ∧ v ≠ x then L₀ ⟨v, h⟩ else ℓ
  have γo : ∀ w : Others A x, γ w = γ₀ w := fun w => dif_pos w.2
  have Lo : ∀ w : Others A x, L w = L₀ w := fun w => dif_pos w.2
  have γx : γ x = y := dif_neg fun h => h.2 rfl
  have Lx : L x = ℓ := dif_neg fun h => h.2 rfl
  have hit : ∀ (w : Others A x) (u : ℕ), (u < N ∧ own u = w) → own' u = some w := by
    rintro w u ⟨hu, o⟩
    obtain ⟨w', hw'⟩ := G.owned u hu
    simp only [own, hw', Option.elim_some] at o
    rw [hw', Subtype.ext o]
  have ownw : ∀ (w : Others A x) (u : ℕ), own' u = some w → own u = w := by
    intro w u h; simp only [own, h, Option.elim_some]
  have turn : ∀ v ∈ A, Turn (γ v) (L v) (c v) := by
    intro v hv
    by_cases vx : v = x
    · subst vx
      rw [γx, Lx]
      exact ⟨by linarith [G.len], G.cont, G.period, G.inj, G.range_eq⟩
    · rw [γo ⟨v, hv, vx⟩, Lo ⟨v, hv, vx⟩]
      exact ⟨g1 _, g2 _, g3 _, g4 _, g5 _⟩
  -- the lifted strip and the lifted guide
  let Φ := Ψ.restrOpen Strip strip_open
  have Φs : Φ.source = Strip := by
    change Ψ.source ∩ Strip = Strip
    rw [G.source]; exact inter_eq_right.2 strip_wide
  have Φa : ∀ q, Φ q = Ψ q := fun q => rfl
  have cΦ : ContinuousOn Φ Strip := by rw [← Φs]; exact Φ.continuousOn
  have hm : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Strip := mid_strip (by norm_num)
  obtain ⟨e₀, he₀⟩ := sp (i (Φ (1 / 2, 0)))
  obtain ⟨Φ', cΦ', Φ0, lΦ⟩ := lift_strip hp (f := fun q => i (Φ q))
    (i.continuous.comp_continuousOn cΦ) hm he₀
  have ex' : ∀ v, ∃ a : ℝ → E, v ∈ A → Continuous a ∧ (∀ t, p (a t) = i (γ v t)) ∧
      (v = x → a (1 / 2) = e₀) := by
    intro v
    by_cases hv : v ∈ A
    · by_cases vx : v = x
      · obtain ⟨a, a1, a2, a3⟩ := lift_line hp (f := fun t => i (γ v t))
          (i.continuous.comp (turn v hv).cont) (1 / 2) (e₀ := e₀) (by
            rw [he₀, vx, γx, ← G.axis _ (by norm_num)]; rfl)
        exact ⟨a, fun _ => ⟨a1, a3, fun _ => a2⟩⟩
      · obtain ⟨e, he⟩ := sp (i (γ v 0))
        obtain ⟨a, a1, a2, a3⟩ := lift_line hp (f := fun t => i (γ v t))
          (i.continuous.comp (turn v hv).cont) 0 he
        exact ⟨a, fun _ => ⟨a1, a3, fun k => absurd k vx⟩⟩
    · exact ⟨fun _ => e₀, fun k => absurd k hv⟩
  choose γ' hγ' using ex'
  -- one point of the universal cover over every point of the surface
  have exs : ∀ P : S, ∃ e : E, p e = i P ∧ ∀ r ∈ Ioo (0 : ℝ) 1, P = Φ (r, 0) → e = Φ' (r, 0) := by
    intro P
    by_cases h : ∃ r ∈ Ioo (0 : ℝ) 1, P = Φ (r, 0)
    · obtain ⟨r, hr, rfl⟩ := h
      refine ⟨Φ' (r, 0), lΦ _ (mid_strip hr), fun r' hr' e => ?_⟩
      have := Φ.injOn (by rw [Φs]; exact mid_strip hr) (by rw [Φs]; exact mid_strip hr') e
      rw [this]
    · obtain ⟨e, he⟩ := sp (i P)
      exact ⟨e, he, fun r hr k => absurd ⟨r, hr, k⟩ h⟩
  choose σ σ1 σ2 using exs
  have exH : ∀ (v : V) (s : ℕ), ∃ g : deck p, v ∈ A → g • σ (γ v s) = γ' v s := by
    intro v s
    by_cases hv : v ∈ A
    · obtain ⟨g, hg⟩ := exists_deck hp (e := σ (γ v s)) (e' := γ' v s)
        (by rw [σ1, (hγ' v hv).2.1])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun k => absurd k hv⟩
  choose H hH using exH
  let Cr : V → V → ℕ → ℕ → Prop := fun v w s t => (v ∈ A ∧ w ∈ A ∧ v ≠ x ∧ w ≠ x ∧ v ≠ w) ∧
    s % 4 = 2 ∧ t % 4 = 2 ∧ (s : ℝ) < L v ∧ (t : ℝ) < L w ∧ γ v s = γ w t
  refine ⟨N, own, pl, up, H, Cr, Φ, Φ', ξ, γ, γ', L, turn, fun cls => ?_⟩
  have fib : ∀ (w : Others A x) (u : ℕ) (h : u < N ∧ own u = w), ∀ s ∈ Ioo (-2 : ℝ) 2,
      γ w (pl u + s) = Φ (ξ u, sg (up u) * s) := by
    intro w u h s hs
    have a : D w := ⟨u, h.1, hit w u h⟩
    have e1 := g8 w ⟨u, h.1, hit w u h⟩ s hs
    have e2 := plw w ⟨u, h.1, hit w u h⟩
    have e3 := upw w ⟨u, h.1, hit w u h⟩
    simp only at e1 e2 e3
    rw [γo w, e2, e1, propext e3]; rfl
  have places : ∀ (w : Others A x) (u : ℕ), (u < N ∧ own u = w) → pl u % 4 = 0 ∧ 0 < pl u ∧
      (pl u : ℝ) + 2 ≤ L w := by
    intro w u h
    have e2 := plw w ⟨u, h.1, hit w u h⟩
    simp only at e2
    rw [e2, Lo w]; exact g6 w _
  have four : ∀ (w : Others A x) (u : ℕ), (u < N ∧ own u = w) → (4 : ℝ) ≤ pl u := by
    intro w u h
    obtain ⟨a, b, -⟩ := places w u h
    exact_mod_cast (show 4 ≤ pl u by omega)
  have base : ∀ v ∈ A, γ v 0 = γ v (L v) := fun v hv => by
    have := (turn v hv).period 0; rw [zero_add] at this; exact this.symm
  exact
    { strip := Φs
      own_mem := fun u hu => by
        obtain ⟨w, hw⟩ := G.owned u hu
        change own u ∈ A
        rw [ownw w u hw]; exact w.2.1
      guide_free := fun u hu => by
        obtain ⟨w, hw⟩ := G.owned u hu
        change own u ≠ x
        rw [ownw w u hw]; exact w.2.2
      places := fun v hv vx =>
        { inj := fun u u' h h' e => by
            have a1 := plw ⟨v, hv, vx⟩ ⟨u, h.1, hit ⟨v, hv, vx⟩ u h⟩
            have a2 := plw ⟨v, hv, vx⟩ ⟨u', h'.1, hit ⟨v, hv, vx⟩ u' h'⟩
            exact congrArg Subtype.val (g7 ⟨v, hv, vx⟩ (a1.symm.trans (e.trans a2)))
          mod := fun u h => by
            obtain ⟨a, b, -⟩ := places ⟨v, hv, vx⟩ u h; exact ⟨a, b⟩ }
      pos := fun v hv vx =>
        { strip_cont := fun _ => cΦ
          coord := fun u hu => G.coord u hu
          coord_lt := G.coord_lt
          len := (turn v hv).pos
          cont := (turn v hv).cont
          place_lt := fun u h => (places ⟨v, hv, vx⟩ u h).2.2
          fiber := fun u h s hs => fib ⟨v, hv, vx⟩ u h s hs
          strip_inj := by rw [← Φs]; exact Φ.injOn
          closed := base v hv
          inj := (turn v hv).inj
          only := fun t ht q hq e => by
            have mem : Ψ q ∈ range (c v) := by
              rw [← (turn v hv).range_eq]; exact ⟨t, e⟩
            obtain ⟨u, hu, o, qe⟩ := (G.fiber q (strip_wide hq) ⟨v, hv, vx⟩).1 mem
            have h : u < N ∧ own u = v := ⟨hu, ownw ⟨v, hv, vx⟩ u o⟩
            refine ⟨u, h, ?_⟩
            have f4 := four ⟨v, hv, vx⟩ u h
            have fL := (places ⟨v, hv, vx⟩ u h).2.2
            have q2 : q.2 ∈ Ioo (-2 : ℝ) 2 := hq.2
            obtain ⟨s, hs, es⟩ : ∃ s ∈ Ioo (-2 : ℝ) 2, sg (up u) * s = q.2 := by
              rcases sg_cases (up u) with ⟨-, r⟩ | ⟨-, r⟩
              · exact ⟨q.2, q2, by rw [r, one_mul]⟩
              · exact ⟨-q.2, ⟨by linarith [q2.2], by linarith [q2.1]⟩, by rw [r]; ring⟩
            have e2 := fib ⟨v, hv, vx⟩ u h s hs
            rw [es, ← qe] at e2
            have e3 : γ v t = γ v (pl u + s) := e.trans e2.symm
            have mI : (pl u : ℝ) + s ∈ Ico 0 (L v) :=
              ⟨by linarith [hs.1], by linarith [hs.2]⟩
            change |t - pl u| < 2
            rcases eq_or_lt_of_le ht.2 with r | r
            · rw [r, ← base v hv] at e3
              have := (turn v hv).inj ⟨le_rfl, (turn v hv).pos⟩ mI e3
              linarith [hs.1]
            · have := (turn v hv).inj ⟨ht.1, r⟩ mI e3
              rw [this, add_sub_cancel_left]; exact abs_lt.2 hs }
      lifted := fun v hv vx =>
        { strip_cont := cΦ'
          strip := lΦ
          cont := (hγ' v hv).1
          lift := (hγ' v hv).2.1
          closed := by
            have := lift_period hp (turn v hv) (sc v hv) (nl v hv) (hγ' v hv).1 (hγ' v hv).2.1 0
            rw [zero_add] at this; exact this.symm
          label := fun u h => by
            change γ' v (pl u) = H v (pl u) • Φ' (ξ u, 0)
            rw [← hH v (pl u) hv]
            congr 1
            refine σ2 _ _ (G.coord u h.1) ?_
            have := fib ⟨v, hv, vx⟩ u h 0 (by norm_num)
            rw [add_zero, mul_zero] at this; exact this }
      period := fun v hv => (turn v hv).period
      flat := fun v hv t => by
        rw [(turn v hv).range_eq]
        obtain ⟨s, hs⟩ : γ v t ∈ range (c v) := by rw [← (turn v hv).range_eq]; exact ⟨t, rfl⟩
        rw [← hs]; exact fl v hv s
      cr := fun v w s t => Iff.rfl
      meets := fun v hv w hw vx wx vw s hs t ht e => by
        have key : ∀ v (hv : v ∈ A) (vx : v ≠ x) w, w ∈ A → w ≠ x → v ≠ w → ∀ s ∈ Ico 0 (L v),
            γ v s ∈ range (γ w) → ∃ m : ℕ, s = m ∧ m % 4 = 2 := by
          intro v hv vx w hw wx vw s hs h
          have m : γ v s ∈ X ⟨v, hv, vx⟩ := by
            refine ⟨?_, w, hw, wx, vw.symm, ?_⟩
            · rw [← (turn v hv).range_eq]; exact ⟨s, rfl⟩
            · rw [← (turn w hw).range_eq]; exact h
          obtain ⟨a, b, e⟩ := g9 ⟨v, hv, vx⟩ ⟨_, m⟩
          have e' : γ v (q₀ ⟨v, hv, vx⟩ ⟨_, m⟩ : ℕ) = γ v s :=
            (congrFun (γo ⟨v, hv, vx⟩) _).trans e
          refine ⟨_, (turn v hv).inj hs ⟨Nat.cast_nonneg _, ?_⟩ e'.symm, a⟩
          rw [Lo ⟨v, hv, vx⟩]; exact b
        obtain ⟨m, a1, a2⟩ := key v hv vx w hw wx vw s hs ⟨t, e.symm⟩
        obtain ⟨n, b1, b2⟩ := key w hw wx v hv vx vw.symm t ht ⟨s, e⟩
        exact ⟨m, n, a1, b1, a2, b2⟩
      cross := fun v hv w hw vw P h1 h2 => by
        rw [(turn v hv).range_eq] at h1 ⊢
        rw [(turn w hw).range_eq] at h2 ⊢
        exact (tr v hv w hw vw).2 P h1 h2
      cr_label := fun v w s t h => by
        obtain ⟨⟨hv, hw, -⟩, -, -, -, -, e⟩ := h
        change γ' v s = (H v s * (H w t)⁻¹) • γ' w t
        rw [← hH v s hv, ← hH w t hw, e, mul_smul, inv_smul_smul]
      guide_len := by rw [Lx]; exact G.len
      guide := fun r hr => by
        have a : ∀ r ∈ Ioo (0 : ℝ) 1, γ x r = Φ (r, 0) := fun r hr => by
          rw [γx, ← G.axis r hr]; rfl
        refine ⟨a r hr, ?_⟩
        exact hp.eqOn_of_comp_eqOn (s := Ioo (0 : ℝ) 1) (g₁ := γ' x) (g₂ := fun r => Φ' (r, 0))
          isPreconnected_Ioo (hγ' x hx).1.continuousOn
          (cΦ'.comp (by fun_prop) fun r hr => mid_strip hr)
          (fun r hr => by
            simp only [Function.comp]
            rw [(hγ' x hx).2.1, a r hr, lΦ _ (mid_strip hr)])
          (a := 1 / 2) (by norm_num) (by rw [(hγ' x hx).2.2 rfl, Φ0]) hr
      guide_only := fun t q hq e => G.axis_only q (strip_wide hq) (by
        rw [← G.range_eq, ← γx]; exact ⟨t, e⟩)
      guide_hits := fun v hv vx t ht s e => by
        rw [Lx] at ht
        rw [γx] at e
        obtain ⟨u, hu, o, k⟩ := G.hits t ht ⟨v, hv, vx⟩ (by
          change y t ∈ range (c v)
          rw [← (turn v hv).range_eq]; exact ⟨s, e.symm⟩)
        exact ⟨u, ⟨hu, ownw ⟨v, hv, vx⟩ u o⟩, k⟩
      guide_cont := (turn x hx).cont
      guide_cont' := (hγ' x hx).1
      guide_lift := (hγ' x hx).2.1
      guide_closed := by
        have := lift_period hp (turn x hx) (sc x hx) (nl x hx) (hγ' x hx).1 (hγ' x hx).2.1 0
        rw [zero_add] at this; exact this.symm }

end DiskGraphs
