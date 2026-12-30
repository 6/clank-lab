/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Conditions 12 and 13 of a picture: a curve with one cap is essential, and a cut writes a loop
as a product of two loops.
-/
import Holo

open Set Topology

namespace DiskGraphs

universe u

section Ends

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] {q : F → X}

/-- A lift on one period of a closed path extends to the whole line. -/
theorem extend_lift (hq : IsCoveringMap q) {D : ℝ → X} {L : ℝ} (hL : 0 < L)
    (cD : ContinuousOn D (Icc 0 L)) (D0 : D 0 = D L) {a : ℝ → F}
    (ca : ContinuousOn a (Icc 0 L)) (la : ∀ t ∈ Icc 0 L, q (a t) = D t) :
    ∃ b : ℝ → F, Continuous b ∧ (∀ t, q (b t) = per D L t) ∧ (∀ t ∈ Icc 0 L, b t = a t) ∧
      ∀ κ : deck q, a L = κ • a 0 → ∀ t, b (t + L) = κ • b t := by
  have cP := per_cont hL cD D0
  have z : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  obtain ⟨b, b1, b2, b3⟩ := lift_line hq cP 0 (e₀ := a 0) (by rw [la 0 z, per_eq hL D0 z])
  have eq : ∀ t ∈ Icc 0 L, b t = a t := by
    refine hq.eqOn_of_comp_eqOn isPreconnected_Icc b1.continuousOn ca (fun t ht => ?_) z b2
    simp only [Function.comp]; rw [b3, la t ht, per_eq hL D0 ht]
  refine ⟨b, b1, b3, eq, fun κ hκ => ?_⟩
  refine congrFun (lift_unique hq (f := fun t => b (t + L)) (g := fun t => κ • b t)
    (b1.comp (by fun_prop)) (b1.const_smul κ) (fun t => ?_) 0 ?_)
  · beta_reduce; rw [deck_proj (p := q), b3, b3, per_add hL]
  · beta_reduce
    rw [zero_add, eq L ⟨hL.le, le_rfl⟩, eq 0 z, hκ]

theorem null_ends (hq : IsCoveringMap q) {D : ℝ → X} {L : ℝ} (hL : 0 < L)
    (cD : ContinuousOn D (Icc 0 L)) (D0 : D 0 = D L) {g : Loop X}
    (hg : ∀ t : ℝ, g t = per D L (L * t)) (n : g.Nullhomotopic) {a : ℝ → F}
    (ca : ContinuousOn a (Icc 0 L)) (la : ∀ t ∈ Icc 0 L, q (a t) = D t) : a L = a 0 := by
  obtain ⟨b, b1, b2, b3, -⟩ := extend_lift hq hL cD D0 ca la
  have := closed_of_null hq (f := g) (a := fun t => b (L * t)) (by fun_prop)
    (fun t => by beta_reduce; rw [b2, hg]) n 0
  beta_reduce at this
  rw [zero_add, mul_one, mul_zero, b3 L ⟨hL.le, le_rfl⟩, b3 0 ⟨le_rfl, hL.le⟩] at this
  exact this

theorem homotopic_ends [SimplyConnectedSpace F] (hq : IsCoveringMap q) {D D' : ℝ → X} {L : ℝ}
    (hL : 0 < L) (cD : ContinuousOn D (Icc 0 L)) (D0 : D 0 = D L)
    (cD' : ContinuousOn D' (Icc 0 L)) (D0' : D' 0 = D' L) {g g' : Loop X}
    (hg : ∀ t : ℝ, g t = per D L (L * t)) (hg' : ∀ t : ℝ, g' t = per D' L (L * t))
    {a a' : ℝ → F} (ca : ContinuousOn a (Icc 0 L)) (la : ∀ t ∈ Icc 0 L, q (a t) = D t)
    (ca' : ContinuousOn a' (Icc 0 L)) (la' : ∀ t ∈ Icc 0 L, q (a' t) = D' t) {t₀ : ℝ}
    (ht : t₀ ∈ Icc 0 L) (e : a t₀ = a' t₀) {κ : deck q} (h : a L = κ • a 0)
    (h' : a' L = κ • a' 0) : ContinuousMap.Homotopic g g' := by
  obtain ⟨b, b1, b2, b3, b4⟩ := extend_lift hq hL cD D0 ca la
  obtain ⟨b', b1', b2', b3', b4'⟩ := extend_lift hq hL cD' D0' ca' la'
  have k : L * (t₀ / L) = t₀ := mul_div_cancel₀ _ hL.ne'
  refine homotopic_of_ends hq (a := fun t => b (L * t)) (b := fun t => b' (L * t)) (by fun_prop)
    (by fun_prop) (fun t => by beta_reduce; rw [b2, hg]) (fun t => by beta_reduce; rw [b2', hg'])
    (t₀ / L) ?_ ?_
  · beta_reduce; rw [k, b3 _ ht, b3' _ ht, e]
  · beta_reduce
    rw [mul_add, mul_one, k, b4 κ h, b4' κ h', b3 _ ht, b3' _ ht, e]

end Ends

section Class

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}

theorem class_none (dehn : DiskTheorems i) {g : Loop S} (hg : g.Simple)
    (n : (i.comp g).Nullhomotopic) : classOf i (range g) = none ↔ g.Nullhomotopic := by
  rw [classOf_none]
  constructor
  · intro h
    by_contra e
    exact h ⟨g, hg, e, dehn.1 g hg e n⟩ rfl
  · intro h m hm
    refine m.essential ?_
    have := Loop.Same.null (ContinuousMap.id S) (same_of_range m.simple hg hm)
      (by rw [ContinuousMap.id_comp]; exact h)
    rwa [ContinuousMap.id_comp] at this

theorem class_congr (dehn : DiskTheorems i) {f g : Loop S} (hf : f.Simple) (hg : g.Simple)
    (nf : (i.comp f).Nullhomotopic) (ng : (i.comp g).Nullhomotopic) (h : f.Same g) :
    classOf i (range f) = classOf i (range g) := by
  have nn : ∀ {f g : Loop S}, f.Same g → g.Nullhomotopic → f.Nullhomotopic := by
    intro f g h k
    have := Loop.Same.null (ContinuousMap.id S) h (by rw [ContinuousMap.id_comp]; exact k)
    rwa [ContinuousMap.id_comp] at this
  by_cases k : f.Nullhomotopic
  · rw [(class_none dehn hf nf).2 k, (class_none dehn hg ng).2 (nn h.symm k)]
  · have k' : ¬ g.Nullhomotopic := fun w => k (nn h w)
    have a : classOf i (range f) = some (Quot.mk _ ⟨f, hf, k, dehn.1 f hf k nf⟩) :=
      classOf_some.2 ⟨_, rfl, rfl⟩
    have b : classOf i (range g) = some (Quot.mk _ ⟨g, hg, k', dehn.1 g hg k' ng⟩) :=
      classOf_some.2 ⟨_, rfl, rfl⟩
    rw [a, b]; exact congrArg some (mk_eq.2 h)

end Class

variable {S M E F : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ} {q : F → S} {ΦF : ℝ × ℝ → F}

omit [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] in
/-- The curve of a region as a closed curve. -/
theorem Good.loop (hp : IsCoveringMap p) {g : ℝ → S} {g' : ℝ → E} {l : ℝ} (G : Good p i g g' l) :
    ∃ f : Loop S, (∀ t : ℝ, f t = per g l (l * t)) ∧ f.Simple ∧ range f = g '' Ico 0 l ∧
      (i.comp f).Nullhomotopic := by
  obtain ⟨f, f1, f2⟩ := exists_loop G.len (per_cont G.len G.cont G.closed) (per_add G.len)
  have inj : InjOn (per g l) (Ico 0 l) := fun t ht s hs e => G.inj ht hs (by
    rwa [per_eq G.len G.closed (Ico_subset_Icc_self ht),
      per_eq G.len G.closed (Ico_subset_Icc_self hs)] at e)
  have c' := per_cont G.len G.cont' G.closed'
  refine ⟨f, f1, simple_of G.len inj f1, by rw [f2, per_range G.len G.closed], ?_⟩
  refine null_of_closed hp (a := fun t => per g' l (l * t)) (by fun_prop) (fun t => ?_) 0 ?_
  · change p (per g' l (l * t)) = i (f t)
    rw [f1]
    obtain ⟨n, s, hs, e⟩ := per_base G.len (l * t)
    rw [e, per_int G.len, per_int G.len, per_eq G.len G.closed (Ico_subset_Icc_self hs),
      per_eq G.len G.closed' (Ico_subset_Icc_self hs), G.lift s (Ico_subset_Icc_self hs)]
  · beta_reduce; rw [mul_add, mul_one, per_add G.len]

omit [LocallyPathConnectedSpace F] in
/-- Lifts of the guide and of another curve do not meet twice. -/
theorem Known.two_points (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hx : x ∈ A) (hq : IsCoveringMap q) (cF : ContinuousOn ΦF Strip)
    (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (hv : v ∈ A) (vx : v ≠ x) {a : ℝ → F} (ca : Continuous a)
    (la : ∀ t, q (a t) = γ v t) (α : deck q) {t₁ t₂ r₁ r₂ : ℝ} (h1 : r₁ ∈ Ioo (0 : ℝ) 1)
    (h2 : r₂ ∈ Ioo (0 : ℝ) 1) (n : r₁ ≠ r₂) (e1 : a t₁ = α • ΦF (r₁, 0))
    (e2 : a t₂ = α • ΦF (r₂, 0)) : False := by
  have hm : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Strip := mid_strip (by norm_num)
  obtain ⟨b, b1, b2, b3⟩ := lift_line hq Z.guide_cont (1 / 2) (e₀ := ΦF (1 / 2, 0)) (by
    rw [lF _ hm, (Z.guide _ (by norm_num)).1])
  have eq : ∀ r ∈ Ioo (0 : ℝ) 1, b r = ΦF (r, 0) := by
    refine hq.eqOn_of_comp_eqOn isPreconnected_Ioo b1.continuousOn
      (cF.comp (by fun_prop) fun r hr => mid_strip hr) (fun r hr => ?_) (a := 1 / 2)
      (by norm_num) b2
    simp only [Function.comp]; rw [b3, lF _ (mid_strip hr), (Z.guide r hr).1]
  have := K.once v hv x hx vx F q hq a (fun t => α • b t) ca (b1.const_smul α) la
    (fun t => by beta_reduce; rw [deck_proj (p := q), b3])
    ⟨⟨t₁, rfl⟩, r₁, by beta_reduce; rw [eq r₁ h1, e1]⟩
    ⟨⟨t₂, rfl⟩, r₂, by beta_reduce; rw [eq r₂ h2, e2]⟩
  rw [e1, e2] at this
  have := congrArg q this
  rw [deck_proj (p := q), deck_proj (p := q), lF _ (mid_strip h1), lF _ (mid_strip h2)] at this
  have := Φ.injOn (by rw [Z.strip]; exact mid_strip h1) (by rw [Z.strip]; exact mid_strip h2) this
  exact n (congrArg Prod.fst this)

/-- Condition 12. -/
theorem Known.leaf (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i) (hx : x ∈ A)
    (hq : IsCoveringMap q) (sq : Function.Surjective q) (cF : ContinuousOn ΦF Strip)
    (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : ∀ c', d.Cap C v z c' ↔ c' = c) : d.cls v C z ≠ none := by
  intro hn
  have cc := (hc c).2 rfl
  have oc : On d C v c := ⟨cc.1, cc.2.1⟩
  have h1 := (h.chord c cc.1 cc.2.1).2.1
  have hv : v ∈ A := h1.2 ▸ Z.own_mem _ h1.1
  have vx : v ≠ x := h1.2 ▸ Z.guide_free _ h1.1
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have G := Z.good hp hi dehn hv vx h (z := z)
  obtain ⟨g, g1, g2, g3, g4⟩ := G.loop hp
  rw [K.cls v hv, ← g3, class_none dehn g2 g4] at hn
  obtain ⟨h1, h2, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h oc
  obtain ⟨e, he⟩ := sq (γ v 0)
  obtain ⟨a, ca, -, la⟩ := lift_line hq Q.cont 0 he
  have lab : ∀ u, d.Hit v u → ∃ α : deck q, a (d.pl u) = α • ΦF (ξ u, 0) := by
    intro u hu
    obtain ⟨α, hα⟩ := exists_deck hq (e := ΦF (ξ u, 0)) (e' := a (d.pl u)) (by
      rw [lF _ (mid_strip (Q.coord u hu.1)), la, (Z.at_hit hv vx hu).2.1])
    exact ⟨α, hα.symm⟩
  obtain ⟨α, hα⟩ := lab _ h1
  obtain ⟨β, hβ⟩ := lab _ h2
  have c1 := Q.coord _ h1.1
  have c2 := Q.coord _ h2.1
  have ne : ξ (d.eLo c) ≠ ξ (d.eHi c) := by
    have := Q.coord_lt _ _ l l'
    rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact this.ne
    · exact this.ne'
  rw [pl_eLo] at hα
  rw [pl_eHi] at hβ
  obtain ⟨b, b1, b2, b3⟩ := Z.cut_lift hp hi dehn hq cF lF hv vx h cc (D := γ v) (a := a)
    ca.continuousOn (fun t _ => la t) (fun t _ nt => drawn_off fun c' hc' => by
      rw [(hc c').1 hc']; exact nt) (fun _ _ _ _ => rfl) hα hβ
  have be := null_ends hq G.len G.cont G.closed g1 hn b1 b2
  rcases b3 with ⟨-, k1, k2⟩ | ⟨-, -, k2⟩
  · -- a translate of the lift closes up
    rw [be, k1] at k2
    have per' : ∀ t, a (t + L v) = (α * β⁻¹)⁻¹ • a t := by
      refine congrFun (lift_unique hq (f := fun t => a (t + L v))
        (g := fun t => (α * β⁻¹)⁻¹ • a t) (ca.comp (by fun_prop)) (ca.const_smul _)
        (fun t => ?_) 0 ?_)
      · beta_reduce; rw [deck_proj (p := q), la, la, Z.period v hv]
      · beta_reduce; rw [zero_add, k2, inv_smul_smul]
    refine K.two_points Z hx hq cF lF hv vx ca la α c1 c2 ne hα (t₂ := d.hi c - L v) ?_
    have := per' (d.hi c - L v)
    rw [sub_add_cancel, hβ] at this
    rw [← eq_inv_smul_iff.1 this, smul_smul, inv_mul_cancel_right]
  · rw [be] at k2
    have : (1 : deck q) = β * α⁻¹ := deck_free hq ((one_smul _ _).trans k2)
    have : β = α := (mul_inv_eq_one.1 this.symm)
    rw [this] at hβ
    exact K.two_points Z hx hq cF lF hv vx ca la α c1 c2 ne hα hβ

omit [T2Space S] [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace E] [T2Space E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace F]
  [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] in
/-- A cut changes the curve only along the new cap. -/
theorem insert_off {V Λ S : Type*} [TopologicalSpace S] {d : Drawing V Λ} {v : V}
    {Ψ : ℕ → ℝ × ℝ → S} {ξ : ℕ → ℝ} {γ : ℝ → S} {L : ℝ} (P : Places d v) {c : ℕ × ℕ}
    (h : d.Ok C v) (h' : d.Ok (insert c C) v) (nc : c ∉ C) {t : ℝ} (ht : t ∉ CutC d z c) :
    drawn d Ψ ξ γ L (insert c C) v z t = drawn d Ψ ξ γ L C v z t := by
  by_cases k : ∃ f, d.Cap (insert c C) v z f ∧ t ∈ CutC d z f
  · obtain ⟨f, hf, m⟩ := k
    have fc : f ≠ c := by rintro rfl; exact ht m
    have hf' : d.Cap C v z f := ⟨(Finset.mem_insert.1 hf.1).resolve_left fc, hf.2.1,
      fun e he => hf.2.2 e (Finset.mem_insert_of_mem he)⟩
    rw [drawn_cap P h' hf m, drawn_cap P h hf' m]
  · push Not at k
    rw [drawn_off k, drawn_off fun e he => behind P h' ⟨Finset.mem_insert_of_mem he.1, he.2.1⟩ k]

/-- Condition 13. -/
theorem Known.cut (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i)
    (hq : IsCoveringMap q) (sq : Function.Surjective q) (cF : ContinuousOn ΦF Strip)
    (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) {c : ℕ × ℕ} (nc : c ∉ C) (ov : d.own c.1 = v)
    (h : d.Ok C v) (h' : d.Ok (insert c C) v) (s : d.Same C v z (d.pl c.1))
    (s' : d.Same C v z' (d.pl c.1)) (io : d.Ins c z ↔ ¬ d.Ins c z')
    (hn : d.cls v (insert c C) z = none) : d.cls v (insert c C) z' = d.cls v C z' := by
  have mc := Finset.mem_insert_self c C
  have oc : On d (insert c C) v c := ⟨mc, ov⟩
  obtain ⟨-, h1, h2, -⟩ := h'.chord c mc ov
  have hv : v ∈ A := h1.2 ▸ Z.own_mem _ h1.1
  have vx : v ≠ x := h1.2 ▸ Z.guide_free _ h1.1
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have sv : ∀ u, u = c.1 ∨ u = c.2 → d.Surv C u := by
    intro u hu e he ov'
    have ue : d.own u = v := by rcases hu with rfl | rfl; exacts [h1.2, h2.2]
    have ne : c ≠ e := by rintro rfl; exact nc he
    obtain ⟨a1, a2, a3, a4⟩ := h'.ends c mc e (Finset.mem_insert_of_mem he) ov (ov'.trans ue) ne
    rcases hu with rfl | rfl
    exacts [⟨a1, a2⟩, ⟨a3, a4⟩]
  have ss : ∀ u, u = c.1 ∨ u = c.2 → d.Same C v z (d.pl u) := by
    rintro u (rfl | rfl)
    · exact s
    · intro e he ov'
      exact (s e he ov').trans (h'.place e (Finset.mem_insert_of_mem he) c mc ov' ov)
  have cap : ∀ y, d.Same C v y (d.pl c.1) → d.Cap (insert c C) v y c := fun y sy =>
    ⟨mc, ov, fun e he ov' n => sy e ((Finset.mem_insert.1 he).resolve_left n) ov'⟩
  have G₀ := Z.good hp hi dehn hv vx h (z := z)
  have G := Z.good hp hi dehn hv vx h' (z := z)
  have G' := Z.good hp hi dehn hv vx h' (z := z')
  have zz : crv d Φ ξ γ L C v z = crv d Φ ξ γ L C v z' :=
    drawn_same P h fun e he ov' => (s e he ov').trans (s' e he ov').symm
  obtain ⟨g₀, a1, a2, a3, a4⟩ := G₀.loop hp
  obtain ⟨g, b1, b2, b3, b4⟩ := G.loop hp
  obtain ⟨g', c1, c2, c3, c4⟩ := G'.loop hp
  rw [K.cls v hv, ← b3, class_none dehn b2 b4] at hn
  rw [K.cls v hv, K.cls v hv, ← zz, ← a3, ← c3]
  refine class_congr dehn c2 a2 c4 a4 (Or.inl ?_)
  obtain ⟨h1, h2, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h' oc
  -- a lift of the curve before the cut
  obtain ⟨e, he⟩ := sq (per (crv d Φ ξ γ L C v z) (L v) 0)
  obtain ⟨a, ca, -, la'⟩ := lift_line hq (per_cont G₀.len G₀.cont G₀.closed) 0 he
  have la : ∀ t ∈ Icc 0 (L v), q (a t) = crv d Φ ξ γ L C v z t := fun t ht => by
    rw [la', per_eq G₀.len G₀.closed ht]
  have el : ∀ u, u = d.eLo c ∨ u = d.eHi c → u = c.1 ∨ u = c.2 := by
    rintro u hu
    rcases e_cases (d := d) c with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1, k2] at hu
    exacts [hu, hu.symm]
  have hit : ∀ u, u = d.eLo c ∨ u = d.eHi c → d.Hit v u := by
    rintro u (rfl | rfl); exacts [h1, h2]
  have Du : ∀ u, u = d.eLo c ∨ u = d.eHi c → ∀ t : ℝ, |t - d.pl u| < 2 →
      crv d Φ ξ γ L C v z t = γ v t := fun u hu t ht =>
    drawn_hit P h (hit u hu) (sv u (el u hu)) (ss u (el u hu)) (by linarith)
  have lab : ∀ u, u = d.eLo c ∨ u = d.eHi c → ∃ α : deck q, a (d.pl u) = α • ΦF (ξ u, 0) := by
    intro u hu
    obtain ⟨mI, k, -⟩ := Z.at_hit hv vx (hit u hu)
    obtain ⟨α, hα⟩ := exists_deck hq (e := ΦF (ξ u, 0)) (e' := a (d.pl u)) (by
      rw [lF _ (mid_strip (Q.coord u (hit u hu).1)), la _ (Ioo_subset_Icc_self mI),
        Du u hu _ (by simp), k])
    exact ⟨α, hα.symm⟩
  obtain ⟨α, hα⟩ := lab _ (Or.inl rfl)
  obtain ⟨β, hβ⟩ := lab _ (Or.inr rfl)
  rw [pl_eLo] at hα
  rw [pl_eHi] at hβ
  obtain ⟨b, r1, r2, r3⟩ := Z.cut_lift hp hi dehn hq cF lF hv vx h' (cap z s) ca.continuousOn la
    (fun t _ nt => insert_off P h h' nc nt) Du hα hβ
  obtain ⟨b', r1', r2', r3'⟩ := Z.cut_lift hp hi dehn hq cF lF hv vx h' (cap z' s')
    ca.continuousOn la (fun t _ nt => by rw [zz]; exact insert_off P h h' nc nt) Du hα hβ
  have be := null_ends hq G.len G.cont G.closed b1 hn r1 r2
  obtain ⟨κ, hκ⟩ := exists_deck hq (e := a 0) (e' := a (L v)) (by
    rw [la 0 ⟨le_rfl, G.len.le⟩, la _ ⟨G.len.le, le_rfl⟩, G₀.closed])
  rcases r3 with ⟨j, k1, k2⟩ | ⟨j, k1, k2⟩
  · rcases r3' with ⟨j', -⟩ | ⟨j', k1', k2'⟩
    · exact absurd (io.2 j') j
    · rw [be, k1, ← hκ, smul_smul] at k2
      have k3 : (1 : deck q) = α * β⁻¹ * κ := deck_free hq ((one_smul _ _).trans k2)
      have k4 : κ = β * α⁻¹ := by
        have := (eq_inv_of_mul_eq_one_right k3.symm); rw [this]; group
      rw [← k4] at k2'
      exact homotopic_ends hq G.len G'.cont G'.closed G₀.cont G₀.closed c1 a1 r1' r2'
        ca.continuousOn la (t₀ := d.lo c + 1) ⟨by linarith, by linarith⟩ k1' k2' hκ.symm
  · rcases r3' with ⟨j', k1', k2'⟩ | ⟨j', -⟩
    · rw [be] at k2
      have k3 : (1 : deck q) = β * α⁻¹ := deck_free hq ((one_smul _ _).trans k2)
      have k4 : α * β⁻¹ = 1 := by
        have : β = α := mul_inv_eq_one.1 k3.symm
        rw [this, mul_inv_cancel]
      rw [k4, one_smul, ← hκ, ← k1'] at k2'
      exact homotopic_ends hq G.len G'.cont G'.closed G₀.cont G₀.closed c1 a1 r1' r2'
        ca.continuousOn la (t₀ := 0) ⟨le_rfl, G.len.le⟩ k1' k2' hκ.symm
    · exact absurd j' (io.1 j)

end DiskGraphs
