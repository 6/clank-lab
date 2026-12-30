/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Condition 15 of a picture: a curve and the curves after one more cut have disjoint
representatives.
-/
import Shift

open Set Topology

namespace DiskGraphs

universe u

/-- The ends of a new chord on the curve of a region that it cuts. -/
theorem chord_new {V Λ : Type*} {d : Drawing V Λ} {v : V} {C : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {z : ℕ} (nc : c ∉ C) (h' : d.Ok (insert c C) v) (hc : d.Cap (insert c C) v z c) {u : ℕ}
    (hu : u = d.eLo c ∨ u = d.eHi c) : d.Hit v u ∧ d.Surv C u ∧ d.Same C v z (d.pl u) := by
  have ov := hc.2.1
  obtain ⟨-, h1, h2, -⟩ := h'.chord c hc.1 ov
  have hu : u = c.1 ∨ u = c.2 := by
    rcases e_cases (d := d) c with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1, k2] at hu
    exacts [hu, hu.symm]
  have s : d.Same C v z (d.pl c.1) := fun e he ov' =>
    hc.2.2 e (Finset.mem_insert_of_mem he) ov' (by rintro rfl; exact nc he)
  have hit : d.Hit v u := by rcases hu with rfl | rfl; exacts [h1, h2]
  refine ⟨hit, ?_, ?_⟩
  · intro e he ov'
    have ne : c ≠ e := by rintro rfl; exact nc he
    obtain ⟨a1, a2, a3, a4⟩ := h'.ends c hc.1 e (Finset.mem_insert_of_mem he) ov
      (ov'.trans hit.2) ne
    rcases hu with rfl | rfl
    exacts [⟨a1, a2⟩, ⟨a3, a4⟩]
  · rcases hu with rfl | rfl
    · exact s
    · intro e he ov'
      exact (s e he ov').trans (h'.place e (Finset.mem_insert_of_mem he) c hc.1 ov' ov)

/-- Outside the open part of the cut the curve does not change. -/
theorem cut_same {V Λ S : Type*} [TopologicalSpace S] {d : Drawing V Λ} {v : V}
    {Ψ : ℕ → ℝ × ℝ → S} {ξ : ℕ → ℝ} {γ : ℝ → S} {L : ℝ} {C : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {z : ℕ} (P : Places d v) (Q : Track d v Ψ ξ γ L) (h : d.Ok C v)
    (h' : d.Ok (insert c C) v) (nc : c ∉ C) (hc : d.Cap (insert c C) v z c)
    (hΨ : ∀ e, On d (insert c C) v e → Ψ e.1 = Ψ e.2)
    (hs : ∀ e, On d (insert c C) v e → (d.up e.1 ↔ ¬ d.up e.2)) {t : ℝ} (ht : t ∉ Cut d z c) :
    drawn d Ψ ξ γ L (insert c C) v z t = drawn d Ψ ξ γ L C v z t := by
  by_cases mt : t ∈ CutC d z c
  · rw [drawn_cap P h' hc mt, capPath_end P Q h' hΨ hs ⟨hc.1, hc.2.1⟩ mt ht]
    have : ∃ u, (u = d.eLo c ∨ u = d.eHi c) ∧ |t - d.pl u| < 3 := by
      rcases mt with ⟨a, b⟩ | ⟨a, b⟩
      · have : ¬ (t < d.lo c + 1 ∨ (d.hi c : ℝ) - 1 < t) := fun k => ht (Or.inl ⟨a, k⟩)
        push Not at this
        rcases b with b | b
        · refine ⟨_, Or.inl rfl, ?_⟩
          rw [pl_eLo, abs_lt]; constructor <;> linarith
        · refine ⟨_, Or.inr rfl, ?_⟩
          rw [pl_eHi, abs_lt]; constructor <;> linarith
      · have : ¬ ((d.lo c : ℝ) - 1 < t ∧ t < d.hi c + 1) := fun k => ht (Or.inr ⟨a, k⟩)
        by_cases k : (d.lo c : ℝ) - 1 < t
        · have : (d.hi c : ℝ) + 1 ≤ t := not_lt.1 fun k' => this ⟨k, k'⟩
          refine ⟨_, Or.inr rfl, ?_⟩
          rw [pl_eHi, abs_lt]; constructor <;> linarith [b.2]
        · refine ⟨_, Or.inl rfl, ?_⟩
          rw [pl_eLo, abs_lt]; constructor <;> linarith [b.1]
    obtain ⟨u, hu, small⟩ := this
    obtain ⟨a1, a2, a3⟩ := chord_new nc h' hc hu
    exact (drawn_hit' P h a1 a2 a3 small).symm
  · exact insert_off P h h' nc mt

/-- A chord that does not cut a region does not change its caps. -/
theorem cap_insert {V Λ : Type*} {d : Drawing V Λ} {v : V} {C : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {y : ℕ} (P : Places d v) (h' : d.Ok (insert c C) v) (nc : c ∉ C) (ov : d.own c.1 = v)
    (ns : ¬ d.Same C v y (d.pl c.1)) (f : ℕ × ℕ) :
    d.Cap C v y f ↔ d.Cap (insert c C) v y f := by
  have mc := Finset.mem_insert_self c C
  have nocap : ¬ d.Cap (insert c C) v y c := fun q =>
    ns fun e he ov' => q.2.2 e (Finset.mem_insert_of_mem he) ov' (by rintro rfl; exact nc he)
  constructor
  · intro hf
    refine ⟨Finset.mem_insert_of_mem hf.1, hf.2.1, fun e he ov' ne => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · by_contra w
      obtain ⟨g, hg, sg⟩ := exists_cap_sep P h' y ⟨mc, ov'⟩ nocap
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := Sep.trans P h' (c := f)
        ⟨Finset.mem_insert_of_mem hf.1, hf.2.1⟩ ⟨⟨mc, ov'⟩, ne, w⟩ sg
      exact g4 (hf.2.2 g ((Finset.mem_insert.1 g1).resolve_left sg.2.1) g2 g3)
    · exact hf.2.2 e he ov' ne
  · intro hf
    have fc : f ≠ c := by rintro rfl; exact nocap hf
    exact ⟨(Finset.mem_insert.1 hf.1).resolve_left fc, hf.2.1,
      fun e he => hf.2.2 e (Finset.mem_insert_of_mem he)⟩

/-- At its two ends a cut leaves the curve on the side of the cap. -/
theorem cut_end {V Λ : Type*} {d : Drawing V Λ} {z u : ℕ} {c : ℕ × ℕ} {s : ℝ}
    (gp : (d.lo c : ℝ) + 4 ≤ d.hi c) (hu : u = d.eLo c ∨ u = d.eHi c)
    (sn : d.up (d.eLo c) ↔ ¬ d.up (d.eHi c)) (ms : s ∈ Cut d z c)
    (ye : sg (d.Above c z) = sg (d.up u) * (s - d.pl u)) : False := by
  have ab : d.Above c z ↔ (d.up (d.eLo c) ↔ d.Ins c z) := Iff.rfl
  have key : ∀ σ : ℝ, sg (d.Above c z) = σ * sg (d.up u) → σ * σ = 1 → s - d.pl u = σ := by
    intro σ h1 h2
    rw [h1] at ye
    rcases sg_cases (d.up u) with ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q] at ye <;> linarith
  have sgi : ∀ {a b : Prop}, (a ↔ b) → sg a = 1 * sg b := fun h => by rw [propext h, one_mul]
  have sgn : ∀ {a b : Prop}, (a ↔ ¬ b) → sg a = -1 * sg b := by
    intro a b h
    rcases sg_cases a with ⟨q, r⟩ | ⟨q, r⟩ <;> rcases sg_cases b with ⟨q', r'⟩ | ⟨q', r'⟩ <;>
      rw [r, r'] <;>
      first | exact absurd q' (h.1 q) | exact absurd (h.2 q') q | norm_num
  rcases hu with rfl | rfl
  · rw [pl_eLo] at key
    rcases ms with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
    · have := key 1 (sgi (by tauto)) (by norm_num)
      rcases a2 with a2 | a2 <;> linarith
    · have := key (-1) (sgn (by tauto)) (by norm_num)
      linarith
  · rw [pl_eHi] at key
    rcases ms with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
    · have := key (-1) (sgn (by tauto)) (by norm_num)
      rcases a2 with a2 | a2 <;> linarith
    · have := key 1 (sgi (by tauto)) (by norm_num)
      linarith

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ}

/-- What is cut out does not meet the new curve. -/
theorem Scene.cut_new (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) {c : ℕ × ℕ}
    (h : d.Ok C v) (h' : d.Ok (insert c C) v) (nc : c ∉ C) (hc : d.Cap (insert c C) v z c)
    {s t : ℝ} (hs : s ∈ Ico 0 (L v)) (ms : s ∈ Cut d z c) (ht : t ∈ Ico 0 (L v)) :
    crv d Φ ξ γ L C v z s ≠ crv d Φ ξ γ L (insert c C) v z t := by
  intro e
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have oc : On d (insert c C) v c := ⟨hc.1, hc.2.1⟩
  by_cases mt : t ∈ CutC d z c
  · have e1 : crv d Φ ξ γ L C v z s = capPath d (fun _ => Φ) ξ (L v) z c t :=
      e.trans (drawn_cap P h' hc mt)
    by_cases k : ∃ f, d.Cap C v z f ∧ s ∈ CutC d z f
    · obtain ⟨f, hf, mf⟩ := k
      have e2 : crv d Φ ξ γ L C v z s = capPath d (fun _ => Φ) ξ (L v) z f s :=
        drawn_cap P h hf mf
      refine caps_disjoint P Q h' ⟨Finset.mem_insert_of_mem hf.1, hf.2.1⟩ oc
        (Or.inl (by rintro rfl; exact nc hf.1)) mf mt (Ico_subset_Icc_self hs)
        (Ico_subset_Icc_self ht) (e2.symm.trans e1)
    · obtain ⟨X, eX, a, b, y0, y1, x0, x1⟩ :=
        capPath_spec P Q.toTrack h' oc mt (Ico_subset_Icc_self ht)
      rcases drawn_strip P Q h (Ico_subset_Icc_self hs) (strip_mem (d.Above c z) y0 y1 x0 x1)
        (e1.trans eX) with ⟨f, hf, mf, -⟩ | ⟨-, u, hu, -, qe, sm⟩
      · exact k ⟨f, hf, mf⟩
      obtain ⟨h1, h2, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h' oc
      obtain ⟨sv, -⟩ := sm (by
        rw [abs_mul, Scene.sg_abs, one_mul, abs_of_pos (by linarith)]; linarith)
      have xe : X = ξ u := congrArg Prod.fst qe
      have ye : sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) X) = sg (d.up u) * (s - d.pl u) :=
        congrArg Prod.snd qe
      have lt := Q.coord_lt _ _ l l'
      have u12 : u = c.1 ∨ u = c.2 := by
        by_contra n
        push Not at n
        have n1 : c.1 < u := by
          by_contra q
          have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) n.1) (l.trans l')
          linarith
        have n2 : u < c.2 := by
          by_contra q
          have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 q) n.2.symm) hu.1
          linarith
        refine h'.clear c hc.1 u hc.2.1 hu ⟨n1, n2⟩ fun f hf ov' => ?_
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact n
        · exact sv f hf ov'
      have d0 : dep (ξ c.1) (ξ c.2) X = 0 := by
        rw [xe]; unfold dep
        rcases u12 with rfl | rfl
        · rw [sub_self]; exact min_eq_left (by linarith)
        · rw [sub_self]; exact min_eq_right (by linarith)
      rw [d0, sub_zero, mul_one] at ye
      have sn := signs hp hi dehn P Q (Z.lifted v hv vx) Z.strip (Z.flat v hv) h' c oc
      have sn' : d.up (d.eLo c) ↔ ¬ d.up (d.eHi c) := by
        rcases e_cases (d := d) c with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1, k2]
        · exact sn
        · rw [sn, not_not]
      have hu' : u = d.eLo c ∨ u = d.eHi c := by
        rcases e_cases (d := d) c with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1, k2]
        exacts [u12, u12.symm]
      exact cut_end gp hu' sn' ms ye
  · have e1 : crv d Φ ξ γ L (insert c C) v z t = crv d Φ ξ γ L C v z t :=
      insert_off P h h' nc mt
    rw [e1] at e
    have := (Z.good hp hi dehn hv vx h (z := z)).inj hs ht e
    exact mt (this ▸ cut_subset z c ms)

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space S] in
theorem Good.per_lift {g : ℝ → S} {g' : ℝ → E} {l : ℝ} (G : Good p i g g' l) (t : ℝ) :
    p (per g' l t) = i (per g l t) := by
  obtain ⟨n, s, hs, e⟩ := per_base G.len t
  rw [e, per_int G.len, per_int G.len, per_eq G.len G.closed (Ico_subset_Icc_self hs),
    per_eq G.len G.closed' (Ico_subset_Icc_self hs), G.lift s (Ico_subset_Icc_self hs)]

/-- Condition 15. -/
theorem Known.parent (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i) {c : ℕ × ℕ}
    (ov : d.own c.1 = v) (h : d.Ok C v) (h' : d.Ok (insert c C) v) {a b : DiskVertex i}
    (ha : d.cls v C z = some a) (hb : d.cls v (insert c C) z' = some b) :
    Near (diskGraph i) a b := by
  have mc := Finset.mem_insert_self c C
  by_cases nc : c ∈ C
  · rw [Finset.insert_eq_of_mem nc] at hb
    exact K.system Z h ha hb
  obtain ⟨-, h1, h2, -⟩ := h'.chord c mc ov
  have hv : v ∈ A := h1.2 ▸ Z.own_mem _ h1.1
  have vx : v ≠ x := h1.2 ▸ Z.guide_free _ h1.1
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have other : ∀ y, ¬ d.Same C v y (d.pl c.1) → d.cls v C y = d.cls v (insert c C) y :=
    fun y ns => K.congr Z h h' (cap_insert P h' nc ov ns) (fun _ _ => Iff.rfl)
  by_cases s : d.Same C v z (d.pl c.1)
  swap
  · rw [other z s] at ha; exact K.system Z h' ha hb
  by_cases s' : d.Same C v z' (d.pl c.1)
  swap
  · rw [← other z' s'] at hb; exact K.system Z h ha hb
  have zz : d.cls v C z = d.cls v C z' := by
    have ss : d.Same C v z z' := fun e he ov' => (s e he ov').trans (s' e he ov').symm
    exact K.congr Z h h (cap_same ss) fun c hc => ss c hc.1 hc.2.1
  rw [zz] at ha
  have hc : d.Cap (insert c C) v z' c :=
    ⟨mc, ov, fun e he ov' n => s' e ((Finset.mem_insert.1 he).resolve_left n) ov'⟩
  have oc : On d (insert c C) v c := ⟨mc, ov⟩
  have sn := signs hp hi dehn P Q (Z.lifted v hv vx) Z.strip (Z.flat v hv) h'
  have T := (Z.lifted v hv vx).track hp Q.toTrack
  have G₀ := Z.good hp hi dehn hv vx h (z := z')
  have G := Z.good hp hi dehn hv vx h' (z := z')
  obtain ⟨g, g1, g2, g3, g4⟩ := G.loop hp
  have new := fun s t => Z.cut_new hp hi dehn hv vx h h' nc hc (s := s) (t := t)
  have same : ∀ t, t ∉ Cut d z' c →
      crv d Φ ξ γ L (insert c C) v z' t = crv d Φ ξ γ L C v z' t := fun t ht =>
    cut_same P Q.toTrack h h' nc hc (fun _ _ => rfl) sn ht
  have same' : ∀ t, t ∉ Cut d z' c →
      crv' d Φ' ξ γ' L (insert c C) v z' t = crv' d Φ' ξ γ' L C v z' t := fun t ht =>
    cut_same P T h h' nc hc (strips_chord h') sn ht
  obtain ⟨-, -, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h' oc
  -- the arc that is cut out, as an interval
  obtain ⟨r, r', rr, e1, e2, e3, e4⟩ : ∃ r r' : ℝ, r < r' ∧
      (∃ t ∈ Icc 0 (L v), t ∉ Cut d z' c ∧ (r = t ∨ r = t + L v)) ∧
      (∃ t ∈ Icc 0 (L v), t ∉ Cut d z' c ∧ (r' = t ∨ r' = t + L v)) ∧
      (∀ t ∈ Ioo r r', ∃ t' ∈ Ico 0 (L v), t' ∈ Cut d z' c ∧ (t = t' ∨ t = t' + L v)) ∧
      ∀ t ∈ Ico 0 (L v), t ∈ Cut d z' c → t ∈ Icc r r' ∨ t + L v ∈ Icc r r' := by
    by_cases io : d.Ins c z'
    · have cut : ∀ t, t ∈ Cut d z' c ↔ (t < d.lo c + 1 ∨ (d.hi c : ℝ) - 1 < t) := fun t => by
        unfold Cut; simp [io]
      refine ⟨d.hi c - 1, d.lo c + 1 + L v, by linarith, ⟨d.hi c - 1, ⟨by linarith, by linarith⟩,
        ?_, Or.inl rfl⟩, ⟨d.lo c + 1, ⟨by linarith, by linarith⟩, ?_, Or.inr rfl⟩, ?_, ?_⟩
      · rw [cut]; push Not; constructor <;> linarith
      · rw [cut]; push Not; constructor <;> linarith
      · rintro t ⟨t1, t2⟩
        by_cases k : t < L v
        · exact ⟨t, ⟨by linarith, k⟩, (cut _).2 (Or.inr t1), Or.inl rfl⟩
        · exact ⟨t - L v, ⟨by linarith, by linarith⟩, (cut _).2 (Or.inl (by linarith)),
            Or.inr (by ring)⟩
      · rintro t ⟨t1, t2⟩ mt
        rcases (cut _).1 mt with k | k
        · right; constructor <;> linarith
        · left; constructor <;> linarith
    · have cut : ∀ t, t ∈ Cut d z' c ↔ ((d.lo c : ℝ) - 1 < t ∧ t < d.hi c + 1) := fun t => by
        unfold Cut; simp [io]
      refine ⟨d.lo c - 1, d.hi c + 1, by linarith, ⟨_, ⟨by linarith, by linarith⟩, ?_, Or.inl rfl⟩,
        ⟨_, ⟨by linarith, by linarith⟩, ?_, Or.inl rfl⟩, ?_, ?_⟩
      · rw [cut]; push Not; intro; linarith
      · rw [cut]; push Not; intro; linarith
      · rintro t ⟨t1, t2⟩
        exact ⟨t, ⟨by linarith, by linarith⟩, (cut _).2 ⟨t1, t2⟩, Or.inl rfl⟩
      · rintro t - mt
        exact Or.inl ⟨((cut _).1 mt).1.le, ((cut _).1 mt).2.le⟩
  rw [K.cls v hv, ← g3] at hb
  rw [K.cls v hv] at ha
  have ess : ¬ g.Nullhomotopic := fun k => by
    rw [(class_none dehn g2 g4).2 k] at hb; exact absurd hb (by simp)
  have bd : Bounds i g := dehn.1 g g2 ess g4
  have cJ := per_cont G₀.len G₀.cont' G₀.closed'
  have cy := per_cont G₀.len G₀.cont G₀.closed
  have shift : ∀ {X : Type u} (f : ℝ → X) (t t' : ℝ), t = t' ∨ t = t' + L v →
      per f (L v) t = per f (L v) t' := by
    rintro X f t t' (rfl | rfl)
    exacts [rfl, per_add G₀.len _]
  have hω : ∀ r, (∃ t ∈ Icc 0 (L v), t ∉ Cut d z' c ∧ (r = t ∨ r = t + L v)) →
      per (crv' d Φ' ξ γ' L C v z') (L v) r ∈
        range fun t => per (crv' d Φ' ξ γ' L (insert c C) v z') (L v) (L v * t) := by
    rintro r ⟨t, tI, nt, e⟩
    refine ⟨t / L v, ?_⟩
    beta_reduce
    rw [mul_div_cancel₀ _ G.len.ne', shift _ _ _ e, per_eq G.len G.closed' tI,
      per_eq G.len G₀.closed' tI, same' t nt]
  obtain ⟨g', a1, a2, a3, a4⟩ := push_off hp hi g2 bd
    (ω := fun t => per (crv' d Φ' ξ γ' L (insert c C) v z') (L v) (L v * t))
    ((per_cont G.len G.cont' G.closed').comp (by fun_prop))
    (fun t => by beta_reduce; rw [G.per_lift, g1]) rr cJ.continuousOn cy.continuousOn
    (fun t _ => G₀.per_lift t) (hω r e1) (hω r' e2) (by
      intro t ht k
      obtain ⟨t', tI, mt, e⟩ := e3 t ht
      rw [shift _ _ _ e, per_eq G₀.len G₀.closed (Ico_subset_Icc_self tI), g3] at k
      obtain ⟨s, sI, e⟩ := k
      exact new t' s tI mt sI e.symm)
  have n' : (i.comp g').Nullhomotopic := a2.null i g4
  rw [class_congr dehn g2 a1 g4 n' a2.symm] at hb
  refine near_of_disjoint ha hb (disjoint_left.2 ?_)
  rintro _ ⟨t, ht, rfl⟩ k
  by_cases mt : t ∈ Cut d z' c
  · refine disjoint_left.1 a4 k ?_
    rcases e4 t ht mt with q | q
    · exact ⟨t, q, per_eq G₀.len G₀.closed (Ico_subset_Icc_self ht)⟩
    · exact ⟨_, q, (per_add G₀.len t).trans (per_eq G₀.len G₀.closed (Ico_subset_Icc_self ht))⟩
  · refine disjoint_left.1 a3 k ?_
    rw [g3]; exact ⟨t, ht, same t mt⟩

end DiskGraphs
