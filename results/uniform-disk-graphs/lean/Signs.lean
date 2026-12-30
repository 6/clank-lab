/-
Copyright (c) 2026. Released under the Apache 2.0 license.

At the two ends of a chord the curve crosses the guide in opposite directions.
-/
import TrivialSides
import Flat
import Share

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)}

/-- A simple closed curve with a closed lift is trivial in the 3-manifold. So it bounds a disk, in
the 3-manifold or on the surface, and has two sides. -/
theorem sides_of (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i) {g : ℝ → S}
    {g' : ℝ → E} {L : ℝ} (hL : 0 < L) (cg : ContinuousOn g (Icc 0 L)) (gi : InjOn g (Ico 0 L))
    (gc : g 0 = g L) (cg' : ContinuousOn g' (Icc 0 L)) (gc' : g' 0 = g' L)
    (l : ∀ t ∈ Icc 0 L, p (g' t) = i (g t)) :
    ∃ h, Sides p i (g '' Ico 0 L) (g' '' Icc 0 L) h := by
  let D : Loop S := ⟨wrap g L, wrap_cont hL cg gc⟩
  have c' := wrap_cont hL cg' gc'
  have ll : ∀ θ, p (wrap g' L θ) = i (wrap g L θ) := by
    intro θ
    obtain ⟨s, hs, r, e⟩ := wrap_surj (g := g) hL θ
    have m : s / L ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hL.le, (div_lt_one hL).2 hs.2⟩
    rw [e, r, wrap_Ico m, mul_div_cancel₀ _ hL.ne']
    exact l s (Ico_subset_Icc_self hs)
  have cc : Continuous fun t : ℝ => wrap g' L (t : UnitAddCircle) :=
    c'.comp (AddCircle.continuous_mk' 1)
  have null : (i.comp D).Nullhomotopic :=
    null_of_closed hp cc (fun t => ll _) 0 (by simp only [AddCircle.coe_add_period])
  have inj : D.Simple := wrap_inj hL gi
  obtain ⟨h, H⟩ : ∃ h, Sides p i (range D) (range fun t : ℝ => wrap g' L (t : UnitAddCircle)) h := by
    by_cases tr : D.Nullhomotopic
    · exact trivial_sides hp hi (dehn.2 D inj tr) cc (fun t => ll _)
    · exact exists_sides hp hi (dehn.1 D inj tr null) cc (fun t => ll _)
  refine ⟨h, ?_⟩
  have e1 : range D = g '' Ico 0 L := wrap_range hL
  have e2 : range (fun t : ℝ => wrap g' L (t : UnitAddCircle)) = g' '' Icc 0 L := by
    rw [← wrap_range' hL gc']
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨t, rfl⟩
  rwa [e1, e2] at H

variable {V : Type*} {d : Drawing V (deck p)} {C : Finset (ℕ × ℕ)} {v : V}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : ℝ → S} {γ' : ℝ → E}
  {L : ℝ} {z : ℕ}

open Classical in
/-- The chords of a cut system on `v` that lie strictly under the chord `c`. -/
noncomputable def under (d : Drawing V (deck p)) (C : Finset (ℕ × ℕ)) (v : V) (c : ℕ × ℕ) :
    Finset (ℕ × ℕ) := C.filter fun e => d.own e.1 = v ∧ c.1 < e.1 ∧ e.2 < c.2

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace M] in
theorem mem_under {c e : ℕ × ℕ} : e ∈ under d C v c ↔ On d C v e ∧ c.1 < e.1 ∧ e.2 < c.2 := by
  simp [under, On, and_assoc]

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace M] in
/-- A chord with an end under `c` lies under `c`. -/
theorem under_of (h : d.Ok C v) {c e : ℕ × ℕ} (hc : On d C v c) (he : On d C v e) {w : ℕ}
    (hw : w = e.1 ∨ w = e.2) (h1 : c.1 < w) (h2 : w < c.2) : e ∈ under d C v c := by
  have ne : c ≠ e := by rintro rfl; omega
  obtain ⟨n1, n2, n3, n4⟩ := h.ends c hc.1 e he.1 hc.2 he.2 ne
  have l := h.pos c hc.1 e he.1 hc.2 he.2
  obtain ⟨k, -⟩ := h.chord e he.1 he.2
  unfold Drawing.Link Drawing.Und at l
  rw [mem_under]
  refine ⟨he, ?_⟩
  omega

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace M] in
theorem ok_under (h : d.Ok C v) {c : ℕ × ℕ} (hc : On d C v c) : d.Ok (under d C v c) v where
  chord e he hv := h.chord e (mem_under.1 he).1.1 hv
  ends e he e' he' := h.ends e (mem_under.1 he).1.1 e' (mem_under.1 he').1.1
  place e he e' he' := h.place e (mem_under.1 he).1.1 e' (mem_under.1 he').1.1
  pos e he e' he' := h.pos e (mem_under.1 he).1.1 e' (mem_under.1 he').1.1
  clear e he u hv hu hU := by
    obtain ⟨oe, a, b⟩ := mem_under.1 he
    have := h.clear e oe.1 u hv hu hU
    unfold Drawing.Surv at this; push Not at this
    obtain ⟨f, hf, hfv, hfu⟩ := this
    have hf' : u = f.1 ∨ u = f.2 := by tauto
    have := under_of h hc ⟨hf, hfv.trans hu.2⟩ hf' (by have := hU.1; omega) (by have := hU.2; omega)
    intro sv
    have := sv f this hfv
    tauto

/-- The path `G` from `l + 1/4` on for the time `m`, closed up by a segment in a strip. -/
noncomputable def splice {X : Type*} (G : ℝ → X) (ψ : ℝ × ℝ → X) (l m xa xb τ t : ℝ) : X :=
  if t ≤ m then G (l + 1 / 4 + t) else ψ (xb + (xa - xb) * (t - m), τ * ((t - m) / 2 - 1 / 4))

theorem splice_cont {X : Type*} [TopologicalSpace X] {G : ℝ → X} {ψ : ℝ × ℝ → X}
    {l m xa xb τ : ℝ} (hG : ContinuousOn G (Icc (l + 1 / 4) (l + 1 / 4 + m)))
    (hψ : ContinuousOn ψ Strip)
    (mem : ∀ r ∈ Icc (0 : ℝ) 1, (xb + (xa - xb) * r, τ * (r / 2 - 1 / 4)) ∈ Strip)
    (e : G (l + 1 / 4 + m) = ψ (xb, τ * (-(1 / 4)))) :
    ContinuousOn (splice G ψ l m xa xb τ) (Icc 0 (m + 1)) := by
  have c1 : ContinuousOn (splice G ψ l m xa xb τ) (Icc 0 m) := by
    refine ContinuousOn.congr (f := fun t => G (l + 1 / 4 + t)) ?_ fun t ht => if_pos ht.2
    exact hG.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have c2 : ContinuousOn (splice G ψ l m xa xb τ) (Icc m (m + 1)) := by
    refine ContinuousOn.congr
      (f := fun t => ψ (xb + (xa - xb) * (t - m), τ * ((t - m) / 2 - 1 / 4))) ?_ fun t ht => ?_
    · exact hψ.comp (by fun_prop) fun t ht => mem (t - m) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · unfold splice
      split_ifs with k
      · have : t = m := le_antisymm k ht.1
        rw [this, e]; congr 1; ext <;> simp
      · rfl
  refine (c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc).mono fun t ht => ?_
  by_cases k : t ≤ m
  · exact Or.inl ⟨ht.1, k⟩
  · exact Or.inr ⟨(not_le.1 k).le, ht.2⟩

set_option maxHeartbeats 1000000 in
theorem signs_step (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i)
    (P : Places d v) (Q : Position d v Φ ξ γ L) (R : Lifted p i d v Φ Φ' ξ γ γ' L)
    (hΦ : Φ.source = Strip) (flat : ∀ t, FlatAt (range γ) (γ t)) (h : d.Ok C v) {c : ℕ × ℕ}
    (hc : On d C v c) (hin : ∀ e ∈ under d C v c, (d.up e.1 ↔ ¬ d.up e.2)) :
    d.up c.1 ↔ ¬ d.up c.2 := by
  by_contra wrong
  have same : d.up c.1 ↔ d.up c.2 := by tauto
  have h' := ok_under h hc
  have hs' : ∀ e, On d (under d C v c) v e → (d.up e.1 ↔ ¬ d.up e.2) := fun e he => hin e he.1
  have T := R.track hp Q.toTrack
  obtain ⟨ha, hb, lo4, gap4, hiL, l, l'⟩ := chord_facts P Q.toTrack h hc
  have pq := Q.coord_lt _ _ l l'
  obtain ⟨a, ea⟩ : ∃ a, a = d.eLo c := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = d.eHi c := ⟨_, rfl⟩
  have pa : d.pl a = d.lo c := by rw [ea, pl_eLo]
  have pb : d.pl b = d.hi c := by rw [eb, pl_eHi]
  rw [← ea] at ha
  rw [← eb] at hb
  have ab : (a = c.1 ∧ b = c.2) ∨ (a = c.2 ∧ b = c.1) := by rw [ea, eb]; exact e_cases c
  obtain ⟨z, hz⟩ : ∃ z, z = d.lo c + 1 := ⟨_, rfl⟩
  have sva : d.Surv (under d C v c) a := by
    intro e he hv
    have := mem_under.1 he
    obtain ⟨k, -⟩ := h.chord e this.1.1 this.1.2
    omega
  have svb : d.Surv (under d C v c) b := by
    intro e he hv
    have := mem_under.1 he
    obtain ⟨k, -⟩ := h.chord e this.1.1 this.1.2
    omega
  have sma : d.Same (under d C v c) v z (d.pl a) := by
    intro e he hv
    have := far_hit P h' ha sva e ⟨he, hv⟩
    rw [ins_iff, ins_iff]; omega
  have smb : d.Same (under d C v c) v z (d.pl b) := by
    intro e he hv
    rw [sma e he hv]
    have := h.place e (mem_under.1 he).1.1 c hc.1 hv hc.2
    rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
    exacts [this, this.symm]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = sg (d.up a) := ⟨_, rfl⟩
  have hτ' : sg (d.up b) = τ := by
    rw [hτ]; rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> simp only [same]
  have ττ : τ = 1 ∨ τ = -1 := by
    rw [hτ]; rcases sg_cases (d.up a) with ⟨-, r⟩ | ⟨-, r⟩ <;> simp [r]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = strips d v Φ' a := ⟨_, rfl⟩
  have hψb : strips d v Φ' b = ψ := by
    have := strips_chord (Φ' := Φ') h c hc
    rw [hψ]; rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, this]
  have cψ : ContinuousOn ψ Strip := by rw [hψ]; exact T.strip_cont a
  have pψ : ∀ q ∈ Strip, p (ψ q) = i (Φ q) := by
    intro q hq; rw [hψ]; simp only [strips]; rw [deck_proj (p := p), R.strip q hq]
  have cΦ : ContinuousOn Φ Strip := by rw [← hΦ]; exact Φ.continuousOn
  let lo : ℝ := d.lo c
  let hi' : ℝ := d.hi c
  have L0 := Q.len
  let g := drawn d (fun _ => Φ) ξ γ L (under d C v c) v z
  let g' := drawn d (strips d v Φ') ξ γ' L (under d C v c) v z
  have cg : ContinuousOn g (Icc 0 L) := drawn_cont P Q.toTrack h' (fun _ _ => rfl) hs'
  have cg' : ContinuousOn g' (Icc 0 L) := drawn_cont P T h' (strips_chord h') hs'
  have gi : InjOn g (Ico 0 L) := drawn_inj P Q h'
  have gc : g 0 = g L := drawn_closed P Q.toTrack h' Q.closed
  have gc' : g' 0 = g' L := drawn_closed P T h' R.closed
  have gl : ∀ t ∈ Icc 0 L, p (g' t) = i (g t) := fun t ht => drawn_lift P Q.toTrack R h' ht
  have small : ∀ s ∈ Ioo (-2 : ℝ) 2, |s| < 3 := fun s hs => abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ga : ∀ s ∈ Ioo (-2 : ℝ) 2, g (lo + s) = Φ (ξ a, τ * s) ∧ g' (lo + s) = ψ (ξ a, τ * s) := by
    intro s hs
    have e : lo + s = d.pl a + s := by rw [pa]
    have k : |lo + s - d.pl a| < 3 := by rw [e, add_sub_cancel_left]; exact small s hs
    constructor
    · change drawn _ _ _ _ _ _ _ _ _ = _
      rw [drawn_hit' P h' ha sva sma k, e, Q.fiber a ha s hs, hτ]
    · change drawn _ _ _ _ _ _ _ _ _ = _
      rw [drawn_hit' P h' ha sva sma k, e, T.fiber a ha s hs, hτ, hψ]
  have gb : ∀ s ∈ Ioo (-2 : ℝ) 2, g (hi' + s) = Φ (ξ b, τ * s) ∧ g' (hi' + s) = ψ (ξ b, τ * s) := by
    intro s hs
    have e : hi' + s = d.pl b + s := by rw [pb]
    have k : |hi' + s - d.pl b| < 3 := by rw [e, add_sub_cancel_left]; exact small s hs
    constructor
    · change drawn _ _ _ _ _ _ _ _ _ = _
      rw [drawn_hit' P h' hb svb smb k, e, Q.fiber b hb s hs, hτ']
    · change drawn _ _ _ _ _ _ _ _ _ = _
      rw [drawn_hit' P h' hb svb smb k, e, T.fiber b hb s hs, hτ', hψb]
  -- between the two hits the curve does not come near the guide
  have btw : ∀ r ∈ Icc (0 : ℝ) 1, ξ c.1 ≤ ξ b + (ξ a - ξ b) * r ∧
      ξ b + (ξ a - ξ b) * r ≤ ξ c.2 := by
    intro r hr
    have k1 := mul_nonneg (sub_pos.2 pq).le hr.1
    have k2 := mul_nonneg (sub_pos.2 pq).le (sub_nonneg.2 hr.2)
    rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> constructor <;> nlinarith
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  have box : ∀ t ∈ Icc 0 L, ∀ r ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ 1 / 2 →
      g t = Φ (ξ b + (ξ a - ξ b) * r, y) → r = 0 ∨ r = 1 := by
    intro t ht r hr y hy e
    obtain ⟨b1, b2⟩ := btw r hr
    have y' := abs_le.1 hy
    have ms : (ξ b + (ξ a - ξ b) * r, y) ∈ Strip :=
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have nab : ξ a ≠ ξ b := by
      rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> intro w <;> linarith
    rcases drawn_strip P Q h' ht ms e with ⟨f, -, -, -, -, -, k, -⟩ | ⟨-, u, hu, -, qe, sm⟩
    · simp only at k; linarith
    · obtain ⟨su, -⟩ := sm (by simp only; linarith)
      have xe : ξ b + (ξ a - ξ b) * r = ξ u := congrArg Prod.fst qe
      rw [xe] at b1 b2
      have u1 : c.1 ≤ u := by
        by_contra w; exact absurd (Q.coord_lt _ _ (not_le.1 w) (l.trans l')) (by linarith)
      have u2 : u ≤ c.2 := by
        by_contra w; exact absurd (Q.coord_lt _ _ (not_le.1 w) hu.1) (by linarith)
      have u3 : u = c.1 ∨ u = c.2 := by
        by_contra w
        have U : Drawing.Und c u := by unfold Drawing.Und; omega
        refine h.clear c hc.1 u hc.2 hu U ?_
        intro e he hv
        by_contra w'
        have w'' : u = e.1 ∨ u = e.2 := by by_contra q; exact w' (not_or.1 q)
        have := su e (under_of h hc ⟨he, hv.trans hu.2⟩ w'' U.1 U.2) hv
        rcases w'' with r | r
        · exact this.1 r
        · exact this.2 r
      have : u = a ∨ u = b := by omega
      rcases this with r1 | r1 <;> rw [r1] at xe
      · right
        have : (ξ a - ξ b) * (r - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 nab)]
      · left
        have : (ξ a - ξ b) * r = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 nab)
  have nab : ξ a ≠ ξ b := by
    rcases ab with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> intro w <;> linarith
  have mem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ 1 / 2 → (ξ b + (ξ a - ξ b) * r, y) ∈ Strip := by
    intro r hr y hy
    obtain ⟨b1, b2⟩ := btw r hr
    have y' := abs_le.1 hy
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have ysm : ∀ r ∈ Icc (0 : ℝ) 1, |τ * (r / 2 - 1 / 4)| ≤ 1 / 4 := by
    intro r hr
    rcases ττ with k | k <;> rw [k, abs_le] <;> constructor <;> linarith [hr.1, hr.2]
  -- the second curve: along the first one from one hit to the other, and back through the strip
  obtain ⟨m, hm⟩ : ∃ m, m = hi' - lo - 1 / 2 := ⟨_, rfl⟩
  have m3 : 3 ≤ m := by rw [hm]; simp only [lo, hi']; linarith
  have lo4' : 4 ≤ lo := lo4
  have hiL' : hi' + 2 ≤ L := hiL
  have mg : Icc (lo + 1 / 4) (lo + 1 / 4 + m) ⊆ Icc 0 L := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let k := splice g Φ lo m (ξ a) (ξ b) τ
  let k' := splice g' ψ lo m (ξ a) (ξ b) τ
  have eb1 : lo + 1 / 4 + m = hi' + (-(1 / 4)) := by rw [hm]; ring
  have ms : ∀ r ∈ Icc (0 : ℝ) 1, (ξ b + (ξ a - ξ b) * r, τ * (r / 2 - 1 / 4)) ∈ Strip :=
    fun r hr => mem r hr _ ((ysm r hr).trans (by norm_num))
  have ck : ContinuousOn k (Icc 0 (m + 1)) := splice_cont (cg.mono mg) cΦ ms (by
    rw [eb1]; exact (gb _ (by norm_num)).1)
  have ck' : ContinuousOn k' (Icc 0 (m + 1)) := splice_cont (cg'.mono mg) cψ ms (by
    rw [eb1]; exact (gb _ (by norm_num)).2)
  have k1 : ∀ t ≤ m, k t = g (lo + 1 / 4 + t) ∧ k' t = g' (lo + 1 / 4 + t) := fun t ht =>
    ⟨if_pos ht, if_pos ht⟩
  have k2 : ∀ t, ¬ t ≤ m → k t = Φ (ξ b + (ξ a - ξ b) * (t - m), τ * ((t - m) / 2 - 1 / 4)) ∧
      k' t = ψ (ξ b + (ξ a - ξ b) * (t - m), τ * ((t - m) / 2 - 1 / 4)) := fun t ht =>
    ⟨if_neg ht, if_neg ht⟩
  have kc : k 0 = k (m + 1) := by
    rw [(k1 0 (by linarith)).1, (k2 (m + 1) (by linarith)).1, add_zero,
      (ga (1 / 4) (by norm_num)).1]
    congr 1; ext <;> simp only <;> ring
  have kc' : k' 0 = k' (m + 1) := by
    rw [(k1 0 (by linarith)).2, (k2 (m + 1) (by linarith)).2, add_zero,
      (ga (1 / 4) (by norm_num)).2]
    congr 1; ext <;> simp only <;> ring
  have kl : ∀ t ∈ Icc 0 (m + 1), p (k' t) = i (k t) := by
    intro t ht
    by_cases w : t ≤ m
    · rw [(k1 t w).1, (k1 t w).2]
      exact gl _ ⟨by linarith [ht.1], by linarith⟩
    · rw [(k2 t w).1, (k2 t w).2]
      exact pψ _ (ms _ ⟨by linarith, by linarith [ht.2]⟩)
  have inΦ : ∀ q ∈ Strip, q ∈ Φ.source := fun q hq => by rw [hΦ]; exact hq
  have τ0 : τ ≠ 0 := by rcases ττ with w | w <;> rw [w] <;> norm_num
  -- a point of the strip on the first part, and one on the second part, are different
  have mix : ∀ t ∈ Icc 0 (m + 1), t ≤ m → ∀ r ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ 1 / 2 →
      k t ≠ Φ (ξ b + (ξ a - ξ b) * r, y) := by
    intro t ht w r hr y hy e
    rw [(k1 t w).1] at e
    rcases box _ ⟨by linarith [ht.1], by linarith⟩ r ⟨hr.1.le, hr.2.le⟩ y hy e with w | w
    · linarith [hr.1]
    · linarith [hr.2]
  have ki : InjOn k (Ico 0 (m + 1)) := by
    intro t ht s hs e
    by_cases w : t ≤ m <;> by_cases w' : s ≤ m
    · rw [(k1 t w).1, (k1 s w').1] at e
      have := gi ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ e
      linarith
    · rw [(k2 s w').1] at e
      exact absurd e (mix t (Ico_subset_Icc_self ht) w _ ⟨by linarith, by linarith [hs.2]⟩ _
        ((ysm _ ⟨by linarith, by linarith [hs.2]⟩).trans (by norm_num)))
    · rw [(k2 t w).1] at e
      exact absurd e.symm (mix s (Ico_subset_Icc_self hs) w' _ ⟨by linarith, by linarith [ht.2]⟩ _
        ((ysm _ ⟨by linarith, by linarith [ht.2]⟩).trans (by norm_num)))
    · rw [(k2 t w).1, (k2 s w').1] at e
      have := congrArg Prod.snd (Φ.injOn (inΦ _ (ms _ ⟨by linarith, by linarith [ht.2]⟩))
        (inΦ _ (ms _ ⟨by linarith, by linarith [hs.2]⟩)) e)
      have := mul_left_cancel₀ τ0 this
      linarith
  obtain ⟨H, HH⟩ := sides_of hp hi dehn L0 cg gi gc cg' gc' gl
  obtain ⟨H', HH'⟩ := sides_of hp hi dehn (by linarith : 0 < m + 1) ck ki kc ck' kc' kl
  -- along the common arc
  have arc : ∀ t ∈ Icc (lo + 3 / 8) (hi' - 3 / 8), t ∈ Ioo 0 L ∧ t - lo - 1 / 4 ∈ Ioo 0 m := by
    intro t ht
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], ?_⟩
    rw [hm]; linarith [ht.2]
  obtain ⟨O1, hO1, O2, hO2, share⟩ := share_arc hp.isLocalHomeomorph hi HH HH'
    (c := g') (y := g) (a := lo + 3 / 8) (b := hi' - 3 / 8) (by linarith)
    (cg'.mono fun t ht => Ioo_subset_Icc_self (arc t ht).1)
    (fun t ht => gl t (Ioo_subset_Icc_self (arc t ht).1))
    (fun t ht => ⟨⟨t, Ioo_subset_Icc_self (arc t ht).1, rfl⟩, ⟨t - lo - 1 / 4,
      ⟨(arc t ht).2.1.le, by linarith [(arc t ht).2.2]⟩, by
        rw [(k1 _ (arc t ht).2.2.le).2]; congr 1; ring⟩⟩)
    (fun t ht => by
      obtain ⟨a1, a2⟩ := arc t ht
      obtain ⟨φ, f1, f2, ε, ε0, f3⟩ := drawn_straight (z := z) P Q hΦ h' hs' flat a1
      have kt : k (t - lo - 1 / 4) = g t := by
        rw [(k1 _ a2.2.le).1]; congr 1; ring
      obtain ⟨N1, o1, n1, s1, l1⟩ := flat_line cg gi gc a1 φ f1 f2 ⟨ε, ε0, f3⟩
      obtain ⟨N2, o2, n2, s2, l2⟩ := flat_line ck ki kc
        (t := t - lo - 1 / 4) ⟨a2.1, by linarith [a2.2]⟩ φ (by rw [kt]; exact f1)
        (by rw [kt]; exact f2) ⟨min ε (m - (t - lo - 1 / 4)), lt_min ε0 (by linarith [a2.2]),
          fun s hs => by
            obtain ⟨w1, w2⟩ := lt_min_iff.1 hs
            have w3 := (abs_lt.1 w2).2
            rw [(k1 s (by linarith)).1]
            refine f3 _ ?_
            rw [show lo + 1 / 4 + s - t = s - (t - lo - 1 / 4) by ring]; exact w1⟩
      rw [kt] at n2
      refine ⟨φ.restrOpen (N1 ∩ N2) (o1.inter o2), ?_, f2, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨f1, n1, n2⟩
      · intro Q hQ
        rw [OpenPartialHomeomorph.restrOpen_source] at hQ
        exact l1 Q hQ.2.1
      · intro Q hQ
        rw [OpenPartialHomeomorph.restrOpen_source] at hQ
        exact l2 Q hQ.2.2)
  -- two points beside the arc, joined by a segment that crosses only the second curve
  have oS : IsOpen Strip := isOpen_Ioo.prod isOpen_Ioo
  have near : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ 1 / 2 → ∀ O ∈ 𝓝 (ψ (ξ b + (ξ a - ξ b) * r, y)),
      ∀ᶠ r' in 𝓝 r, ψ (ξ b + (ξ a - ξ b) * r', y) ∈ O := by
    intro r hr y hy O hO
    have c1 : ContinuousAt ψ (ξ b + (ξ a - ξ b) * r, y) :=
      cψ.continuousAt (oS.mem_nhds (mem r hr y hy))
    have c2 : Continuous fun r' : ℝ => (ξ b + (ξ a - ξ b) * r', y) := by fun_prop
    exact (ContinuousAt.comp (f := fun r' : ℝ => (ξ b + (ξ a - ξ b) * r', y)) c1
      c2.continuousAt).eventually_mem hO
  have hy38 : ∀ s ∈ Icc (0 : ℝ) 1, |τ * (3 / 8 * (1 - 2 * s))| ≤ 1 / 2 := by
    intro s hs
    rcases ττ with w | w <;> rw [w, abs_le] <;> constructor <;> linarith [hs.1, hs.2]
  have e1 : g' (lo + 3 / 8) = ψ (ξ b + (ξ a - ξ b) * 1, τ * (3 / 8 * (1 - 2 * 0))) := by
    rw [(ga (3 / 8) (by norm_num)).2]; congr 1; ext <;> simp
  have e2 : g' (hi' - 3 / 8) = ψ (ξ b + (ξ a - ξ b) * 0, τ * (3 / 8 * (1 - 2 * 1))) := by
    rw [sub_eq_add_neg, (gb (-(3 / 8)) (by norm_num)).2]; congr 1; ext <;> simp only <;> ring
  rw [e1] at hO1
  rw [e2] at hO2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨ε1, ε10, n1⟩ := Metric.eventually_nhds_iff.1 (near 1 m1 _ (hy38 0 m0) O1 hO1)
  obtain ⟨ε2, ε20, n2⟩ := Metric.eventually_nhds_iff.1 (near 0 m0 _ (hy38 1 m1) O2 hO2)
  obtain ⟨δ, δ0, hδ⟩ := exists_between (lt_min (lt_min ε10 ε20) (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨hδ, δ4⟩ := lt_min_iff.1 hδ
  obtain ⟨δ1, δ2⟩ := lt_min_iff.1 hδ
  have q1 := n1 (y := 1 - δ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have q2 := n2 (y := δ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have ccl : Continuous cl := by fun_prop
  have clm : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cle : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let r : ℝ → ℝ := fun s => 1 - δ - (1 - 2 * δ) * cl s
  have rm : ∀ s, r s ∈ Ioo (0 : ℝ) 1 := by
    intro s
    have := clm s
    constructor <;> simp only [r] <;> nlinarith [this.1, this.2]
  let w : ℝ → ℝ × ℝ := fun s => (ξ b + (ξ a - ξ b) * r s, τ * (3 / 8 * (1 - 2 * cl s)))
  have cw : Continuous w := by fun_prop
  have wS : ∀ s, w s ∈ Strip := fun s => mem _ ⟨(rm s).1.le, (rm s).2.le⟩ _ (hy38 _ (clm s))
  have cy : Continuous fun s => Φ (w s) := cΦ.comp_continuous cw wS
  have cc : Continuous fun s => ψ (w s) := cψ.comp_continuous cw wS
  have ll : ∀ s, p (ψ (w s)) = i (Φ (w s)) := fun s => pψ _ (wS s)
  have gne : ∀ t ∈ Icc 0 L, ∀ s, g t ≠ Φ (w s) := by
    intro t ht s e
    rcases box t ht (r s) ⟨(rm s).1.le, (rm s).2.le⟩ _ (hy38 _ (clm s)) e with v | v
    · linarith [(rm s).1]
    · linarith [(rm s).2]
  have off : ∀ s, Off p i (g '' Ico 0 L) (ψ (w s)) := fun s =>
    ⟨Φ (w s), by rintro ⟨t, ht, e⟩; exact gne t (Ico_subset_Icc_self ht) s e, ll s⟩
  have c0 : ψ (w 0) ∈ O1 := by
    have : w 0 = (ξ b + (ξ a - ξ b) * (1 - δ), τ * (3 / 8 * (1 - 2 * 0))) := by
      simp only [w, r]; rw [cle 0 m0]; ext <;> simp only <;> ring
    rw [this]; exact q1
  have c1 : ψ (w 1) ∈ O2 := by
    have : w 1 = (ξ b + (ξ a - ξ b) * δ, τ * (3 / 8 * (1 - 2 * 1))) := by
      simp only [w, r]; rw [cle 1 m1]; ext <;> simp only <;> ring
    rw [this]; exact q2
  have A1 := share _ c0 _ c1 (off 0) (off 1)
  have A2 := HH.const (fun s => ψ (w s)) 0 1 zero_le_one cc.continuousOn fun s _ =>
    ⟨⟨_, (ll s).symm⟩, by
      rintro ⟨t, ht, e⟩
      have : i (g t) = i (Φ (w s)) := by rw [← gl t ht, ← ll s, e]
      exact gne t ht s (hi.injective this)⟩
  -- a point of the second curve in the box lies on the segment
  have seg : ∀ t ∈ Icc 0 (m + 1), ∀ r ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ 1 / 2 →
      k t = Φ (ξ b + (ξ a - ξ b) * r, y) → y = τ * (r / 2 - 1 / 4) := by
    intro t ht r hr y hy e
    by_cases v : t ≤ m
    · exact absurd e (mix t ht v r hr y hy)
    · rw [(k2 t v).1] at e
      have := Φ.injOn (inΦ _ (ms _ ⟨by linarith, by linarith [ht.2]⟩))
        (inΦ _ (mem r ⟨hr.1.le, hr.2.le⟩ y hy)) e
      have x1 : ξ b + (ξ a - ξ b) * (t - m) = ξ b + (ξ a - ξ b) * r := congrArg Prod.fst this
      have y1 : τ * ((t - m) / 2 - 1 / 4) = y := congrArg Prod.snd this
      have : t - m = r := mul_left_cancel₀ (sub_ne_zero.2 nab) (by linarith)
      rw [← y1, this]
  have segm : ∀ r ∈ Ioo (0 : ℝ) 1, k (m + r) = Φ (ξ b + (ξ a - ξ b) * r, τ * (r / 2 - 1 / 4)) ∧
      k' (m + r) = ψ (ξ b + (ξ a - ξ b) * r, τ * (r / 2 - 1 / 4)) := by
    intro r hr
    have := k2 (m + r) (by linarith [hr.1])
    simpa only [add_sub_cancel_left] using this
  -- where the segment meets it
  have cross : ∀ s ∈ Icc (0 : ℝ) 1, τ * (3 / 8 * (1 - 2 * cl s)) = τ * (r s / 2 - 1 / 4) →
      s = 1 / 2 := by
    intro s hs e
    have := mul_left_cancel₀ τ0 e
    simp only [r] at this
    rw [cle s hs] at this
    have : (1 - 2 * s) * (1 / 8 + δ / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with v | v <;> linarith
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have rh : r (1 / 2) = 1 / 2 := by simp only [r]; rw [cle _ half]; ring
  have wh : w (1 / 2) = (ξ b + (ξ a - ξ b) * (1 / 2), τ * ((1 / 2) / 2 - 1 / 4)) := by
    simp only [w]; rw [rh, cle _ half]; ext <;> simp only <;> ring
  have A3 := HH'.count cy cc ll 0 {1 / 2} 1 zero_le_one
    (by intro t ht; rw [Finset.mem_singleton] at ht; rw [ht]; norm_num)
    (by
      intro s hs
      rw [Finset.mem_singleton]
      constructor
      · rintro ⟨t, ht, e⟩
        have e' : k t = Φ (w s) := hi.injective (by rw [← kl t ht, ← ll s, e])
        exact cross s hs (seg t ht (r s) (rm s) _ (hy38 _ (clm s)) e')
      · rintro rfl
        refine ⟨m + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [wh]; exact (segm (1 / 2) (by norm_num)).2)
    (by
      intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      let f : ℝ → ℝ := fun x => τ * ((x - ξ b) / (ξ a - ξ b) / 2 - 1 / 4)
      have cf : Continuous f := by fun_prop
      have fr : ∀ r, f (ξ b + (ξ a - ξ b) * r) = τ * (r / 2 - 1 / 4) := by
        intro r; simp only [f]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.2 nab)]
      let Bx : Set (ℝ × ℝ) := {q | 0 < (q.1 - ξ b) / (ξ a - ξ b) ∧ (q.1 - ξ b) / (ξ a - ξ b) < 1 ∧
        |q.2| < 1 / 2}
      have oB : IsOpen Bx := by
        have : Continuous fun q : ℝ × ℝ => (q.1 - ξ b) / (ξ a - ξ b) := by fun_prop
        exact (isOpen_lt continuous_const this).inter ((isOpen_lt this continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
      have oN := Φ.symm.isOpen_inter_preimage oB
      have w12 : w (1 / 2) ∈ Bx := by
        rw [wh]
        have : (ξ b + (ξ a - ξ b) * (1 / 2) - ξ b) / (ξ a - ξ b) = 1 / 2 := by
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.2 nab)]
        refine ⟨?_, ?_, ?_⟩ <;> simp only
        · rw [this]; norm_num
        · rw [this]; norm_num
        · norm_num
      have shw : ∀ s, chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2))) (Φ (w s)) =
          (ξ b + (ξ a - ξ b) * r s - (ξ b + (ξ a - ξ b) * (1 / 2)),
            τ * (3 / 8 * (1 - 2 * cl s)) - τ * (r s / 2 - 1 / 4)) := by
        intro s
        rw [chartBy_apply _ _ (inΦ _ (wS s)), ← fr]; rfl
      refine ⟨(chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2)))).restrOpen _ oN, ?_, ?_, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.restrOpen_source, chartBy_source]
        have := Φ.map_source (inΦ _ (wS (1 / 2)))
        exact ⟨this, this, by rw [mem_preimage, Φ.left_inv (inΦ _ (wS _))]; exact w12⟩
      · refine (shw (1 / 2)).trans ?_
        rw [rh, cle _ half]; ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> ring
      · intro X hX
        rw [OpenPartialHomeomorph.restrOpen_source] at hX
        obtain ⟨-, X1, X2, X3, X4⟩ := hX
        obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm X := ⟨_, rfl⟩
        have Xq : X = Φ q := by rw [hq, Φ.right_inv X1]
        rw [← hq] at X2 X3 X4
        have qs : q ∈ Φ.source := by rw [hq]; exact Φ.map_target X1
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (q.1 - ξ b) / (ξ a - ξ b) := ⟨_, rfl⟩
        rw [← hρ] at X2 X3
        have q1 : q.1 = ξ b + (ξ a - ξ b) * ρ := by
          rw [hρ, mul_div_cancel₀ _ (sub_ne_zero.2 nab)]; ring
        have qq : q = (ξ b + (ξ a - ξ b) * ρ, q.2) := Prod.ext q1 rfl
        have : (((chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2)))).restrOpen _ oN) X).2 =
            q.2 - τ * (ρ / 2 - 1 / 4) := by
          change ((chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2)))) X).2 = _
          rw [Xq, chartBy_apply _ _ qs, ← fr, ← q1]; rfl
        rw [this]
        constructor
        · rintro ⟨t, ht, e⟩
          rw [Xq, qq] at e
          rw [seg t (Ico_subset_Icc_self ht) ρ ⟨X2, X3⟩ _ X4.le e, sub_self]
        · intro e
          refine ⟨m + ρ, ⟨by linarith, by linarith⟩, ?_⟩
          rw [(segm ρ ⟨X2, X3⟩).1, Xq]
          congr 1; exact Prod.ext q1.symm (by simp only; linarith)
      · refine ⟨1 / 2, by norm_num, fun s hs s' hs' => ?_⟩
        have ms : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have ms' : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have v1 := congrArg Prod.snd (shw s)
        have v2 := congrArg Prod.snd (shw s')
        have v3 : ∀ s ∈ Icc (0 : ℝ) 1, τ * (3 / 8 * (1 - 2 * cl s)) - τ * (r s / 2 - 1 / 4) =
            τ * ((1 - 2 * s) * (1 / 8 + δ / 2)) := by
          intro s hs; simp only [r]; rw [cle s hs]; ring
        simp only at v1 v2
        rw [v3 s ms] at v1
        rw [v3 s' ms'] at v2
        change ((chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2)))) (Φ (w s))).2 *
          ((chartBy Φ (shear f cf (ξ b + (ξ a - ξ b) * (1 / 2)))) (Φ (w s'))).2 < 0
        rw [v1, v2]
        have tt : τ * τ = 1 := by rcases ττ with w | w <;> rw [w] <;> norm_num
        have : τ * ((1 - 2 * s) * (1 / 8 + δ / 2)) * (τ * ((1 - 2 * s') * (1 / 8 + δ / 2))) =
            (τ * τ) * (((1 - 2 * s) * (1 - 2 * s')) * (1 / 8 + δ / 2) ^ 2) := by ring
        rw [this, tt, one_mul]
        refine mul_neg_of_neg_of_pos ?_ (by positivity)
        exact mul_neg_of_pos_of_neg (by linarith [hs.2]) (by linarith [hs'.1]))
  rw [Finset.card_singleton] at A3
  have A4 : ¬ Even 1 := by decide
  revert A1 A2 A3 A4
  generalize H (ψ (w 0)) = a1
  generalize H (ψ (w 1)) = a2
  generalize H' (ψ (w 0)) = a3
  generalize H' (ψ (w 1)) = a4
  generalize Even 1 = a5
  intro A1 A2 A3 A4
  exact A4 (A3.1 (by
    constructor
    · intro x; by_cases y : a1
      · exact (A1.1 (iff_of_true y x)).1 (A2.1 y)
      · by_contra z
        exact y (A2.2 (by_contra fun y' => y ((A1.2 (iff_of_false y' z)).2 x)))
    · intro x; by_cases y : a2
      · exact (A1.2 (iff_of_true y x)).1 (A2.2 y)
      · by_contra z
        exact y (A2.1 (by_contra fun y' => y ((A1.1 (iff_of_false y' z)).2 x)))))

/-- **Opposite directions at the two ends of every chord.** -/
theorem signs (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i)
    (P : Places d v) (Q : Position d v Φ ξ γ L) (R : Lifted p i d v Φ Φ' ξ γ γ' L)
    (hΦ : Φ.source = Strip) (flat : ∀ t, FlatAt (range γ) (γ t)) (h : d.Ok C v) :
    ∀ c, On d C v c → (d.up c.1 ↔ ¬ d.up c.2) := by
  have key : ∀ n, ∀ c, On d C v c → c.2 - c.1 = n → (d.up c.1 ↔ ¬ d.up c.2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hn
      refine signs_step hp hi dehn P Q R hΦ flat h hc fun e he => ?_
      obtain ⟨oe, e1, e2⟩ := mem_under.1 he
      obtain ⟨k, -⟩ := h.chord e oe.1 oe.2
      exact ih (e.2 - e.1) (by omega) e oe rfl
  exact fun c hc => key _ c hc rfl

end DiskGraphs

