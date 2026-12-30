/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The curves of a scene cross each other at all their common points.
-/
import Per

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}

/-- Near a hit of the region the curve of the region is a fiber. -/
theorem Scene.near_hit (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v) {u : ℕ}
    (hu : d.Hit v u) (sv : d.Surv C u) (hs : d.Same C v z (d.pl u)) {s : ℝ}
    (ht : |s - d.pl u| < 2) :
    s ∈ Ioo 0 (L v) ∧
    per (crv d Φ ξ γ L C v z) (L v) s = Φ (ξ u, sg (d.up u) * (s - d.pl u)) ∧
    per (crv' d Φ' ξ γ' L C v z) (L v) s = d.H v (d.pl u) • Φ' (ξ u, sg (d.up u) * (s - d.pl u)) := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have T := (Z.lifted v hv vx).track hp Q.toTrack
  have t' := abs_lt.1 ht
  have m := P.mod u hu
  have m4 : (4 : ℝ) ≤ d.pl u := by exact_mod_cast (by omega : 4 ≤ d.pl u)
  have mL := Q.place_lt u hu
  have sI : s ∈ Ioo 0 (L v) := ⟨by linarith, by linarith⟩
  have s3 : |s - d.pl u| < 3 := by linarith
  refine ⟨sI, ?_, ?_⟩
  · rw [per_eq G.len G.closed (Ioo_subset_Icc_self sI)]
    exact (drawn_hit' P h hu sv hs s3).trans (Z.fib hv vx hu ht).1
  · rw [per_eq G.len G.closed' (Ioo_subset_Icc_self sI)]
    refine (drawn_hit' P h hu sv hs s3).trans ?_
    have := T.fiber u hu (s - d.pl u) t'
    rwa [add_sub_cancel] at this

/-- Near a crossing of the region the curve of the region is the original curve. -/
theorem Scene.near_cr (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v) {m : ℕ}
    (hm : m % 4 = 2) (mL : (m : ℝ) < L v) (hs : d.Same C v z m) :
    ∀ᶠ s in 𝓝 (m : ℝ), per (crv d Φ ξ γ L C v z) (L v) s = γ v s ∧
      per (crv' d Φ' ξ γ' L C v z) (L v) s = γ' v s := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have P := Z.places v hv vx
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  filter_upwards [Icc_mem_nhds (show (0 : ℝ) < m by linarith) mL,
    Metric.ball_mem_nhds (m : ℝ) (show (0 : ℝ) < 1 by norm_num)] with s h1 h2
  rw [Metric.mem_ball, Real.dist_eq] at h2
  have off := same_off (z := z) (by norm_num) (far_two P h hm) hs (t := s) (by push_cast; linarith)
  exact ⟨(per_eq G.len G.closed h1).trans (drawn_off off),
    (per_eq G.len G.closed' h1).trans (drawn_off off)⟩

/-- The height of the cap along `c` over a point of the guide. -/
noncomputable def capH (d : Drawing V (deck p)) (ξ : ℕ → ℝ) (z : ℕ) (c : ℕ × ℕ) (X : ℝ) : ℝ :=
  sg (d.Above c z) * (1 - dep (ξ c.1) (ξ c.2) X)

omit [T2Space S] [TopologicalSpace S] [TopologicalSpace M] [T2Space E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
theorem capH_cont (c : ℕ × ℕ) : Continuous (capH d ξ z c) := by
  have := dep_cont (ξ c.1) (ξ c.2)
  unfold capH; fun_prop

/-- Near an inner point of a cap the curve of the region is a graph over the guide. -/
theorem Scene.near_cap (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v)
    {c : ℕ × ℕ} (hc : d.Cap C v z c) {t : ℝ} (ht : t ∈ Ico 0 (L v)) (mt : t ∈ Cut d z c) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ᶠ s in 𝓝 t, ∃ X, X = capX d ξ (L v) z c t + α * (s - t) ∧
      (X, capH d ξ z c X) ∈ Strip ∧
      per (crv d Φ ξ γ L C v z) (L v) s = Φ (X, capH d ξ z c X) ∧
      per (crv' d Φ' ξ γ' L C v z) (L v) s = d.H v (d.pl c.1) • Φ' (X, capH d ξ z c X) := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have T := (Z.lifted v hv vx).track hp Q.toTrack
  have oc : On d C v c := ⟨hc.1, hc.2.1⟩
  obtain ⟨-, -, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h oc
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  have pq := Q.coord_lt _ _ l l'
  -- the value at a time of the first period
  have val : ∀ r ∈ Icc 0 (L v), r ∈ CutC d z c →
      (capX d ξ (L v) z c r, capH d ξ z c (capX d ξ (L v) z c r)) ∈ Strip ∧
      crv d Φ ξ γ L C v z r = Φ (capX d ξ (L v) z c r, capH d ξ z c (capX d ξ (L v) z c r)) ∧
      crv' d Φ' ξ γ' L C v z r = d.H v (d.pl c.1) •
        Φ' (capX d ξ (L v) z c r, capH d ξ z c (capX d ξ (L v) z c r)) := by
    intro r hr mr
    obtain ⟨a, b⟩ := capX_mem P Q.toTrack h oc mr hr
    obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
    exact ⟨strip_mem _ y0 y1 (by linarith) (by linarith),
      (drawn_cap P h hc mr).trans (capPath_eq P Q.toTrack h oc r),
      (drawn_cap P h hc mr).trans (capPath_eq P T h oc r)⟩
  have ne : ξ (d.eLo c) - ξ (d.eHi c) ≠ 0 := by
    rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> intro e <;> linarith
  by_cases j : d.Ins c z
  · have M0 : 0 < L v - d.hi c + d.lo c + 2 := by linarith
    have X1 : ∀ r : ℝ, r ≤ d.lo c + 1 → capX d ξ (L v) z c r = ξ (d.eHi c) +
        (ξ (d.eLo c) - ξ (d.eHi c)) * ((L v - d.hi c + 1 + r) / (L v - d.hi c + d.lo c + 2)) := by
      intro r hr; unfold capX frac; rw [if_pos j, if_pos j, if_pos hr]
    have X2 : ∀ r : ℝ, ¬ r ≤ d.lo c + 1 → capX d ξ (L v) z c r = ξ (d.eHi c) +
        (ξ (d.eLo c) - ξ (d.eHi c)) * ((r - d.hi c + 1) / (L v - d.hi c + d.lo c + 2)) := by
      intro r hr; unfold capX frac; rw [if_pos j, if_pos j, if_neg hr]
    refine ⟨(ξ (d.eLo c) - ξ (d.eHi c)) / (L v - d.hi c + d.lo c + 2), div_ne_zero ne M0.ne', ?_⟩
    have side : t < d.lo c + 1 ∨ (d.hi c : ℝ) - 1 < t := by
      rcases mt with ⟨-, m⟩ | ⟨n, -⟩
      · exact m
      · exact absurd j n
    rcases side with m | m
    · filter_upwards [Iio_mem_nhds m, Ioi_mem_nhds (show -1 < t by linarith [ht.1])] with s s1 s2
      have s1' : s < d.lo c + 1 := s1
      have s2' : -1 < s := s2
      by_cases s0 : 0 ≤ s
      · obtain ⟨v1, v2, v3⟩ := val s ⟨s0, by linarith⟩ (Or.inl ⟨j, Or.inl s1'.le⟩)
        refine ⟨_, ?_, v1, ?_, ?_⟩
        · rw [X1 s s1'.le, X1 t m.le]; field_simp; ring
        · rw [per_eq G.len G.closed ⟨s0, by linarith⟩, v2]
        · rw [per_eq G.len G.closed' ⟨s0, by linarith⟩, v3]
      · have sI : s + L v ∈ Icc 0 (L v) := ⟨by linarith, by linarith⟩
        obtain ⟨v1, v2, v3⟩ := val (s + L v) sI (Or.inl ⟨j, Or.inr (by linarith)⟩)
        refine ⟨_, ?_, v1, ?_, ?_⟩
        · rw [X2 (s + L v) (by linarith), X1 t m.le]; field_simp; ring
        · rw [← per_add G.len, per_eq G.len G.closed sI, v2]
        · rw [← per_add G.len, per_eq G.len G.closed' sI, v3]
    · filter_upwards [Ioi_mem_nhds m, Iio_mem_nhds ht.2] with s s1 s2
      have s1' : (d.hi c : ℝ) - 1 < s := s1
      have s2' : s < L v := s2
      have sI : s ∈ Icc 0 (L v) := ⟨by linarith, s2'.le⟩
      obtain ⟨v1, v2, v3⟩ := val s sI (Or.inl ⟨j, Or.inr s1'.le⟩)
      refine ⟨_, ?_, v1, ?_, ?_⟩
      · rw [X2 s (by linarith), X2 t (by linarith)]; field_simp; ring
      · rw [per_eq G.len G.closed sI, v2]
      · rw [per_eq G.len G.closed' sI, v3]
  · have M0 : (0 : ℝ) < d.hi c - d.lo c + 2 := by linarith
    have X1 : ∀ r : ℝ, capX d ξ (L v) z c r = ξ (d.eLo c) +
        (ξ (d.eHi c) - ξ (d.eLo c)) * ((r - d.lo c + 1) / (d.hi c - d.lo c + 2)) := by
      intro r; unfold capX frac; rw [if_neg j, if_neg j]
    refine ⟨(ξ (d.eHi c) - ξ (d.eLo c)) / (d.hi c - d.lo c + 2),
      div_ne_zero (by intro e; exact ne (by linarith)) M0.ne', ?_⟩
    obtain ⟨m1, m2⟩ : (d.lo c : ℝ) - 1 < t ∧ t < d.hi c + 1 := by
      rcases mt with ⟨n, -⟩ | ⟨-, m⟩
      · exact absurd n j
      · exact m
    filter_upwards [Ioi_mem_nhds m1, Iio_mem_nhds m2] with s s1 s2
    have s1' : (d.lo c : ℝ) - 1 < s := s1
    have s2' : s < d.hi c + 1 := s2
    have sI : s ∈ Icc 0 (L v) := ⟨by linarith, by linarith⟩
    obtain ⟨v1, v2, v3⟩ := val s sI (Or.inr ⟨j, s1'.le, s2'.le⟩)
    refine ⟨_, ?_, v1, ?_, ?_⟩
    · rw [X1 s, X1 t]; field_simp; ring
    · rw [per_eq G.len G.closed sI, v2]
    · rw [per_eq G.len G.closed' sI, v3]

/-- A point of a cap that is not over an end of the chord is an inner point. -/
theorem Scene.cut_of (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {c : ℕ × ℕ} (hc : On d C v c) {t : ℝ} (mt : t ∈ CutC d z c)
    (n1 : capX d ξ (L v) z c t ≠ ξ c.1) (n2 : capX d ξ (L v) z c t ≠ ξ c.2) : t ∈ Cut d z c := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  obtain ⟨-, -, lo4, gp, hiL, l, l'⟩ := chord_facts P Q.toTrack h hc
  have nn : capX d ξ (L v) z c t ≠ ξ (d.eLo c) ∧ capX d ξ (L v) z c t ≠ ξ (d.eHi c) := by
    rcases e_cases (d := d) c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [⟨n1, n2⟩, ⟨n2, n1⟩]
  by_contra w
  rcases mt with ⟨j, mt⟩ | ⟨j, k1, k2⟩
  · have : t = d.lo c + 1 ∨ t = d.hi c - 1 := by
      by_contra n
      push Not at n
      exact w (Or.inl ⟨j, mt.imp (fun q => lt_of_le_of_ne q n.1)
        (fun q => lt_of_le_of_ne q n.2.symm)⟩)
    rcases this with rfl | rfl
    · refine nn.1 ?_
      unfold capX frac
      rw [if_pos j, if_pos j, if_pos le_rfl,
        show L v - d.hi c + 1 + ((d.lo c : ℝ) + 1) = L v - d.hi c + d.lo c + 2 by ring,
        div_self (by linarith)]
      ring
    · refine nn.2 ?_
      unfold capX frac
      rw [if_pos j, if_pos j, if_neg (by linarith),
        show (d.hi c : ℝ) - 1 - d.hi c + 1 = 0 by ring, zero_div]
      ring
  · have : t = d.lo c - 1 ∨ t = d.hi c + 1 := by
      by_contra n
      push Not at n
      exact w (Or.inr ⟨j, lt_of_le_of_ne k1 n.1.symm, lt_of_le_of_ne k2 n.2⟩)
    rcases this with rfl | rfl
    · refine nn.1 ?_
      unfold capX frac
      rw [if_neg j, if_neg j, show (d.lo c : ℝ) - 1 - d.lo c + 1 = 0 by ring, zero_div]
      ring
    · refine nn.2 ?_
      unfold capX frac
      rw [if_neg j, if_neg j, show (d.hi c : ℝ) + 1 - d.lo c + 1 = d.hi c - d.lo c + 2 by ring,
        div_self (by linarith)]
      ring

/-- The guide crosses the curve of a region at the hits of the region. -/
theorem Scene.pass_guide (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v) {u : ℕ}
    (hu : d.Hit v u) (sv : d.Surv C u) (hs : d.Same C v z (d.pl u)) :
    Pass (crv d Φ ξ γ L C v z '' Ico 0 (L v)) (γ x) (ξ u) := by
  have G := Z.good hp hi dehn hv vx h (z := z)
  have Q := Z.pos v hv vx
  have cu := Q.coord u hu.1
  have near := fun s hs' => Z.near_hit hp hi dehn hv vx h hu sv hs (s := s) hs'
  let H := (Homeomorph.prodComm ℝ ℝ).trans (shear (fun _ => ξ u) continuous_const 0)
  have Ha : ∀ q, H q = (q.2, q.1 - ξ u) := fun q => by
    change (q.2 - 0, q.1 - ξ u) = _; rw [sub_zero]
  have src : ∀ q ∈ Strip, q ∈ Φ.source := fun q hq => by rw [Z.strip]; exact hq
  have m0 : ∀ s : ℝ, |s - d.pl u| < 2 → (ξ u, sg (d.up u) * (s - d.pl u)) ∈ Strip :=
    fun s hs' => (Z.fib hv vx hu hs').2
  have z0 : |(d.pl u : ℝ) - d.pl u| < 2 := by simp
  have g0 : ∀ r ∈ Ioo (0 : ℝ) 1, (r, (0 : ℝ)) ∈ Strip := fun r hr => ⟨hr, by norm_num⟩
  refine pass_of G.len G.cont G.inj G.closed (s₀ := d.pl u) (chartBy Φ H) ?_ ?_ ?_ Z.guide_cont ?_ ?_
  · rw [chartBy_source, (near _ z0).2.1]; exact Φ.map_source (src _ (m0 _ z0))
  · rw [(near _ z0).2.1, chartBy_apply _ _ (src _ (m0 _ z0)), Ha]; simp
  · filter_upwards [Metric.ball_mem_nhds (d.pl u : ℝ) (show (0 : ℝ) < 2 by norm_num)] with s hs'
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    rw [(near s hs').2.1, chartBy_apply _ _ (src _ (m0 s hs')), Ha]; simp
  · rw [(near _ z0).2.1, (Z.guide _ cu).1]; simp
  · obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (ξ u) cu
    refine ⟨ε / 2, by linarith, fun s hs s' hs' e => ?_⟩
    have mem : ∀ s ∈ Icc (ξ u - ε / 2) (ξ u + ε / 2), s ∈ Ioo (0 : ℝ) 1 := fun s hs => hε (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    simp only at e
    rw [(Z.guide s (mem s hs)).1, (Z.guide s' (mem s' hs')).1,
      chartBy_apply _ _ (src _ (g0 s (mem s hs))), chartBy_apply _ _ (src _ (g0 s' (mem s' hs'))),
      Ha, Ha] at e
    simp only at e
    linarith

/-- Two original curves cross where they meet, also as parts of curves of regions. -/
theorem Scene.pass_cr (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (h : d.Ok C w) {m n : ℕ} (hc : d.Cr v w m n)
    (hs : d.Same C w z' n) {y : ℝ → S} (hy : Continuous y) (e : ∀ᶠ s in 𝓝 (m : ℝ), y s = γ v s) :
    Pass (crv d Φ ξ γ L C w z' '' Ico 0 (L w)) y m := by
  obtain ⟨⟨hv, hw, vx, wx, vw⟩, m2, n2, mL, nL, mn⟩ := (Z.cr v w m n).1 hc
  have G := Z.good hp hi dehn hw wx h (z := z')
  have Q := Z.pos v hv vx
  have near := Z.near_cr hp hi dehn hw wx h n2 nL hs
  have at' : per (crv d Φ ξ γ L C w z') (L w) n = γ w n := near.self_of_nhds.1
  have em : y m = γ v m := e.self_of_nhds
  obtain ⟨φ, h1, h2, h3⟩ := Z.cross v hv w hw vw (γ v m) ⟨_, rfl⟩ ⟨n, mn.symm⟩
  let ψ := φ.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  have ψs : ψ.source = φ.source := by simp [ψ]
  have ψa : ∀ Q, ψ Q = ((φ Q).2, (φ Q).1) := fun Q => rfl
  refine pass_of G.len G.cont G.inj G.closed (s₀ := n) ψ ?_ ?_ ?_ hy ?_ ?_
  · rw [at', ψs, ← mn]; exact h1
  · rw [at', ψa, ← mn, h2]; rfl
  · have : ContinuousAt (γ w) n := (Z.pos w hw wx).cont.continuousAt
    filter_upwards [near, this.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [← mn]; exact h1))]
      with s s1 s2
    rw [s1.1, ψa]
    exact ((h3 _ s2).2).1 ⟨s, rfl⟩
  · rw [em, at', mn]
  · have m0 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have : ∀ᶠ s in 𝓝 (m : ℝ), y s = γ v s ∧ s ∈ Ico 0 (L v) ∧ γ v s ∈ φ.source := by
      filter_upwards [e, Ico_mem_nhds (show (0 : ℝ) < m by linarith) mL,
        Q.cont.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds h1)] with s s1 s2 s3
      exact ⟨s1, s2, s3⟩
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨ε / 2, by linarith, fun s hs s' hs' e => ?_⟩
    have b : ∀ s ∈ Icc ((m : ℝ) - ε / 2) (m + ε / 2), dist s m < ε := fun s hs => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨a1, a2, a3⟩ := hε (b s hs)
    obtain ⟨b1, b2, b3⟩ := hε (b s' hs')
    simp only at e
    rw [a1, b1, ψa, ψa] at e
    simp only at e
    refine Q.inj a2 b2 (φ.injOn a3 b3 (Prod.ext e ?_))
    rw [((h3 _ a3).1).1 ⟨s, rfl⟩, ((h3 _ b3).1).1 ⟨s', rfl⟩]

/-- A path that runs over a cap of the curve of a region as a graph or a fiber crosses it, if its
height over the cap is injective. -/
theorem Scene.pass_cap (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hw : w ∈ A) (wx : w ≠ x) (h : d.Ok C w)
    {c : ℕ × ℕ} (hc : d.Cap C w z' c) {s₀ : ℝ} (hs : s₀ ∈ Ico 0 (L w)) (mc : s₀ ∈ Cut d z' c)
    {y : ℝ → S} (hy : Continuous y) {t : ℝ} {f : ℝ → ℝ × ℝ}
    (hf : ∀ᶠ s in 𝓝 t, f s ∈ Strip ∧ y s = Φ (f s)) (e : y t = crv d Φ ξ γ L C w z' s₀)
    (inj : ∃ ε > 0, InjOn (fun s => (f s).2 - capH d ξ z' c (f s).1) (Icc (t - ε) (t + ε))) :
    Pass (crv d Φ ξ γ L C w z' '' Ico 0 (L w)) y t := by
  have G := Z.good hp hi dehn hw wx h (z := z')
  obtain ⟨α, -, near⟩ := Z.near_cap hp hi dehn hw wx h hc hs mc
  have src : ∀ q ∈ Strip, q ∈ Φ.source := fun q hq => by rw [Z.strip]; exact hq
  let X := capX d ξ (L w) z' c s₀
  obtain ⟨X0, e0, m0, v0, -⟩ := near.self_of_nhds
  rw [sub_self, mul_zero, add_zero] at e0
  have Ha : ∀ q : ℝ × ℝ, shear (capH d ξ z' c) (capH_cont c) X q =
      (q.1 - X, q.2 - capH d ξ z' c q.1) := fun q => rfl
  refine pass_of G.len G.cont G.inj G.closed (s₀ := s₀)
    (chartBy Φ (shear (capH d ξ z' c) (capH_cont c) X)) ?_ ?_ ?_ hy ?_ ?_
  · rw [chartBy_source, v0]; exact Φ.map_source (src _ m0)
  · rw [v0, chartBy_apply _ _ (src _ m0), Ha, e0]; simp [X]
  · filter_upwards [near] with s hs
    obtain ⟨Y, -, m, v, -⟩ := hs
    rw [v, chartBy_apply _ _ (src _ m), Ha]; simp
  · rw [e, per_eq G.len G.closed (Ico_subset_Icc_self hs)]
  · obtain ⟨ε, ε0, inj⟩ := inj
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hf
    refine ⟨min ε (δ / 2), lt_min ε0 (by linarith), fun s hs s' hs' e => ?_⟩
    have m1 := min_le_left ε (δ / 2)
    have m2 := min_le_right ε (δ / 2)
    have b : ∀ s ∈ Icc (t - min ε (δ / 2)) (t + min ε (δ / 2)), dist s t < δ := fun s hs => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨a1, a2⟩ := hδ (b s hs)
    obtain ⟨b1, b2⟩ := hδ (b s' hs')
    simp only at e
    rw [a2, b2, chartBy_apply _ _ (src _ a1), chartBy_apply _ _ (src _ b1), Ha, Ha] at e
    exact inj ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ e

end DiskGraphs
