/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Lifts to the universal cover of the surface: what a cut does to the two ends of a lift.
-/
import Known

open Set Topology

namespace DiskGraphs

universe u

section Glue

variable {Y : Type*} [TopologicalSpace Y]

theorem glue_cont {f g : ℝ → Y} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (e : f b = g b) :
    ∃ R : ℝ → Y, ContinuousOn R (Icc a c) ∧ EqOn R f (Icc a b) ∧ EqOn R g (Icc b c) := by
  classical
  let R : ℝ → Y := fun t => if t ≤ b then f t else g t
  have R1 : EqOn R f (Icc a b) := fun t ht => if_pos ht.2
  have R2 : EqOn R g (Icc b c) := fun t ht => by
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this; exact (if_pos h).trans e
    · exact if_neg h
  refine ⟨R, ?_, R1, R2⟩
  rw [← Icc_union_Icc_eq_Icc ab bc]
  exact (hf.congr R1).union_of_isClosed (hg.congr R2) isClosed_Icc isClosed_Icc

end Glue

variable {S M E F : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [TopologicalSpace F]
  {p : E → M} {i : C(S, M)} {V : Type*} {A : Finset V} {x : V} {d : Drawing V (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : V → ℝ → S}
  {γ' : V → ℝ → E} {L : V → ℝ} {C : Finset (ℕ × ℕ)} {v w : V} {z z' : ℕ}
  {q : F → S} {ΦF : ℝ × ℝ → F}

/-- The coordinates of a point of a cap. -/
noncomputable def capQ (d : Drawing V (deck p)) (ξ : ℕ → ℝ) (L : ℝ) (z : ℕ) (c : ℕ × ℕ) (t : ℝ) :
    ℝ × ℝ := (capX d ξ L z c t, capH d ξ z c (capX d ξ L z c t))

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem Scene.capQ_facts (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {c : ℕ × ℕ} (hc : On d C v c) :
    ContinuousOn (capQ d ξ (L v) z c) (CutC d z c ∩ Icc 0 (L v)) ∧
    (∀ t ∈ CutC d z c ∩ Icc 0 (L v), capQ d ξ (L v) z c t ∈ Strip) ∧
    ∀ t, capPath d (fun _ => Φ) ξ (L v) z c t = Φ (capQ d ξ (L v) z c t) := by
  have P := Z.places v hv vx
  have Q := (Z.pos v hv vx).toTrack
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q h hc
  have fc := (frac_cont (z := z) P Q h hc).mono (inter_subset_left (t := Icc 0 (L v)))
  have cx : ContinuousOn (capX d ξ (L v) z c) (CutC d z c ∩ Icc 0 (L v)) := by
    unfold capX
    by_cases i : d.Ins c z
    · simp only [if_pos i]; exact continuousOn_const.add (continuousOn_const.mul fc)
    · simp only [if_neg i]; exact continuousOn_const.add (continuousOn_const.mul fc)
  refine ⟨cx.prodMk ((capH_cont c).comp_continuousOn cx), ?_, fun t => capPath_eq P Q h hc t⟩
  rintro t ⟨ht, hL⟩
  obtain ⟨a, b⟩ := capX_mem P Q h hc ht hL
  have p1 := Q.coord _ (l.trans l')
  have p2 := Q.coord _ l'
  obtain ⟨y0, y1⟩ := dep_mem p1.1 p2.2 a b
  exact strip_mem _ y0 y1 (by linarith) (by linarith)

/-- The ends of a cap lie on the fibers of the ends of its chord. -/
theorem Scene.capQ_end (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {c : ℕ × ℕ} (hc : On d C v c) {t : ℝ} (ht : t ∈ CutC d z c)
    (nt : t ∉ Cut d z c) (tI : t ∈ Icc 0 (L v)) {u : ℕ} (hu : d.Hit v u)
    (small : |t - d.pl u| < 2) :
    capQ d ξ (L v) z c t = (ξ u, sg (d.up u) * (t - d.pl u)) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have s := signs hp hi dehn P Q (Z.lifted v hv vx) Z.strip (Z.flat v hv) h
  obtain ⟨-, m, e⟩ := Z.capQ_facts (z := z) hv vx h hc
  have e1 := capPath_end P Q.toTrack h (fun _ _ => rfl) s hc ht nt
  obtain ⟨f1, f2⟩ := Z.fib hv vx hu small
  rw [e t, f1] at e1
  exact Q.strip_inj (m t ⟨ht, tI⟩) f2 e1

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Near a hit a lift runs along a fiber of a lifted strip. -/
theorem Scene.lift_fib (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hq : IsCoveringMap q)
    (cF : ContinuousOn ΦF Strip) (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (hv : v ∈ A) (vx : v ≠ x)
    {D : ℝ → S} {a : ℝ → F} (ca : ContinuousOn a (Icc 0 (L v)))
    (la : ∀ t ∈ Icc 0 (L v), q (a t) = D t) {u : ℕ} (hu : d.Hit v u)
    (Du : ∀ t : ℝ, |t - d.pl u| < 2 → D t = γ v t) {α : deck q}
    (e : a (d.pl u) = α • ΦF (ξ u, 0)) {t : ℝ} (ht : |t - d.pl u| < 2) :
    a t = α • ΦF (ξ u, sg (d.up u) * (t - d.pl u)) := by
  have m4 : (4 : ℝ) ≤ d.pl u := by
    have := (Z.places v hv vx).mod u hu; exact_mod_cast (by omega : 4 ≤ d.pl u)
  have mL := (Z.pos v hv vx).place_lt u hu
  have ab : ∀ s : ℝ, s ∈ Ioo ((d.pl u : ℝ) - 2) (d.pl u + 2) ↔ |s - d.pl u| < 2 := fun s => by
    rw [abs_lt]; constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have sub : Ioo ((d.pl u : ℝ) - 2) (d.pl u + 2) ⊆ Icc 0 (L v) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine hq.eqOn_of_comp_eqOn (s := Ioo ((d.pl u : ℝ) - 2) (d.pl u + 2)) (g₁ := a)
    (g₂ := fun s => α • ΦF (ξ u, sg (d.up u) * (s - d.pl u))) isPreconnected_Ioo (ca.mono sub)
    ((continuous_const_smul _).comp_continuousOn (cF.comp (by fun_prop) fun s hs =>
      (Z.fib hv vx hu ((ab s).1 hs)).2)) (fun s hs => ?_) (a := d.pl u)
    ⟨by linarith, by linarith⟩ (by simp only [sub_self, mul_zero]; exact e) ((ab t).2 ht)
  have s' := (ab s).1 hs
  simp only [Function.comp]
  rw [la s (sub hs), Du s s', deck_proj (p := q), lF _ (Z.fib hv vx hu s').2]
  exact (Z.fib hv vx hu s').1

/-- A lift of the curve of a region with a cap along `c` from a lift of the curve without the
cut. Here `α` and `β` are the labels of the two ends of the chord. -/
theorem Scene.cut_lift (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hq : IsCoveringMap q)
    (cF : ContinuousOn ΦF Strip) (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {c : ℕ × ℕ} (hc : d.Cap C v z c) {D : ℝ → S} {a : ℝ → F}
    (ca : ContinuousOn a (Icc 0 (L v))) (la : ∀ t ∈ Icc 0 (L v), q (a t) = D t)
    (off : ∀ t ∈ Icc 0 (L v), t ∉ CutC d z c → crv d Φ ξ γ L C v z t = D t)
    (Du : ∀ u, u = d.eLo c ∨ u = d.eHi c → ∀ t : ℝ, |t - d.pl u| < 2 → D t = γ v t) {α β : deck q}
    (e1 : a (d.lo c) = α • ΦF (ξ (d.eLo c), 0)) (e2 : a (d.hi c) = β • ΦF (ξ (d.eHi c), 0)) :
    ∃ b : ℝ → F, ContinuousOn b (Icc 0 (L v)) ∧
      (∀ t ∈ Icc 0 (L v), q (b t) = crv d Φ ξ γ L C v z t) ∧
      ((¬ d.Ins c z ∧ b 0 = a 0 ∧ b (L v) = (α * β⁻¹) • a (L v)) ∨
        (d.Ins c z ∧ b (d.lo c + 1) = a (d.lo c + 1) ∧ b (L v) = (β * α⁻¹) • b 0)) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have oc : On d C v c := ⟨hc.1, hc.2.1⟩
  have G := Z.good hp hi dehn hv vx h (z := z)
  obtain ⟨h1, h2, lo4, gp, hiL, -, -⟩ := chord_facts P Q.toTrack h oc
  obtain ⟨cQ, mQ, vQ⟩ := Z.capQ_facts (z := z) hv vx h oc
  have nQ := fun {t : ℝ} (a : t ∈ CutC d z c) (b : t ∉ Cut d z c) (c' : t ∈ Icc 0 (L v)) {u : ℕ}
    (hu : d.Hit v u) (s : |t - d.pl u| < 2) => Z.capQ_end hp hi dehn hv vx h oc a b c' hu s
  rw [← pl_eLo] at e1
  rw [← pl_eHi] at e2
  have f1 := fun {t : ℝ} (s : |t - d.pl (d.eLo c)| < 2) =>
    Z.lift_fib hq cF lF hv vx ca la h1 (Du _ (Or.inl rfl)) e1 s
  have f2 := fun {t : ℝ} (s : |t - d.pl (d.eHi c)| < 2) =>
    Z.lift_fib hq cF lF hv vx ca la h2 (Du _ (Or.inr rfl)) e2 s
  rw [pl_eLo] at f1
  rw [pl_eHi] at f2
  have cap : ∀ t ∈ CutC d z c, crv d Φ ξ γ L C v z t = Φ (capQ d ξ (L v) z c t) := fun t ht =>
    (drawn_cap P h hc ht).trans (vQ t)
  have sm : ∀ r e : ℝ, |e| < 2 → |r + e - r| < 2 := fun r e h => by rwa [add_sub_cancel_left]
  have sm' : ∀ r e : ℝ, |e| < 2 → |r - e - r| < 2 := fun r e h => by
    rwa [show r - e - r = -e by ring, abs_neg]
  have o1 : |(1 : ℝ)| < 2 := by norm_num
  have cdeck : ∀ (g : deck q) (s : Set ℝ), s ⊆ CutC d z c ∩ Icc 0 (L v) →
      ContinuousOn (fun t => g • ΦF (capQ d ξ (L v) z c t)) s := fun g s hs =>
    (continuous_const_smul _).comp_continuousOn (cF.comp (cQ.mono hs) fun t ht => mQ t (hs ht))
  by_cases j : d.Ins c z
  · -- the cap runs through the base point
    have s1 : Icc 0 ((d.lo c : ℝ) + 1) ⊆ CutC d z c ∩ Icc 0 (L v) := fun t ht =>
      ⟨Or.inl ⟨j, Or.inl ht.2⟩, ht.1, by linarith [ht.2]⟩
    have s3 : Icc ((d.hi c : ℝ) - 1) (L v) ⊆ CutC d z c ∩ Icc 0 (L v) := fun t ht =>
      ⟨Or.inl ⟨j, Or.inr ht.1⟩, by linarith [ht.1], ht.2⟩
    have s2 : Icc ((d.lo c : ℝ) + 1) (d.hi c - 1) ⊆ Icc 0 (L v) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have g1 : α • ΦF (capQ d ξ (L v) z c (d.lo c + 1)) = a (d.lo c + 1) := by
      rw [f1 (sm _ _ o1), nQ (s1 ⟨by linarith, le_rfl⟩).1 (fun k => by
        rcases k with ⟨-, k | k⟩ | ⟨k, -⟩
        · linarith
        · linarith
        · exact k j) (s1 ⟨by linarith, le_rfl⟩).2 h1 (by rw [pl_eLo]; exact sm _ _ o1), pl_eLo]
    have g2 : a (d.hi c - 1) = β • ΦF (capQ d ξ (L v) z c (d.hi c - 1)) := by
      rw [f2 (sm' _ _ o1), nQ (s3 ⟨le_rfl, by linarith⟩).1 (fun k => by
        rcases k with ⟨-, k | k⟩ | ⟨k, -⟩
        · linarith
        · linarith
        · exact k j) (s3 ⟨le_rfl, by linarith⟩).2 h2 (by rw [pl_eHi]; exact sm' _ _ o1), pl_eHi]
    obtain ⟨R, r1, r2, r3⟩ := glue_cont (by linarith) (by linarith) (cdeck α _ s1) (ca.mono s2) g1
    obtain ⟨b, b1, b2, b3⟩ := glue_cont (by linarith) (by linarith) r1 (cdeck β _ s3)
      ((r3 ⟨by linarith, le_rfl⟩).trans g2)
    have v1 : ∀ t ∈ Icc 0 ((d.lo c : ℝ) + 1), b t = α • ΦF (capQ d ξ (L v) z c t) := fun t ht =>
      (b2 ⟨ht.1, by linarith [ht.2]⟩).trans (r2 ht)
    have v2 : ∀ t ∈ Icc ((d.lo c : ℝ) + 1) (d.hi c - 1), b t = a t := fun t ht =>
      (b2 ⟨by linarith [ht.1], ht.2⟩).trans (r3 ht)
    refine ⟨b, b1, fun t ht => ?_, Or.inr ⟨j, v2 _ ⟨le_rfl, by linarith⟩, ?_⟩⟩
    · rcases le_total t (d.lo c + 1) with k | k
      · rw [v1 t ⟨ht.1, k⟩, deck_proj (p := q), lF _ (mQ t (s1 ⟨ht.1, k⟩)),
          cap t (s1 ⟨ht.1, k⟩).1]
      · rcases le_total t (d.hi c - 1) with k' | k'
        · rw [v2 t ⟨k, k'⟩, la t ht]
          by_cases m : t ∈ CutC d z c
          · -- only the two ends are left
            have : t = d.lo c + 1 ∨ t = d.hi c - 1 := by
              rcases m with ⟨-, m | m⟩ | ⟨m, -⟩
              · exact Or.inl (le_antisymm m k)
              · exact Or.inr (le_antisymm k' m)
              · exact absurd j m
            rcases this with rfl | rfl
            · rw [cap _ m, ← la _ ht, ← g1, deck_proj (p := q), lF _ (mQ _ ⟨m, ht⟩)]
            · rw [cap _ m, ← la _ ht, g2, deck_proj (p := q), lF _ (mQ _ ⟨m, ht⟩)]
          · exact (off t ht m).symm
        · rw [b3 ⟨k', ht.2⟩, deck_proj (p := q), lF _ (mQ t (s3 ⟨k', ht.2⟩)),
            cap t (s3 ⟨k', ht.2⟩).1]
    · rw [b3 ⟨by linarith, le_rfl⟩, v1 0 ⟨le_rfl, by linarith⟩, smul_smul, inv_mul_cancel_right]
      -- the cap is closed at the base point
      have M0 : (0 : ℝ) < L v - d.hi c + d.lo c + 2 := by linarith
      have : capX d ξ (L v) z c (L v) = capX d ξ (L v) z c 0 := by
        unfold capX frac
        rw [if_pos j, if_pos j, if_pos j, if_pos j, if_neg (by linarith), if_pos (by linarith)]
        congr 3; ring
      have cc : capQ d ξ (L v) z c (L v) = capQ d ξ (L v) z c 0 := by unfold capQ; rw [this]
      beta_reduce; rw [cc]
  · have s2 : Icc ((d.lo c : ℝ) - 1) (d.hi c + 1) ⊆ CutC d z c ∩ Icc 0 (L v) := fun t ht =>
      ⟨Or.inr ⟨j, ht.1, ht.2⟩, by linarith [ht.1], by linarith [ht.2]⟩
    have s1 : Icc 0 ((d.lo c : ℝ) - 1) ⊆ Icc 0 (L v) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have s3 : Icc ((d.hi c : ℝ) + 1) (L v) ⊆ Icc 0 (L v) := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have g1 : a (d.lo c - 1) = α • ΦF (capQ d ξ (L v) z c (d.lo c - 1)) := by
      rw [f1 (sm' _ _ o1), nQ (s2 ⟨le_rfl, by linarith⟩).1 (fun k => by
        rcases k with ⟨k, -⟩ | ⟨-, k, -⟩
        · exact j k
        · linarith) (s2 ⟨le_rfl, by linarith⟩).2 h1 (by rw [pl_eLo]; exact sm' _ _ o1), pl_eLo]
    have g2 : α • ΦF (capQ d ξ (L v) z c (d.hi c + 1)) = (α * β⁻¹) • a (d.hi c + 1) := by
      rw [f2 (sm _ _ o1), nQ (s2 ⟨by linarith, le_rfl⟩).1 (fun k => by
        rcases k with ⟨k, -⟩ | ⟨-, -, k⟩
        · exact j k
        · linarith) (s2 ⟨by linarith, le_rfl⟩).2 h2 (by rw [pl_eHi]; exact sm _ _ o1), pl_eHi,
        smul_smul, inv_mul_cancel_right]
    obtain ⟨R, r1, r2, r3⟩ := glue_cont (by linarith) (by linarith) (ca.mono s1) (cdeck α _ s2) g1
    obtain ⟨b, b1, b2, b3⟩ := glue_cont (g := fun t => (α * β⁻¹) • a t) (by linarith) (by linarith)
      r1 ((continuous_const_smul _).comp_continuousOn (ca.mono s3))
      ((r3 ⟨by linarith, le_rfl⟩).trans g2)
    have v1 : ∀ t ∈ Icc 0 ((d.lo c : ℝ) - 1), b t = a t := fun t ht =>
      (b2 ⟨ht.1, by linarith [ht.2]⟩).trans (r2 ht)
    have v2 : ∀ t ∈ Icc ((d.lo c : ℝ) - 1) (d.hi c + 1),
        b t = α • ΦF (capQ d ξ (L v) z c t) := fun t ht =>
      (b2 ⟨by linarith [ht.1], ht.2⟩).trans (r3 ht)
    refine ⟨b, b1, fun t ht => ?_, Or.inl ⟨j, v1 0 ⟨le_rfl, by linarith⟩, b3 ⟨by linarith, le_rfl⟩⟩⟩
    by_cases m : t ∈ CutC d z c
    · have m' : t ∈ Icc ((d.lo c : ℝ) - 1) (d.hi c + 1) := by
        rcases m with ⟨m, -⟩ | ⟨-, m⟩
        · exact absurd m j
        · exact m
      rw [v2 t m', deck_proj (p := q), lF _ (mQ t ⟨m, ht⟩), cap t m]
    · rw [off t ht m, ← la t ht]
      have : t ≤ d.lo c - 1 ∨ d.hi c + 1 ≤ t := by
        by_contra k
        push Not at k
        exact m (Or.inr ⟨j, k.1.le, k.2.le⟩)
      rcases this with k | k
      · rw [v1 t ⟨ht.1, k⟩]
      · rw [b3 ⟨k, ht.2⟩, deck_proj (p := q)]

end DiskGraphs
