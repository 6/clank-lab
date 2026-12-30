/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Two curves that share an arc: along the arc, either their sides agree or they are opposite.
-/
import Count

open Set Topology

namespace DiskGraphs

variable {S M E : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace E]
  {p : E → M} {i : S → M} {K K' : Set S} {W W' : Set E} {h h' : E → Prop}

/-- Near a point of a curve there are points over the surface on both sides of the curve. -/
theorem near_points (hp : IsLocalHomeomorph p) (hi : Continuous i) {P : S} {e₀ : E}
    (e : p e₀ = i P) (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (hs : P ∈ φ.source) (h0 : φ P = 0)
    {N : Set S} (hN : N ∈ 𝓝 P) {O : Set E} (hO : O ∈ 𝓝 e₀) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ y ∈ N, ∃ e ∈ O, p e = i y ∧ 0 < σ * (φ y).2 := by
  let q := hp.localInverseAt e₀
  have q0 : q (i P) = e₀ := by rw [← e]; exact hp.localInverseAt_apply_self
  have qs : i P ∈ q.source := by rw [← e]; exact hp.apply_self_mem_localInverseAt_source
  let y : ℝ → S := fun r => φ.symm (0, σ * r)
  have T0 : (0 : ℝ × ℝ) ∈ φ.target := by rw [← h0]; exact φ.map_source hs
  have y0 : y 0 = P := by
    have : φ.symm 0 = P := by rw [← h0, φ.left_inv hs]
    simp only [y, mul_zero]; exact this
  have cr : Continuous fun r : ℝ => ((0 : ℝ), σ * r) := by fun_prop
  have cy : ContinuousAt y 0 := by
    refine ContinuousAt.comp (f := fun r : ℝ => ((0 : ℝ), σ * r)) ?_ cr.continuousAt
    simp only [mul_zero]; exact φ.symm.continuousAt T0
  have c1 : ∀ᶠ r in 𝓝 (0 : ℝ), ((0 : ℝ), σ * r) ∈ φ.target := by
    refine cr.continuousAt.eventually_mem (φ.open_target.mem_nhds ?_)
    simp only [mul_zero]; exact T0
  have c2 : ∀ᶠ r in 𝓝 (0 : ℝ), y r ∈ N := cy.eventually_mem (by rw [y0]; exact hN)
  have ci : ContinuousAt (fun r => i (y r)) 0 := hi.continuousAt.comp cy
  have c3 : ∀ᶠ r in 𝓝 (0 : ℝ), i (y r) ∈ q.source :=
    ci.eventually_mem (by rw [y0]; exact q.open_source.mem_nhds qs)
  have c4 : ∀ᶠ r in 𝓝 (0 : ℝ), q (i (y r)) ∈ O := by
    refine ContinuousAt.eventually_mem (f := fun r => q (i (y r))) ?_ (by rw [y0, q0]; exact hO)
    refine ContinuousAt.comp (g := q) (f := fun r => i (y r)) ?_ ci
    rw [y0]; exact q.continuousAt qs
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (c1.and (c2.and (c3.and c4)))
  obtain ⟨a1, a2, a3, a4⟩ := hε (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  refine ⟨y (ε / 2), a2, _, a4, hp.apply_localInverseAt_of_mem a3, ?_⟩
  simp only [y]
  rw [φ.right_inv a1]
  have : 0 < σ * σ := mul_self_pos.2 hσ
  simp only
  nlinarith

/-- Two changes cancel. -/
theorem flip_flip {a b c d : Prop} (g1 : a ↔ ¬ b) (g2 : c ↔ ¬ d) : (a ↔ c) ↔ (b ↔ d) := by
  tauto

/-- A point over the surface that is not over the curve `K`. -/
def Off (p : E → M) (i : S → M) (K : Set S) (e : E) : Prop := ∃ y, y ∉ K ∧ p e = i y

theorem share_local (hp : IsLocalHomeomorph p) (hi : IsEmbedding i) (H : Sides p i K W h)
    (H' : Sides p i K' W' h') {P : S} {e₀ : E} (e : p e₀ = i P) (w : e₀ ∈ W) (w' : e₀ ∈ W')
    (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (hs : P ∈ φ.source) (h0 : φ P = 0)
    (l : ∀ Q ∈ φ.source, Q ∈ K ↔ (φ Q).2 = 0) (l' : ∀ Q ∈ φ.source, Q ∈ K' ↔ (φ Q).2 = 0) :
    (∀ O ∈ 𝓝 e₀, ∃ x ∈ O, Off p i K x) ∧
    ∃ O ∈ 𝓝 e₀, ∀ x ∈ O, ∀ x' ∈ O, Off p i K x → Off p i K x' →
      ((h x ↔ h' x) ↔ (h x' ↔ h' x')) := by
  constructor
  · intro O hO
    obtain ⟨y, hy, x, hx, k, s⟩ := near_points hp hi.continuous e φ hs h0
      (φ.open_source.mem_nhds hs) hO 1 one_ne_zero
    exact ⟨x, hx, y, fun w => by rw [(l y hy).1 w] at s; simp at s, k⟩
  obtain ⟨N1, hN1, O1, hO1, f1⟩ := H.flip P e₀ φ w e hs h0 l
  obtain ⟨N2, hN2, O2, hO2, f2⟩ := H'.flip P e₀ φ w' e hs h0 l'
  let N := N1 ∩ N2 ∩ φ.source
  have hN : N ∈ 𝓝 P := Filter.inter_mem (Filter.inter_mem hN1 hN2) (φ.open_source.mem_nhds hs)
  obtain ⟨U, hU, UN⟩ : ∃ U ∈ 𝓝 (i P), i ⁻¹' U ⊆ N := by
    rw [hi.isInducing.nhds_eq_comap] at hN; exact Filter.mem_comap.1 hN
  have hO3 : p ⁻¹' U ∈ 𝓝 e₀ := hp.continuous.continuousAt.preimage_mem_nhds (by rw [e]; exact hU)
  have hO : O1 ∩ O2 ∩ p ⁻¹' U ∈ 𝓝 e₀ := Filter.inter_mem (Filter.inter_mem hO1 hO2) hO3
  refine ⟨_, hO, ?_⟩
  -- a point on each side to compare with
  obtain ⟨a, ha, x, hx, ka, sa⟩ := near_points hp hi.continuous e φ hs h0 hN hO 1 one_ne_zero
  obtain ⟨b, hb, y, hy, kb, sb⟩ := near_points hp hi.continuous e φ hs h0 hN hO (-1) (by norm_num)
  have key : ∀ t ∈ O1 ∩ O2 ∩ p ⁻¹' U, Off p i K t → ((h t ↔ h' t) ↔ (h x ↔ h' x)) := by
    have xy : (h y ↔ h' y) ↔ (h x ↔ h' x) := by
      have g1 := f1 b hb.1.1 a ha.1.1 y hy.1.1 x hx.1.1 kb ka (by linarith) (by linarith)
      have g2 := f2 b hb.1.2 a ha.1.2 y hy.1.2 x hx.1.2 kb ka (by linarith) (by linarith)
      exact flip_flip g1 g2
    rintro t ht ⟨r, hr, kr⟩
    have rN : r ∈ N := UN (by rw [mem_preimage, ← kr]; exact ht.2)
    rcases lt_trichotomy (φ r).2 0 with s | s | s
    · have g1 := f1 r rN.1.1 a ha.1.1 t ht.1.1 x hx.1.1 kr ka s (by linarith)
      have g2 := f2 r rN.1.2 a ha.1.2 t ht.1.2 x hx.1.2 kr ka s (by linarith)
      exact flip_flip g1 g2
    · exact absurd ((l r rN.2).2 s) hr
    · have g1 := f1 b hb.1.1 r rN.1.1 y hy.1.1 t ht.1.1 kb kr (by linarith) s
      have g2 := f2 b hb.1.2 r rN.1.2 y hy.1.2 t ht.1.2 kb kr (by linarith) s
      exact (flip_flip g1 g2).symm.trans xy
  intro t ht t' ht' o o'
  exact (key t ht o).trans (key t' ht' o').symm

/-- **Along a common arc the two pairs of sides agree everywhere, or are opposite everywhere.** -/
theorem share_arc (hp : IsLocalHomeomorph p) (hi : IsEmbedding i) (H : Sides p i K W h)
    (H' : Sides p i K' W' h') {c : ℝ → E} {y : ℝ → S} {a b : ℝ} (ab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (lift : ∀ t ∈ Icc a b, p (c t) = i (y t))
    (hW : ∀ t ∈ Icc a b, c t ∈ W ∧ c t ∈ W')
    (l : ∀ t ∈ Icc a b, ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), y t ∈ φ.source ∧ φ (y t) = 0 ∧
      (∀ Q ∈ φ.source, Q ∈ K ↔ (φ Q).2 = 0) ∧ ∀ Q ∈ φ.source, Q ∈ K' ↔ (φ Q).2 = 0) :
    ∃ O ∈ 𝓝 (c a), ∃ O' ∈ 𝓝 (c b), ∀ x ∈ O, ∀ x' ∈ O', Off p i K x → Off p i K x' →
      ((h x ↔ h' x) ↔ (h x' ↔ h' x')) := by
  have loc : ∀ t ∈ Icc a b, (∀ O ∈ 𝓝 (c t), ∃ x ∈ O, Off p i K x) ∧
      ∃ O ∈ 𝓝 (c t), ∀ x ∈ O, ∀ x' ∈ O, Off p i K x → Off p i K x' →
        ((h x ↔ h' x) ↔ (h x' ↔ h' x')) := by
    intro t ht
    obtain ⟨φ, h1, h2, h3, h4⟩ := l t ht
    exact share_local hp hi H H' (lift t ht) (hW t ht).1 (hW t ht).2 φ h1 h2 h3 h4
  -- the relation between the sides near the time `t`
  let A : Set ℝ := {t | ∃ O ∈ 𝓝 (c t), ∀ x ∈ O, Off p i K x → (h x ↔ h' x)}
  let B : Set ℝ := {t | ∃ O ∈ 𝓝 (c t), ∀ x ∈ O, Off p i K x → ¬ (h x ↔ h' x)}
  have cover : ∀ t ∈ Icc a b, t ∈ A ∨ t ∈ B := by
    intro t ht
    obtain ⟨d, O, hO, k⟩ := loc t ht
    obtain ⟨x, hx, ox⟩ := d O hO
    by_cases w : h x ↔ h' x
    · exact Or.inl ⟨O, hO, fun x' hx' ox' => (k x hx x' hx' ox ox').1 w⟩
    · exact Or.inr ⟨O, hO, fun x' hx' ox' w' => w ((k x hx x' hx' ox ox').2 w')⟩
  have disj : ∀ t ∈ Icc a b, ¬ (t ∈ A ∧ t ∈ B) := by
    rintro t ht ⟨⟨O, hO, k⟩, O', hO', k'⟩
    obtain ⟨x, hx, ox⟩ := (loc t ht).1 _ (Filter.inter_mem hO hO')
    exact k' x hx.2 ox (k x hx.1 ox)
  have opn : ∀ Z : E → Prop, ∀ t ∈ Icc a b,
      (∃ O ∈ 𝓝 (c t), ∀ x ∈ O, Off p i K x → Z x) →
      ∀ᶠ s in 𝓝[Icc a b] t, ∃ O ∈ 𝓝 (c s), ∀ x ∈ O, Off p i K x → Z x := by
    rintro Z t ht ⟨O, hO, k⟩
    obtain ⟨O2, h1, h2, h3⟩ := mem_nhds_iff.1 hO
    filter_upwards [(hc t ht).eventually_mem (h2.mem_nhds h3)] with s hs
    exact ⟨O, Filter.mem_of_superset (h2.mem_nhds hs) h1, k⟩
  have all : ∀ t ∈ Icc a b, (a ∈ A ↔ t ∈ A) := by
    have pc : IsPreconnected (Icc a b) := isPreconnected_Icc
    have ma : a ∈ Icc a b := ⟨le_rfl, ab⟩
    intro t ht
    refine pc.induction₂' (fun x y => (x ∈ A ↔ y ∈ A)) ?_ ?_ ma ht
    · intro x hx
      rcases cover x hx with w | w
      · filter_upwards [opn _ x hx w] with s hs
        exact ⟨iff_of_true w hs, iff_of_true hs w⟩
      · filter_upwards [opn _ x hx w, self_mem_nhdsWithin] with s hs hs'
        have n1 : x ∉ A := fun q => disj x hx ⟨q, w⟩
        have n2 : s ∉ A := fun q => disj s hs' ⟨q, hs⟩
        exact ⟨iff_of_false n1 n2, iff_of_false n2 n1⟩
    · intro x y z _ _ _ k k'; exact k.trans k'
  have mb : b ∈ Icc a b := ⟨ab, le_rfl⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, ab⟩
  rcases cover a ma with w | w
  · obtain ⟨O, hO, k⟩ := w
    obtain ⟨O', hO', k'⟩ := (all b mb).1 ⟨O, hO, k⟩
    exact ⟨O, hO, O', hO', fun x hx x' hx' o o' => iff_of_true (k x hx o) (k' x' hx' o')⟩
  · have nb : b ∈ B := (cover b mb).resolve_left fun q => disj a ma ⟨(all b mb).2 q, w⟩
    obtain ⟨O, hO, k⟩ := w
    obtain ⟨O', hO', k'⟩ := nb
    exact ⟨O, hO, O', hO', fun x hx x' hx' o o' => iff_of_false (k x hx o) (k' x' hx' o')⟩

end DiskGraphs
