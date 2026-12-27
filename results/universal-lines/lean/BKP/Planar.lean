import BKP.Basic

/-! A positively oriented plane curve has countably many non-smooth
points.

Route (continuity of `X` is not used).  At a point `t`, pick `s₀ < t < u₁`; the chords
`X t - X s` (`s₀ < s < t`) and `X u - X t` (`t < u < u₁`) all lie in the open cone spanned by
`E = X t - X s₀` and `D = X u₁ - X t`, and their cone slopes `det(E, d) / det(d, D)` increase
with the parameter.  Monotone limits give the one-sided tangents `P` (left) and `Q` (right),
with `det(P, Q) > 0` at a corner.  For corners `t < t'` the open cones between `P` and `Q` lie
on opposite sides of the chord `X t' - X t`, so they are disjoint open subsets of the plane,
and there are countably many. -/

open Set Filter Topology

namespace BKP

namespace PlanarAux

/-- `det [a, b]` of two plane vectors. -/
def det2 (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

lemma orient_eq₁ (A B C : Fin 2 → ℝ) : orient A B C = det2 (B - A) (C - A) := by
  simp [orient, det2]

lemma orient_eq₂ (A B C : Fin 2 → ℝ) : orient A B C = det2 (B - A) (C - B) := by
  simp [orient, det2]; ring

lemma orient_eq₃ (A B C : Fin 2 → ℝ) : orient A B C = det2 (C - A) (C - B) := by
  simp [orient, det2]; ring

lemma plucker (e d d' f : Fin 2 → ℝ) :
    det2 e d' * det2 d f - det2 e d * det2 d' f = det2 e f * det2 d d' := by
  simp only [det2]; ring

lemma cramer (a b m : Fin 2 → ℝ) : det2 a b • m = det2 m b • a + det2 a m • b := by
  ext i; fin_cases i <;> simp [det2] <;> ring

lemma det2_smul_left (c : ℝ) (a b : Fin 2 → ℝ) : det2 (c • a) b = c * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

lemma det2_smul_right (c : ℝ) (a b : Fin 2 → ℝ) : det2 a (c • b) = c * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

lemma ne_zero_of_det2 {y D : Fin 2 → ℝ} (h : det2 y D ≠ 0) : y ≠ 0 := by
  rintro rfl; simp [det2] at h

lemma inv_sqrt_pos {y : Fin 2 → ℝ} (hy : y ≠ 0) : 0 < (Real.sqrt (y ⬝ᵥ y))⁻¹ := by
  have h1 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have h2 : y ⬝ᵥ y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
  exact inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne h1 (Ne.symm h2)))

lemma unit2_smul {c : ℝ} (hc : 0 < c) (y : Fin 2 → ℝ) : unit2 (c • y) = unit2 y := by
  unfold unit2
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le, smul_smul, mul_inv]
  congr 1
  field_simp

lemma unit2_neg (y : Fin 2 → ℝ) : unit2 (-y) = -unit2 y := by
  simp [unit2]

lemma det2_unit2 (m y : Fin 2 → ℝ) :
    det2 m (unit2 y) = (Real.sqrt (y ⬝ᵥ y))⁻¹ * det2 m y :=
  det2_smul_right _ _ _

lemma continuousAt_unit2 {y : Fin 2 → ℝ} (hy : y ≠ 0) : ContinuousAt unit2 y := by
  have h : Real.sqrt (y ⬝ᵥ y) ≠ 0 := fun h0 => by
    have := inv_sqrt_pos hy
    rw [h0, inv_zero] at this
    exact lt_irrefl _ this
  have hc : Continuous fun y : Fin 2 → ℝ => Real.sqrt (y ⬝ᵥ y) :=
    Real.continuous_sqrt.comp (by unfold dotProduct; fun_prop)
  exact (hc.continuousAt.inv₀ h).smul continuousAt_id

/-- All ordered triples of `X` on `Ioo l r` are positively oriented. -/
def PosOriented (l r : ℝ) (X : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ r₁ ∈ Ioo l r, ∀ r₂ ∈ Ioo l r, ∀ r₃ ∈ Ioo l r, r₁ < r₂ → r₂ < r₃ →
    0 < orient (X r₁) (X r₂) (X r₃)

variable {l r : ℝ} {X : ℝ → Fin 2 → ℝ}

lemma chord_pos (hO : PosOriented l r X) {a b c : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
    (hc : c ∈ Ioo l r) (hab : a < b) (hbc : b < c) :
    0 < det2 (X b - X a) (X c - X a) ∧ 0 < det2 (X b - X a) (X c - X b) ∧
      0 < det2 (X c - X a) (X c - X b) := by
  have h := hO a ha b hb c hc hab hbc
  exact ⟨by rwa [orient_eq₁] at h, by rwa [orient_eq₂] at h, by rwa [orient_eq₃] at h⟩

/-- One-sided tangents exist at every point; they agree or turn counterclockwise. -/
lemma fan (hO : PosOriented l r X) {t : ℝ} (ht : t ∈ Ioo l r) :
    ∃ P Q : Fin 2 → ℝ, Tendsto (fun s => unit2 (X t - X s)) (𝓝[<] t) (𝓝 P) ∧
      Tendsto (fun u => unit2 (X u - X t)) (𝓝[>] t) (𝓝 Q) ∧ (P = Q ∨ 0 < det2 P Q) := by
  obtain ⟨s₀, hs₀l, hs₀t⟩ := exists_between ht.1
  obtain ⟨u₁, htu₁, hu₁r⟩ := exists_between ht.2
  have hs₀ : s₀ ∈ Ioo l r := ⟨hs₀l, hs₀t.trans ht.2⟩
  have hu₁ : u₁ ∈ Ioo l r := ⟨ht.1.trans htu₁, hu₁r⟩
  set E := X t - X s₀ with hEdef
  set D := X u₁ - X t with hDdef
  have hΔ : 0 < det2 E D := (chord_pos hO hs₀ ht hu₁ hs₀t htu₁).2.1
  set ρ : (Fin 2 → ℝ) → ℝ := fun d => det2 E d / det2 d D with hρdef
  have rep : ∀ d, 0 < det2 d D → unit2 d = unit2 (E + ρ d • D) := by
    intro d hd
    have hd' : d = (det2 d D / det2 E D) • (E + ρ d • D) := by
      have hc := cramer E D d
      rw [smul_add, smul_smul]
      have : det2 d D / det2 E D * ρ d = det2 E d / det2 E D := by
        simp only [hρdef]; field_simp
      rw [this]
      ext i
      have hi := congrFun hc i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
      field_simp
      linarith
    conv_lhs => rw [hd']
    exact unit2_smul (div_pos hd hΔ) _
  have mono : ∀ d d', 0 < det2 d D → 0 < det2 d' D → 0 < det2 d d' → ρ d < ρ d' := by
    intro d d' hd hd' hdd'
    simp only [hρdef]
    rw [div_lt_div_iff₀ hd hd']
    have := plucker E d d' D
    nlinarith [mul_pos hΔ hdd']
  have hu_mem : ∀ u ∈ Ioo t u₁, u ∈ Ioo l r := fun u hu => ⟨ht.1.trans hu.1, hu.2.trans hu₁r⟩
  have hs_mem : ∀ s ∈ Ioo s₀ t, s ∈ Ioo l r := fun s hs => ⟨hs₀l.trans hs.1, hs.2.trans ht.2⟩
  have gD : ∀ u ∈ Ioo t u₁, 0 < det2 (X u - X t) D := fun u hu =>
    (chord_pos hO ht (hu_mem u hu) hu₁ hu.1 hu.2).1
  have gE : ∀ u ∈ Ioo t u₁, 0 < det2 E (X u - X t) := fun u hu =>
    (chord_pos hO hs₀ ht (hu_mem u hu) hs₀t hu.1).2.1
  have hD : ∀ s ∈ Ioo s₀ t, 0 < det2 (X t - X s) D := fun s hs =>
    (chord_pos hO (hs_mem s hs) ht hu₁ hs.2 htu₁).2.1
  have hE : ∀ s ∈ Ioo s₀ t, 0 < det2 E (X t - X s) := fun s hs =>
    (chord_pos hO hs₀ (hs_mem s hs) ht hs.1 hs.2).2.2
  set g : ℝ → ℝ := fun u => ρ (X u - X t) with hgdef
  set h : ℝ → ℝ := fun s => ρ (X t - X s) with hhdef
  have g_mono : MonotoneOn g (Ioo t u₁) := by
    intro u hu u' hu' huu'
    rcases huu'.lt_or_eq with hlt | heq
    · exact (mono _ _ (gD u hu) (gD u' hu')
        (chord_pos hO ht (hu_mem u hu) (hu_mem u' hu') hu.1 hlt).1).le
    · rw [heq]
  have g_pos : ∀ u ∈ Ioo t u₁, 0 < g u := fun u hu => div_pos (gE u hu) (gD u hu)
  have h_mono : MonotoneOn h (Ioo s₀ t) := by
    intro s hs s' hs' hss'
    rcases hss'.lt_or_eq with hlt | heq
    · exact (mono _ _ (hD s hs) (hD s' hs')
        (chord_pos hO (hs_mem s hs) (hs_mem s' hs') ht hlt hs'.2).2.2).le
    · rw [heq]
  have h_lt_g : ∀ s ∈ Ioo s₀ t, ∀ u ∈ Ioo t u₁, h s < g u := fun s hs u hu =>
    mono _ _ (hD s hs) (gD u hu) (chord_pos hO (hs_mem s hs) ht (hu_mem u hu) hs.2 hu.1).2.1
  have hne_u : (Ioo t u₁).Nonempty := nonempty_Ioo.2 htu₁
  have hne_s : (Ioo s₀ t).Nonempty := nonempty_Ioo.2 hs₀t
  have hg_bdd : BddBelow (g '' Ioo t u₁) :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (g_pos u hu).le⟩
  have hh_bdd : BddAbove (h '' Ioo s₀ t) := by
    obtain ⟨u, hu⟩ := hne_u
    exact ⟨g u, by rintro _ ⟨s, hs, rfl⟩; exact (h_lt_g s hs u hu).le⟩
  have hg_lim := g_mono.tendsto_nhdsWithin_Ioo_right hne_u hg_bdd
  have hh_lim := h_mono.tendsto_nhdsWithin_Ioo_left hne_s hh_bdd
  set ρp := sInf (g '' Ioo t u₁)
  set ρm := sSup (h '' Ioo s₀ t)
  have hρ_le : ρm ≤ ρp :=
    csSup_le (hne_s.image _) (by
      rintro _ ⟨s, hs, rfl⟩
      exact le_csInf (hne_u.image _) (by rintro _ ⟨u, hu, rfl⟩; exact (h_lt_g s hs u hu).le))
  have det_line : ∀ x : ℝ, det2 (E + x • D) D = det2 E D := by
    intro x; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have line_ne : ∀ x : ℝ, E + x • D ≠ 0 := fun x =>
    ne_zero_of_det2 (by rw [det_line]; exact hΔ.ne')
  have cont : ∀ x : ℝ, ContinuousAt (fun x : ℝ => unit2 (E + x • D)) x := by
    intro x
    have hl : ContinuousAt (fun x : ℝ => E + x • D) x := by fun_prop
    exact ContinuousAt.comp (g := unit2) (f := fun x : ℝ => E + x • D) (continuousAt_unit2 (line_ne x)) hl
  refine ⟨unit2 (E + ρm • D), unit2 (E + ρp • D), ?_, ?_, ?_⟩
  · refine ((cont ρm).tendsto.comp hh_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀t] with s hs
    exact (rep _ (hD s hs)).symm
  · refine ((cont ρp).tendsto.comp hg_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htu₁] with u hu
    exact (rep _ (gD u hu)).symm
  · rcases hρ_le.lt_or_eq with hlt | heq
    · right
      simp only [unit2]
      rw [det2_smul_left, det2_smul_right]
      have hline : det2 (E + ρm • D) (E + ρp • D) = (ρp - ρm) * det2 E D := by
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hline]
      have := inv_sqrt_pos (line_ne ρm)
      have := inv_sqrt_pos (line_ne ρp)
      have := mul_pos (sub_pos.2 hlt) hΔ
      positivity
    · left; rw [heq]

end PlanarAux

open PlanarAux in
theorem planar_countable {l r : ℝ} {X : ℝ → Fin 2 → ℝ} (hX : ContinuousOn X (Ioo l r))
    (hO : ∀ r₁ ∈ Ioo l r, ∀ r₂ ∈ Ioo l r, ∀ r₃ ∈ Ioo l r, r₁ < r₂ → r₂ < r₃ →
      0 < orient (X r₁) (X r₂) (X r₃)) :
    {t ∈ Ioo l r | ¬ ∃ k, PlanarSmoothAt X t k}.Countable := by
  -- Continuity is not needed: the one-sided tangents come from monotone chord slopes.
  have hO' : PosOriented l r X := hO
  choose! P Q hP hQ hPQ using fun t (ht : t ∈ Ioo l r) => fan hO' ht
  set S := {t ∈ Ioo l r | ¬ ∃ k, PlanarSmoothAt X t k} with hSdef
  have hS : ∀ t ∈ S, 0 < det2 (P t) (Q t) := by
    rintro t ⟨ht, hns⟩
    rcases hPQ t ht with h | h
    · refine absurd ⟨Q t, hQ t ht, ?_⟩ hns
      rw [← h]
      refine (hP t ht).neg.congr fun s => ?_
      rw [← unit2_neg, neg_sub]
    · exact h
  -- Signs of the tangents against a chord `X t' - X t`, `t < t'`.
  have side : ∀ t ∈ Ioo l r, ∀ t' ∈ Ioo l r, t < t' →
      det2 (X t' - X t) (P t) ≤ 0 ∧ det2 (X t' - X t) (Q t) ≤ 0 ∧
        0 ≤ det2 (X t' - X t) (P t') ∧ 0 ≤ det2 (X t' - X t) (Q t') := by
    intro t ht t' ht' htt'
    have hc : Continuous fun v => det2 (X t' - X t) v := by unfold det2; fun_prop
    have hinv : ∀ y : Fin 2 → ℝ, 0 ≤ (Real.sqrt (y ⬝ᵥ y))⁻¹ := fun y =>
      inv_nonneg.2 (Real.sqrt_nonneg _)
    have anti : ∀ a b : Fin 2 → ℝ, det2 a b = -det2 b a := fun a b => by
      simp only [det2]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine le_of_tendsto ((hc.tendsto _).comp (hP t ht)) ?_
      obtain ⟨s₀, hs₀l, hs₀t⟩ := exists_between ht.1
      filter_upwards [Ioo_mem_nhdsLT hs₀t] with s hs
      have hs' : s ∈ Ioo l r := ⟨hs₀l.trans hs.1, hs.2.trans ht.2⟩
      have h1 := (chord_pos hO' hs' ht ht' hs.2 htt').2.1
      simp only [Function.comp, det2_unit2]
      rw [anti] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (hinv _) (by linarith)
    · refine le_of_tendsto ((hc.tendsto _).comp (hQ t ht)) ?_
      filter_upwards [Ioo_mem_nhdsGT htt'] with u hu
      have hu' : u ∈ Ioo l r := ⟨ht.1.trans hu.1, hu.2.trans ht'.2⟩
      have h1 := (chord_pos hO' ht hu' ht' hu.1 hu.2).1
      simp only [Function.comp, det2_unit2]
      rw [anti] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (hinv _) (by linarith)
    · refine ge_of_tendsto ((hc.tendsto _).comp (hP t' ht')) ?_
      filter_upwards [Ioo_mem_nhdsLT htt'] with s hs
      have hs' : s ∈ Ioo l r := ⟨ht.1.trans hs.1, hs.2.trans ht'.2⟩
      have h1 := (chord_pos hO' ht hs' ht' hs.1 hs.2).2.2
      simp only [Function.comp, det2_unit2]
      exact mul_nonneg (hinv _) h1.le
    · refine ge_of_tendsto ((hc.tendsto _).comp (hQ t' ht')) ?_
      obtain ⟨u₁, htu₁, hu₁r⟩ := exists_between ht'.2
      filter_upwards [Ioo_mem_nhdsGT htu₁] with u hu
      have hu' : u ∈ Ioo l r := ⟨ht'.1.trans hu.1, hu.2.trans hu₁r⟩
      have h1 := (chord_pos hO' ht ht' hu' htt' hu.1).2.1
      simp only [Function.comp, det2_unit2]
      exact mul_nonneg (hinv _) h1.le
  set U : ℝ → Set (Fin 2 → ℝ) := fun t => {v | 0 < det2 (P t) v ∧ 0 < det2 v (Q t)} with hU
  have key : ∀ t ∈ S, ∀ t' ∈ S, t < t' → ∀ v, v ∈ U t → v ∈ U t' → False := by
    intro t ht t' ht' htt' v hv hv'
    obtain ⟨h1, h2, h3, h4⟩ := side t ht.1 t' ht'.1 htt'
    set m := X t' - X t with hm
    have id1 : det2 (P t) (Q t) * det2 m v =
        det2 v (Q t) * det2 m (P t) + det2 (P t) v * det2 m (Q t) := by
      simp only [det2]; ring
    have id2 : det2 (P t') (Q t') * det2 m v =
        det2 v (Q t') * det2 m (P t') + det2 (P t') v * det2 m (Q t') := by
      simp only [det2]; ring
    have hpq := hS t ht
    have hpq' := hS t' ht'
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hv1', hv2'⟩ := hv'
    have a1 : det2 v (Q t) * det2 m (P t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv2.le h1
    have a2 : det2 (P t) v * det2 m (Q t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv1.le h2
    have b1 : 0 ≤ det2 v (Q t') * det2 m (P t') := mul_nonneg hv2'.le h3
    have b2 : 0 ≤ det2 (P t') v * det2 m (Q t') := mul_nonneg hv1'.le h4
    have hmv1 : det2 m v ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hpq hcon]
    have hmv2 : 0 ≤ det2 m v := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_neg_of_pos_of_neg hpq' hcon]
    have hmv : det2 m v = 0 := le_antisymm hmv1 hmv2
    rw [hmv, mul_zero] at id1
    have e1 : det2 v (Q t) * det2 m (P t) = 0 := by linarith
    have e2 : det2 (P t) v * det2 m (Q t) = 0 := by linarith
    have mP : det2 m (P t) = 0 := (mul_eq_zero.1 e1).resolve_left hv2.ne'
    have mQ : det2 m (Q t) = 0 := (mul_eq_zero.1 e2).resolve_left hv1.ne'
    have hm0 : m = 0 := by
      have hc := cramer (P t) (Q t) m
      have : det2 (P t) m = 0 := by
        have : det2 (P t) m = -det2 m (P t) := by simp only [det2]; ring
        rw [this, mP, neg_zero]
      rw [mQ, this, zero_smul, zero_smul, add_zero] at hc
      exact (smul_eq_zero.1 hc).resolve_left hpq.ne'
    have hO3 := chord_pos hO' ht.1 (⟨ht.1.1.trans (by linarith), by linarith [ht'.1.2]⟩ :
      (t + t') / 2 ∈ Ioo l r) ht'.1 (by linarith) (by linarith)
    have := hO3.1
    rw [← hm, hm0] at this
    simp [det2] at this
  have hdisj : S.PairwiseDisjoint U := by
    intro t ht t' ht' hne
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key t ht t' ht' hlt v hv hv'
    · exact key t' ht' t ht hlt v hv' hv
  refine hdisj.countable_of_isOpen (fun t _ => ?_) (fun t ht => ?_)
  · have c1 : Continuous fun v => det2 (P t) v := by unfold det2; fun_prop
    have c2 : Continuous fun v => det2 v (Q t) := by unfold det2; fun_prop
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)
  · refine ⟨P t + Q t, ?_, ?_⟩
    · have : det2 (P t) (P t + Q t) = det2 (P t) (Q t) := by
        simp only [det2, Pi.add_apply]; ring
      rw [this]; exact hS t ht
    · have : det2 (P t + Q t) (Q t) = det2 (P t) (Q t) := by
        simp only [det2, Pi.add_apply]; ring
      rw [this]; exact hS t ht

end BKP
