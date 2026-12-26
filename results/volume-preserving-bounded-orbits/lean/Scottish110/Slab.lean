import Scottish110.Basic

/-! Plugs as fields in a slab `0 ≤ t ≤ H`, acting only over a bounded set `U` of the plane.
`Real U G`: some such field sends an entry `w` to exits `w'` with `G w w'` only (or traps it). -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Set

namespace Scottish110

abbrev Pl := ℝ × ℝ

/-- Position in the plane. -/
def pl (w : P) : Pl := (w.1, w.2.1)

/-- A plug field of height `H` over `U` with entry-exit relation `G`. -/
structure Slab (H : ℝ) (U : Set Pl) (G : Pl → Pl → Prop) (Y : P → P) : Prop where
  pos : 0 < H
  bdd : Bornology.IsBounded U
  smooth : ContDiff ℝ ∞ Y
  ne : ∀ w, Y w ≠ 0
  div : ∀ w, div Y w = 0
  out : ∀ w : P, pl w ∉ U ∨ w.2.2 ≤ 0 ∨ H ≤ w.2.2 → Y w = (0, 0, 1)
  trans : ∀ η, Sol Y η → ∀ t₀, 0 ≤ (η t₀).2.2 → (η t₀).2.2 ≤ H →
    (∀ t ≥ t₀, 0 ≤ (η t).2.2 ∧ (η t).2.2 ≤ H) ∨
    ∃ t₁ ≥ t₀, (∀ t ∈ Icc t₀ t₁, 0 ≤ (η t).2.2 ∧ (η t).2.2 ≤ H) ∧ (η t₁).2.2 = H ∧
      ((η t₀).2.2 = 0 → G (pl (η t₀)) (pl (η t₁)))

/-- The relation `G` is realised by a plug over `U`. -/
def Real (U : Set Pl) (G : Pl → Pl → Prop) : Prop := ∃ H Y, Slab H U G Y

lemma Slab.exists_bound {H U G Y} (h : Slab H U G Y) : ∃ M, ∀ z, ‖Y z‖ ≤ M := by
  obtain ⟨R, hR⟩ := h.bdd.subset_closedBall 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : P) (max R H)).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  refine ⟨max M 1, fun z => ?_⟩
  by_cases hz : pl z ∉ U ∨ z.2.2 ≤ 0 ∨ H ≤ z.2.2
  · rw [h.out z hz]
    refine le_trans ?_ (le_max_right _ _)
    simp [Prod.norm_def]
  · push Not at hz
    refine (hM z ?_).trans (le_max_left _ _)
    have h1 := hR hz.1
    rw [mem_closedBall_zero_iff] at h1 ⊢
    simp only [pl, Prod.norm_def, max_le_iff] at h1 ⊢
    refine ⟨h1.1.trans (le_max_left _ _), h1.2.trans (le_max_left _ _), ?_⟩
    rw [_root_.Real.norm_eq_abs, abs_of_pos hz.2.1]
    exact hz.2.2.le.trans (le_max_right _ _)

/-- A field that contains a shifted copy of a plug behaves like it between the two heights. -/
lemma Slab.transfer {H U G Y} (h : Slab H U G Y) {Z : P → P} (hZ : ContDiff ℝ ∞ Z) {c : ℝ}
    (hc : ∀ w : P, c ≤ w.2.2 → w.2.2 ≤ c + H → Z w = Y (w.1, w.2.1, w.2.2 - c)) {η : ℝ → P}
    (hη : Sol Z η) (t₀ : ℝ) (h0 : c ≤ (η t₀).2.2) (h1 : (η t₀).2.2 ≤ c + H) :
    (∀ t ≥ t₀, c ≤ (η t).2.2 ∧ (η t).2.2 ≤ c + H) ∨
    ∃ t₁ ≥ t₀, (∀ t ∈ Icc t₀ t₁, c ≤ (η t).2.2 ∧ (η t).2.2 ≤ c + H) ∧ (η t₁).2.2 = c + H ∧
      ((η t₀).2.2 = c → G (pl (η t₀)) (pl (η t₁))) := by
  obtain ⟨M, hM⟩ := h.exists_bound
  obtain ⟨ζ, z0, z1⟩ := exists_sol h.smooth hM ((η t₀).1, (η t₀).2.1, (η t₀).2.2 - c) t₀
  have key : ∀ b, (∀ t ∈ Icc t₀ b, 0 ≤ (ζ t).2.2 ∧ (ζ t).2.2 ≤ H) →
      ∀ t ∈ Icc t₀ b, η t = ((ζ t).1, (ζ t).2.1, (ζ t).2.2 + c) := by
    intro b hb
    refine hη.follow hZ (ζ := fun t => ((ζ t).1, (ζ t).2.1, (ζ t).2.2 + c)) ?_ ?_
    · intro t ht
      obtain ⟨d1, d2, d3⟩ := hasDerivAt_comps (z1 t)
      have := hb t ht
      rw [hc _ (by simp only; linarith) (by simp only; linarith)]
      simp only [add_sub_cancel_right]
      exact hasDerivAt_mk d1 d2 (d3.add_const c)
    · rw [z0]; simp
  rcases h.trans ζ z1 t₀ (by rw [z0]; simp only; linarith) (by rw [z0]; simp only; linarith)
    with h2 | ⟨t₁, a1, a2, a3, a4⟩
  · left
    intro t ht
    have h3 := key t (fun s hs => h2 s hs.1) t ⟨ht, le_rfl⟩
    have := h2 t ht
    rw [h3]; constructor <;> simp only <;> linarith
  · right
    refine ⟨t₁, a1, fun t ht => ?_, ?_, fun h5 => ?_⟩
    · have := a2 t ht
      rw [key t₁ a2 t ht]; constructor <;> simp only <;> linarith
    · rw [key t₁ a2 t₁ ⟨a1, le_rfl⟩]; simp only; linarith
    · have := a4 (by rw [z0]; simp only; linarith)
      rw [z0] at this
      rw [key t₁ a2 t₁ ⟨a1, le_rfl⟩]
      exact this

lemma ez_ne : ((0, 0, 1) : P) ≠ 0 := by simp

lemma differentiableAt_of {Y : P → P} (h : ContDiff ℝ ∞ Y) (z : P) : DifferentiableAt ℝ Y z :=
  h.differentiable (by simp) z

/-- Stacking. -/
theorem Real.comp {U G₁ G₂} (h₁ : Real U G₁) (h₂ : Real U G₂) :
    Real U fun w w' => ∃ v, G₁ w v ∧ G₂ v w' := by
  obtain ⟨H₁, Y₁, h₁⟩ := h₁
  obtain ⟨H₂, Y₂, h₂⟩ := h₂
  have p1 := h₁.pos
  have p2 := h₂.pos
  set Z : P → P := fun w => Y₁ w + Y₂ (w.1, w.2.1, w.2.2 - H₁) - (0, 0, 1) with hZ
  have lo : ∀ w : P, w.2.2 ≤ H₁ → Z w = Y₁ w := fun w hw => by
    simp only [hZ]
    rw [h₂.out _ (Or.inr (Or.inl (by simp only; linarith)))]; simp
  have hi : ∀ w : P, H₁ ≤ w.2.2 → Z w = Y₂ (w.1, w.2.1, w.2.2 - H₁) := fun w hw => by
    simp only [hZ]
    rw [h₁.out w (Or.inr (Or.inr hw))]; simp
  have s1 := h₁.smooth
  have s2 := h₂.smooth
  have hs : ContDiff ℝ ∞ Z := by fun_prop
  refine ⟨H₁ + H₂, Z, by linarith, h₁.bdd, hs, ?_, ?_, ?_, ?_⟩
  · intro w
    rcases le_total w.2.2 H₁ with h | h
    · rw [lo w h]; exact h₁.ne w
    · rw [hi w h]; exact h₂.ne _
  · intro w
    obtain ⟨q1, q2, q3⟩ := partials s1 w
    obtain ⟨r1, r2, r3⟩ := partials s2 (w.1, w.2.1, w.2.2 - H₁)
    have a1 := (hasDerivAt_comps q1).1.fun_add (hasDerivAt_comps r1).1
    have a2 := (hasDerivAt_comps q2).2.1.fun_add (hasDerivAt_comps r2).2.1
    have a3 := ((hasDerivAt_comps q3).2.2.fun_add (hasDerivAt_comps r3).2.2).sub_const 1
    have e1 := h₁.div w
    have e2 := h₂.div (w.1, w.2.1, w.2.2 - H₁)
    rw [Scottish110.div] at e1 e2
    rw [div_eq (differentiableAt_of hs w)
      (by simpa [hZ] using a1) (by simpa [hZ] using a2)
      (by simpa [hZ, sub_add_eq_add_sub] using a3)]
    linarith
  · intro w hw
    rcases le_total w.2.2 H₁ with h | h
    · rw [lo w h]
      apply h₁.out
      rcases hw with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · linarith
    · rw [hi w h]
      apply h₂.out
      rcases hw with h' | h' | h'
      · exact Or.inl h'
      · linarith
      · right; right; simp only; linarith
  · intro η hη
    have up := fun t₀ => h₂.transfer hs (c := H₁) (fun w hw _ => hi w hw) hη t₀
    have dn := fun t₀ => h₁.transfer hs (c := 0) (fun w _ hw => by
      rw [lo w (by linarith), sub_zero]) hη t₀
    simp only [zero_add] at dn
    intro t₀ h0 h1
    rcases le_or_gt H₁ (η t₀).2.2 with h | h
    · rcases up t₀ h h1 with h2 | ⟨t₁, a1, a2, a3, a4⟩
      · exact Or.inl fun t ht => ⟨by linarith [(h2 t ht).1], (h2 t ht).2⟩
      · exact Or.inr ⟨t₁, a1, fun t ht => ⟨by linarith [(a2 t ht).1], (a2 t ht).2⟩, a3,
          fun h5 => by linarith⟩
    · rcases dn t₀ h0 h.le with h2 | ⟨t₁, a1, a2, a3, a4⟩
      · exact Or.inl fun t ht => ⟨(h2 t ht).1, by linarith [(h2 t ht).2]⟩
      · rcases up t₁ a3.ge (by linarith) with h2 | ⟨t₂, b1, b2, b3, b4⟩
        · left; intro t ht
          rcases le_total t t₁ with h5 | h5
          · exact ⟨(a2 t ⟨ht, h5⟩).1, by linarith [(a2 t ⟨ht, h5⟩).2]⟩
          · exact ⟨by linarith [(h2 t h5).1], (h2 t h5).2⟩
        · refine Or.inr ⟨t₂, by linarith, fun t ht => ?_, b3, fun h5 => ⟨_, a4 h5, b4 a3⟩⟩
          rcases le_total t t₁ with h5 | h5
          · exact ⟨(a2 t ⟨ht.1, h5⟩).1, by linarith [(a2 t ⟨ht.1, h5⟩).2]⟩
          · exact ⟨by linarith [(b2 t ⟨h5, ht.2⟩).1], (b2 t ⟨h5, ht.2⟩).2⟩

/-- Weakening. -/
theorem Real.mono {U U' G G'} (h : Real U G) (hU : U ⊆ U') (hb : Bornology.IsBounded U')
    (hG : ∀ w w', G w w' → G' w w') : Real U' G' := by
  obtain ⟨H, Y, h⟩ := h
  refine ⟨H, Y, h.pos, hb, h.smooth, h.ne, h.div, fun w hw => h.out w ?_, fun η hη t₀ h0 h1 => ?_⟩
  · exact hw.imp (fun h1 h2 => h1 (hU h2)) id
  · rcases h.trans η hη t₀ h0 h1 with h2 | ⟨t₁, a1, a2, a3, a4⟩
    · exact Or.inl h2
    · exact Or.inr ⟨t₁, a1, a2, a3, fun h5 => hG _ _ (a4 h5)⟩

/-- Change of the height. -/
theorem Slab.rescale {H U G Y} (h : Slab H U G Y) {l : ℝ} (hl : 0 < l) :
    Slab (l * H) U G fun w => (l⁻¹ * (Y (w.1, w.2.1, l⁻¹ * w.2.2)).1,
      l⁻¹ * (Y (w.1, w.2.1, l⁻¹ * w.2.2)).2.1, (Y (w.1, w.2.1, l⁻¹ * w.2.2)).2.2) := by
  have hl' := inv_pos.2 hl
  have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
  have s := h.smooth
  have hs : ContDiff ℝ ∞ fun w : P => (l⁻¹ * (Y (w.1, w.2.1, l⁻¹ * w.2.2)).1,
      l⁻¹ * (Y (w.1, w.2.1, l⁻¹ * w.2.2)).2.1, (Y (w.1, w.2.1, l⁻¹ * w.2.2)).2.2) := by
    have h2 : ContDiff ℝ ∞ fun w : P => Y (w.1, w.2.1, l⁻¹ * w.2.2) := by fun_prop
    fun_prop
  refine ⟨mul_pos hl h.pos, h.bdd, hs, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [Prod.mk_eq_zero, mul_eq_zero, hl'.ne', false_or] at hw
    exact h.ne _ (Prod.ext hw.1 (Prod.ext hw.2.1 hw.2.2))
  · intro w
    have a1 := (hasDerivAt_comps (along (c := fun r : ℝ => ((w.1 + r, w.2.1, l⁻¹ * w.2.2) : P)) s
      (c' := (1, 0, 0)) (t := 0) (w := (w.1, w.2.1, l⁻¹ * w.2.2)) (by simp)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add w.1) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _))).1.const_mul l⁻¹
    have a2 := (hasDerivAt_comps (along (c := fun r : ℝ => ((w.1, w.2.1 + r, l⁻¹ * w.2.2) : P)) s
      (c' := (0, 1, 0)) (t := 0) (w := (w.1, w.2.1, l⁻¹ * w.2.2)) (by simp) (hasDerivAt_const _ _)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add w.2.1)
      (hasDerivAt_const _ _))).2.1.const_mul l⁻¹
    have a3 := (hasDerivAt_comps (along (c := fun r : ℝ => ((w.1, w.2.1, l⁻¹ * (w.2.2 + r)) : P)) s
      (c' := (0, 0, l⁻¹)) (t := 0) (w := (w.1, w.2.1, l⁻¹ * w.2.2)) (by simp)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.2.2).const_mul l⁻¹))).2.2
    have e1 := h.div (w.1, w.2.1, l⁻¹ * w.2.2)
    rw [Scottish110.div] at e1
    rw [div_eq (differentiableAt_of hs w) a1 a2 a3]
    simp only [zero_smul, one_smul, zero_add, add_zero, Prod.smul_snd, smul_eq_mul]
    linear_combination l⁻¹ * e1
  · intro w hw
    have : Y (w.1, w.2.1, l⁻¹ * w.2.2) = (0, 0, 1) := by
      apply h.out
      rcases hw with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (mul_nonpos_of_nonneg_of_nonpos hl'.le h'))
      · right; right
        have := mul_le_mul_of_nonneg_left h' hl'.le
        rwa [← mul_assoc, hll, one_mul] at this
    simp only [this, mul_zero]
  · intro η hη t₀ h0 h1
    set ζ : ℝ → P := fun s => ((η (l * s)).1, (η (l * s)).2.1, l⁻¹ * (η (l * s)).2.2) with hζ
    have hs' : Sol Y ζ := fun s => by
      have := (hη (l * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul l)
      obtain ⟨d1, d2, d3⟩ := hasDerivAt_comps this
      refine hasDerivAt_mk (d1.congr_deriv ?_) (d2.congr_deriv ?_)
        ((d3.const_mul l⁻¹).congr_deriv ?_) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hζ]
      · linear_combination (Y ((η (l * s)).1, (η (l * s)).2.1, l⁻¹ * (η (l * s)).2.2)).1 * hll
      · linear_combination (Y ((η (l * s)).1, (η (l * s)).2.1, l⁻¹ * (η (l * s)).2.2)).2.1 * hll
      · linear_combination (Y ((η (l * s)).1, (η (l * s)).2.1, l⁻¹ * (η (l * s)).2.2)).2.2 * hll
    have hz : ∀ t, l⁻¹ * (η t).2.2 = (ζ (l⁻¹ * t)).2.2 := fun t => by
      simp only [hζ]; rw [← mul_assoc, mul_comm l, hll, one_mul]
    have hp : ∀ t, pl (η t) = pl (ζ (l⁻¹ * t)) := fun t => by
      simp only [hζ, pl]; rw [← mul_assoc, mul_comm l, hll, one_mul]
    have conv : ∀ t, 0 ≤ (ζ (l⁻¹ * t)).2.2 ∧ (ζ (l⁻¹ * t)).2.2 ≤ H ↔
        0 ≤ (η t).2.2 ∧ (η t).2.2 ≤ l * H := fun t => by
      rw [← hz, mul_nonneg_iff_of_pos_left hl', inv_mul_le_iff₀ hl]
    have h2 := (conv t₀).2 ⟨h0, h1⟩
    rcases h.trans ζ hs' (l⁻¹ * t₀) h2.1 h2.2 with h3 | ⟨s₁, a1, a2, a3, a4⟩
    · exact Or.inl fun t ht => (conv t).1 (h3 _ (mul_le_mul_of_nonneg_left ht hl'.le))
    · have hs1 : l⁻¹ * (l * s₁) = s₁ := by rw [← mul_assoc, hll, one_mul]
      refine Or.inr ⟨l * s₁, (inv_mul_le_iff₀ hl).1 a1, fun t ht => (conv t).1 (a2 _
        ⟨mul_le_mul_of_nonneg_left ht.1 hl'.le, (inv_mul_le_iff₀ hl).2 ht.2⟩), ?_, fun h5 => ?_⟩
      · have := hz (l * s₁)
        rw [hs1, a3, inv_mul_eq_iff_eq_mul₀ hl.ne'] at this; exact this
      · have := a4 (by rw [← hz, h5, mul_zero])
        rw [hp, hp (l * s₁), hs1]; exact this

/-- Change of chart by `(x, s) ↦ (Γ x, (s - m x) / g x)`, `g = Γ'`, which preserves area. -/
theorem Real.tri {U G} (h : Real U G) {Γ g m : ℝ → ℝ} (hΓ : ∀ x, HasDerivAt Γ (g x) x)
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, 0 < g x) (hm : ContDiff ℝ ∞ m) {U' : Set Pl}
    (hU : ∀ w : Pl, (Γ w.1, (w.2 - m w.1) / g w.1) ∈ U → w ∈ U') (hb : Bornology.IsBounded U') :
    Real U' fun w w' => G (Γ w.1, (w.2 - m w.1) / g w.1) (Γ w'.1, (w'.2 - m w'.1) / g w'.1) := by
  obtain ⟨H, Y, h⟩ := h
  have s := h.smooth
  have hΓs : ContDiff ℝ ∞ Γ := by
    have hd : deriv Γ = g := funext fun x => (hΓ x).deriv
    exact contDiff_infty_iff_deriv.2 ⟨fun x => (hΓ x).differentiableAt, hd ▸ hg⟩
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hm' : ContDiff ℝ ∞ (deriv m) := (contDiff_infty_iff_deriv.1 hm).2
  have dg : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by simp) x).hasDerivAt
  have dm : ∀ x, HasDerivAt m (deriv m x) x := fun x =>
    (hm.differentiable (by simp) x).hasDerivAt
  have hne : ∀ x, g x ≠ 0 := fun x => (hg0 x).ne'
  set C : P → P := fun w => (Γ w.1, (w.2.1 - m w.1) / g w.1, w.2.2) with hC
  have hCs : ContDiff ℝ ∞ C := by
    refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (ContDiff.div (by fun_prop)
      (by fun_prop) fun w => hne _) (by fun_prop))
  set V : P → P := fun w => ((Y (C w)).1 / g w.1,
    (deriv m w.1 + (C w).2.1 * deriv g w.1) * ((Y (C w)).1 / g w.1) + g w.1 * (Y (C w)).2.1,
    (Y (C w)).2.2) with hV
  have hYC : ContDiff ℝ ∞ fun w => Y (C w) := s.comp hCs
  have hVs : ContDiff ℝ ∞ V := by
    have q : ContDiff ℝ ∞ fun w : P => (Y (C w)).1 / g w.1 :=
      ContDiff.div (by fun_prop) (by fun_prop) fun w => hne _
    have q2 : ContDiff ℝ ∞ fun w : P => (C w).2.1 := by fun_prop
    refine ContDiff.prodMk q (ContDiff.prodMk ?_ (by fun_prop))
    refine ContDiff.add (ContDiff.mul (ContDiff.add (by fun_prop) (q2.mul (by fun_prop))) q)
      (by fun_prop)
  refine ⟨H, V, h.pos, hb, hVs, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [hV, Prod.mk_eq_zero, div_eq_zero_iff, hne, or_false] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    rw [h1] at h2
    simp only [zero_div, mul_zero, zero_add, mul_eq_zero, hne, false_or] at h2
    exact h.ne _ (Prod.ext h1 (Prod.ext h2 h3))
  · intro w
    set v := Y (C w) with hv
    set y := (C w).2.1 with hy
    have hyv : y = (w.2.1 - m w.1) / g w.1 := rfl
    have c1 : HasDerivAt (fun r : ℝ => w.2.1 + r) 1 0 := shift_deriv (hasDerivAt_id w.2.1)
    have ug := shift_deriv (dg w.1)
    have um := shift_deriv (dm w.1)
    have uΓ := shift_deriv (hΓ w.1)
    have k1 : HasDerivAt (fun r : ℝ => (w.2.1 - m (w.1 + r)) / g (w.1 + r))
        (-(deriv m w.1 + y * deriv g w.1) / g w.1) 0 := by
      have := (um.const_sub w.2.1).fun_div ug (by simpa using hne w.1)
      refine this.congr_deriv ?_
      simp only [add_zero]
      rw [hyv]; field_simp [hne w.1]; ring
    have k2 : HasDerivAt (fun r : ℝ => (w.2.1 + r - m w.1) / g w.1) (1 / g w.1) 0 :=
      (c1.sub_const _).div_const _
    have b1 := (hasDerivAt_comps (along (c := fun r : ℝ => C (w.1 + r, w.2.1, w.2.2)) s
      (c' := (g w.1, -(deriv m w.1 + y * deriv g w.1) / g w.1, 0)) (t := 0) (w := C w) (by simp)
      uΓ k1 (hasDerivAt_const (0 : ℝ) w.2.2))).1.fun_div ug (by simpa using hne w.1)
    have b2' := hasDerivAt_comps (along (c := fun r : ℝ => C (w.1, w.2.1 + r, w.2.2)) s
      (c' := (0, 1 / g w.1, 0)) (t := 0) (w := C w) (by simp)
      (hasDerivAt_const (0 : ℝ) (Γ w.1)) k2 (hasDerivAt_const (0 : ℝ) w.2.2))
    have b2 := (((k2.mul_const (deriv g w.1)).const_add (deriv m w.1)).fun_mul
      (b2'.1.div_const (g w.1))).fun_add (b2'.2.1.const_mul (g w.1))
    have b3 := (hasDerivAt_comps (along (c := fun r : ℝ => C (w.1, w.2.1, w.2.2 + r)) s
      (c' := (0, 0, 1)) (t := 0) (w := C w) (by simp) (hasDerivAt_const (0 : ℝ) (Γ w.1))
      (hasDerivAt_const (0 : ℝ) y) (shift_deriv (hasDerivAt_id w.2.2)))).2.2
    have e1 := h.div (C w)
    rw [Scottish110.div] at e1
    rw [div_eq (differentiableAt_of hVs w) b1 b2 b3]
    simp only [zero_smul, one_smul, zero_add, add_zero, Prod.smul_snd, Prod.smul_fst,
      Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hyv' : (w.2.1 - m w.1) / g w.1 = y := rfl
    rw [hyv']
    have hcw : Y (C (w.1, w.2.1, w.2.2)) = v := rfl
    rw [hcw]
    field_simp [hne w.1]
    linear_combination (g w.1) ^ 2 * e1
  · intro w hw
    have : Y (C w) = (0, 0, 1) := by
      apply h.out
      exact hw.imp (fun h1 h2 => h1 (hU (pl w) h2)) id
    simp only [hV, this, zero_div, mul_zero, zero_add]
  · intro η hη
    have hs' : Sol Y fun t => C (η t) := fun t => by
      obtain ⟨d1, d2, d3⟩ := hasDerivAt_comps (hη t)
      have e1 := (hΓ (η t).1).comp t d1
      have e2 := (dg (η t).1).comp t d1
      have e3 := (dm (η t).1).comp t d1
      refine hasDerivAt_mk (e1.congr_deriv ?_)
        (((d2.fun_sub e3).fun_div e2 (hne _)).congr_deriv ?_) d3
      · simp only [hV]; field_simp [hne (η t).1]
      · simp only [hV, hC, Function.comp]
        have := hne (η t).1
        field_simp; ring
    exact h.trans _ hs'

/-- Change of chart by a quarter turn. -/
theorem Real.rot {U G} (h : Real U G) {U' : Set Pl} (hU : ∀ w : Pl, (w.2, -w.1) ∈ U → w ∈ U')
    (hb : Bornology.IsBounded U') : Real U' fun w w' => G (w.2, -w.1) (w'.2, -w'.1) := by
  obtain ⟨H, Y, h⟩ := h
  have s := h.smooth
  set C : P → P := fun w => (w.2.1, -w.1, w.2.2) with hC
  set V : P → P := fun w => (-(Y (C w)).2.1, (Y (C w)).1, (Y (C w)).2.2) with hV
  have hCs : ContDiff ℝ ∞ C := by fun_prop
  have hYC : ContDiff ℝ ∞ fun w => Y (C w) := s.comp hCs
  have hVs : ContDiff ℝ ∞ V := by fun_prop
  refine ⟨H, V, h.pos, hb, hVs, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [hV, Prod.mk_eq_zero, neg_eq_zero] at hw
    exact h.ne _ (Prod.ext hw.2.1 (Prod.ext hw.1 hw.2.2))
  · intro w
    have b1 := (hasDerivAt_comps (along (c := fun r : ℝ => C (w.1 + r, w.2.1, w.2.2)) s
      (c' := (0, -1, 0)) (t := 0) (w := C w) (by simp) (hasDerivAt_const (0 : ℝ) w.2.1)
      (shift_deriv (hasDerivAt_id w.1)).fun_neg (hasDerivAt_const (0 : ℝ) w.2.2))).2.1.fun_neg
    have b2 := (hasDerivAt_comps (along (c := fun r : ℝ => C (w.1, w.2.1 + r, w.2.2)) s
      (c' := (1, 0, 0)) (t := 0) (w := C w) (by simp) (shift_deriv (hasDerivAt_id w.2.1))
      (hasDerivAt_const (0 : ℝ) (-w.1)) (hasDerivAt_const (0 : ℝ) w.2.2))).1
    have b3 := (hasDerivAt_comps (along (c := fun r : ℝ => C (w.1, w.2.1, w.2.2 + r)) s
      (c' := (0, 0, 1)) (t := 0) (w := C w) (by simp) (hasDerivAt_const (0 : ℝ) w.2.1)
      (hasDerivAt_const (0 : ℝ) (-w.1)) (shift_deriv (hasDerivAt_id w.2.2)))).2.2
    have e1 := h.div (C w)
    rw [Scottish110.div] at e1
    rw [div_eq (differentiableAt_of hVs w) b1 b2 b3]
    simp only [zero_smul, one_smul, zero_add, add_zero, Prod.smul_snd, Prod.smul_fst,
      Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linarith
  · intro w hw
    have : Y (C w) = (0, 0, 1) := by
      apply h.out
      exact hw.imp (fun h1 h2 => h1 (hU (pl w) h2)) id
    simp only [hV, this, neg_zero]
  · intro η hη
    have hs' : Sol Y fun t => C (η t) := fun t => by
      obtain ⟨d1, d2, d3⟩ := hasDerivAt_comps (hη t)
      exact hasDerivAt_mk d2 (d1.fun_neg.congr_deriv (by simp [hV])) d3
    exact h.trans _ hs'

end Scottish110
