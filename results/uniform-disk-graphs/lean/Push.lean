/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Straightening a curve that crosses the middle line of a strip. The strip is changed near the
crossing, one side at a time, by pushing it along two collars of the middle line.
-/
import Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

open Set Topology

namespace DiskGraphs

section Conj

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

open Classical in
/-- A homeomorphism of the model, carried over by a chart. -/
noncomputable def conj (φ : OpenPartialHomeomorph X Y) (σ : Y ≃ₜ Y) (Q : X) : X :=
  if Q ∈ φ.source then φ.symm (σ (φ Q)) else Q

omit [T2Space X] in
theorem conj_stay (φ : OpenPartialHomeomorph X Y) (σ : Y ≃ₜ Y) {B : Set Y}
    (hσ : ∀ y ∉ B, σ y = y) {Q : X} (hQ : Q ∉ φ.symm '' B) : conj φ σ Q = Q := by
  unfold conj
  split_ifs with h
  · rw [hσ _ fun w => hQ ⟨_, w, φ.left_inv h⟩, φ.left_inv h]
  · rfl

theorem conj_cont (φ : OpenPartialHomeomorph X Y) (σ : Y ≃ₜ Y) {B : Set Y} (hB : IsCompact B)
    (Bt : B ⊆ φ.target) (hσ : ∀ y ∉ B, σ y = y) (st : ∀ y ∈ φ.target, σ y ∈ φ.target) :
    Continuous (conj φ σ) := by
  rw [continuous_iff_continuousAt]
  intro Q
  by_cases h : Q ∈ φ.source
  · have h1 : ContinuousAt (fun Q => σ (φ Q)) Q :=
      ContinuousAt.comp (g := σ) (f := φ) σ.continuous.continuousAt (φ.continuousAt h)
    have : ContinuousAt (fun Q => φ.symm (σ (φ Q))) Q :=
      ContinuousAt.comp (g := φ.symm) (f := fun Q => σ (φ Q))
        (φ.continuousAt_symm (st _ (φ.map_source h))) h1
    refine this.congr ?_
    filter_upwards [φ.open_source.mem_nhds h] with R hR
    exact (if_pos hR).symm
  · have cl : IsClosed (φ.symm '' B) := (hB.image_of_continuousOn
      (φ.continuousOn_symm.mono Bt)).isClosed
    have nQ : Q ∉ φ.symm '' B := by
      rintro ⟨y, hy, rfl⟩; exact h (φ.map_target (Bt hy))
    refine continuousAt_id.congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds nQ] with R hR
    exact (conj_stay φ σ hσ hR).symm

/-- A homeomorphism of the model that moves only a compact part of a chart gives a
homeomorphism of the space. -/
theorem exists_conj (φ : OpenPartialHomeomorph X Y) (σ : Y ≃ₜ Y) {B : Set Y} (hB : IsCompact B)
    (Bt : B ⊆ φ.target) (hσ : ∀ y ∉ B, σ y = y) :
    ∃ P : X ≃ₜ X, (∀ Q ∈ φ.source, P Q = φ.symm (σ (φ Q))) ∧ ∀ Q ∉ φ.symm '' B, P Q = Q := by
  have hσ' : ∀ y ∉ B, σ.symm y = y := fun y hy => by
    rw [Homeomorph.symm_apply_eq, hσ y hy]
  have st : ∀ (τ : Y ≃ₜ Y), (∀ y ∉ B, τ y = y) → ∀ y ∈ φ.target, τ y ∈ φ.target := by
    intro τ hτ y hy
    by_cases w : τ y ∈ B
    · exact Bt w
    · have := τ.injective (hτ _ w)
      rwa [this]
  have inv : ∀ (τ : Y ≃ₜ Y), (∀ y ∉ B, τ y = y) → ∀ Q, conj φ τ.symm (conj φ τ Q) = Q := by
    intro τ hτ Q
    by_cases h : Q ∈ φ.source
    · have e : conj φ τ Q = φ.symm (τ (φ Q)) := if_pos h
      have m := st τ hτ _ (φ.map_source h)
      rw [e]
      have : conj φ τ.symm (φ.symm (τ (φ Q))) = _ := if_pos (φ.map_target m)
      rw [this, φ.right_inv m, τ.symm_apply_apply, φ.left_inv h]
    · have e : conj φ τ Q = Q := if_neg h
      rw [e]; exact if_neg h
  exact ⟨⟨⟨conj φ σ, conj φ σ.symm, inv σ hσ, inv σ.symm hσ'⟩, conj_cont φ σ hB Bt hσ (st σ hσ),
    conj_cont φ σ.symm hB Bt hσ' (st _ hσ')⟩, fun Q hQ => if_pos hQ,
    fun Q hQ => conj_stay φ σ hσ hQ⟩

end Conj

section Shift

/-- The height of the push. -/
noncomputable def lam (ξ b x : ℝ) : ℝ := max 0 (b / 4 - |x - ξ| / 4)

/-- The cutoff of the push. -/
noncomputable def kap (b y : ℝ) : ℝ := max 0 (min 1 (2 - |y| / b))

theorem lam_cont (ξ b : ℝ) : Continuous (lam ξ b) := by unfold lam; fun_prop

theorem lam_nonneg (ξ b x : ℝ) : 0 ≤ lam ξ b x := le_max_left _ _

theorem lam_le {ξ b : ℝ} (hb : 0 < b) (x : ℝ) : lam ξ b x ≤ b / 4 :=
  max_le (by linarith) (by linarith [abs_nonneg (x - ξ)])

theorem lam_far {ξ b x : ℝ} (h : b ≤ |x - ξ|) : lam ξ b x = 0 := max_eq_left (by linarith)

theorem lam_mid {ξ b : ℝ} (hb : 0 < b) : lam ξ b ξ = b / 4 := by
  unfold lam; rw [sub_self, abs_zero, zero_div, sub_zero]; exact max_eq_right (by linarith)

theorem kap_one {b y : ℝ} (hb : 0 < b) (h : |y| ≤ b) : kap b y = 1 := by
  unfold kap
  have : |y| / b ≤ 1 := (div_le_one hb).2 h
  rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one

theorem kap_far {b y : ℝ} (hb : 0 < b) (h : 2 * b ≤ |y|) : kap b y = 0 := by
  unfold kap
  have : 2 ≤ |y| / b := (le_div_iff₀ hb).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem kap_mem (b y : ℝ) : 0 ≤ kap b y ∧ kap b y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lam_lip (ξ b x x' : ℝ) : |lam ξ b x - lam ξ b x'| ≤ |x - x'| / 4 := by
  unfold lam
  refine (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  have := abs_abs_sub_abs_le (x' - ξ) (x - ξ)
  rw [show x' - ξ - (x - ξ) = x' - x by ring, abs_sub_comm x' x] at this
  rw [show b / 4 - |x - ξ| / 4 - (b / 4 - |x' - ξ| / 4) = (|x' - ξ| - |x - ξ|) / 4 by ring, abs_div,
    abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith

theorem kap_lip {b : ℝ} (hb : 0 < b) (y y' : ℝ) : |kap b y - kap b y'| ≤ |y - y'| / b := by
  unfold kap
  refine (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  refine (abs_min_sub_min_le_max ..).trans ?_
  refine max_le (by rw [sub_self, abs_zero]; positivity) ?_
  have := abs_abs_sub_abs_le y' y
  rw [abs_sub_comm y' y] at this
  rw [show 2 - |y| / b - (2 - |y'| / b) = (|y'| - |y|) / b by ring, abs_div, abs_of_pos hb]
  gcongr

/-- The push as a homeomorphism of the plane. -/
theorem exists_shift (ξ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ σ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ q, σ q = (q.1, q.2 + lam ξ b q.1 * kap b q.2) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + lam ξ b q.1 * kap b q.2)
  have ap : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ))
      univ (1 / 2 : NNReal) := by
    intro q _ q' _
    have e : f q - f q' - (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (q - q') =
        (0, lam ξ b q.1 * kap b q.2 - lam ξ b q'.1 * kap b q'.2) := by
      ext <;> simp [f]
      ring
    rw [e, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs]
    have n1 : |q.1 - q'.1| ≤ ‖q - q'‖ := norm_fst_le (q - q')
    have n2 : |q.2 - q'.2| ≤ ‖q - q'‖ := norm_snd_le (q - q')
    have a1 := lam_lip ξ b q.1 q'.1
    have a2 := kap_lip hb q.2 q'.2
    obtain ⟨k0, k1⟩ := kap_mem b q.2
    have l0 := lam_nonneg ξ b q'.1
    have l1 := lam_le (ξ := ξ) hb q'.1
    calc |lam ξ b q.1 * kap b q.2 - lam ξ b q'.1 * kap b q'.2|
        = |(lam ξ b q.1 - lam ξ b q'.1) * kap b q.2 +
            lam ξ b q'.1 * (kap b q.2 - kap b q'.2)| := by ring_nf
      _ ≤ |lam ξ b q.1 - lam ξ b q'.1| * 1 + b / 4 * (|q.2 - q'.2| / b) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg k0, abs_of_nonneg l0]
          gcongr
      _ ≤ ‖q - q'‖ / 4 + ‖q - q'‖ / 4 := by
          have : b / 4 * (|q.2 - q'.2| / b) = |q.2 - q'.2| / 4 := by field_simp
          rw [this]; linarith
      _ = ((1 / 2 : NNReal) : ℝ) * ‖q - q'‖ := by push_cast; ring
  refine ⟨ap.toHomeomorph f (Or.inr ?_), fun q => rfl⟩
  have : ‖((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖₊ = 1 := by
    ext; exact ContinuousLinearMap.norm_id
  rw [this, inv_one]
  exact NNReal.half_lt_self one_ne_zero |>.trans_eq rfl

end Shift

section Hat

variable {S : Type*} [TopologicalSpace S]

/-- A chart change that keeps the horizontal axis is a chart change of the axis. -/
theorem axis_homeo (κ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hκ : ∀ q ∈ κ.source, (κ q).2 = 0 ↔ q.2 = 0) :
    ∃ h : OpenPartialHomeomorph ℝ ℝ, h.source = {s | (s, (0 : ℝ)) ∈ κ.source} ∧
      ∀ s ∈ h.source, κ (s, 0) = (h s, 0) := by
  have a : ∀ s : ℝ, (s, (0 : ℝ)) ∈ κ.source → κ (s, 0) = ((κ (s, 0)).1, 0) := fun s hs => by
    ext
    · rfl
    · exact (hκ _ hs).2 rfl
  have b : ∀ r : ℝ, (r, (0 : ℝ)) ∈ κ.target → κ.symm (r, 0) = ((κ.symm (r, 0)).1, 0) := by
    intro r hr
    ext
    · rfl
    · exact (hκ _ (κ.map_target hr)).1 (by rw [κ.right_inv hr])
  refine ⟨{ toFun := fun s => (κ (s, 0)).1
            invFun := fun r => (κ.symm (r, 0)).1
            source := {s | (s, (0 : ℝ)) ∈ κ.source}
            target := {r | (r, (0 : ℝ)) ∈ κ.target}
            map_source' := fun s hs => by
              change ((κ (s, 0)).1, (0 : ℝ)) ∈ κ.target
              rw [← a s hs]; exact κ.map_source hs
            map_target' := fun r hr => by
              change ((κ.symm (r, 0)).1, (0 : ℝ)) ∈ κ.source
              rw [← b r hr]; exact κ.map_target hr
            left_inv' := fun s hs => by
              change (κ.symm ((κ (s, 0)).1, 0)).1 = s
              rw [← a s hs, κ.left_inv hs]
            right_inv' := fun r hr => by
              change (κ ((κ.symm (r, 0)).1, 0)).1 = r
              rw [← b r hr, κ.right_inv hr]
            open_source := κ.open_source.preimage (by fun_prop)
            open_target := κ.open_target.preimage (by fun_prop)
            continuousOn_toFun := continuous_fst.comp_continuousOn
              (κ.continuousOn.comp (by fun_prop) fun s hs => hs)
            continuousOn_invFun := continuous_fst.comp_continuousOn
              (κ.continuousOn_symm.comp (by fun_prop) fun s hs => hs) }, rfl, fun s hs => a s hs⟩

/-- A chart in which the horizontal axis is `K` can be turned over so that its sides are the
sides of the strip. -/
theorem orient (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {ξ : ℝ} (hξ : (ξ, (0 : ℝ)) ∈ Φ.source)
    {K K' : Set S} (ax : ∀ q ∈ Φ.source, Φ q ∈ K ↔ q.2 = 0) (h : CrossAt K K' (Φ (ξ, 0))) :
    ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), Φ (ξ, 0) ∈ φ.source ∧ φ (Φ (ξ, 0)) = 0 ∧
      φ.source ⊆ Φ.target ∧
      ∀ Q ∈ φ.source, (Q ∈ K ↔ (φ Q).2 = 0) ∧ (Q ∈ K' ↔ (φ Q).1 = 0) ∧
        (0 ≤ (φ Q).2 ↔ 0 ≤ (Φ.symm Q).2) := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  -- the change of charts
  let κ := φ.symm.trans Φ.symm
  have κs : ∀ q, q ∈ κ.source ↔ q ∈ φ.target ∧ φ.symm q ∈ Φ.target := fun q => by
    simp [κ, OpenPartialHomeomorph.trans_source]
  have κa : ∀ q ∈ κ.source, (κ q).2 = 0 ↔ q.2 = 0 := by
    intro q hq
    obtain ⟨m1, m2⟩ := (κs q).1 hq
    change (Φ.symm (φ.symm q)).2 = 0 ↔ _
    rw [← ax _ (Φ.map_target m2)]
    rw [Φ.right_inv m2, (h3 _ (φ.map_target m1)).1, φ.right_inv m1]
  have e0 : φ.symm (0 : ℝ × ℝ) = Φ (ξ, 0) := by rw [← h2, φ.left_inv h1]
  have m0 : (0 : ℝ × ℝ) ∈ κ.source := (κs _).2 ⟨by rw [← h2]; exact φ.map_source h1, by
    rw [e0]; exact Φ.map_source hξ⟩
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 κ.open_source _ m0
  have cont : ContinuousOn (fun q => (κ q).2) (Metric.ball 0 r) :=
    continuous_snd.comp_continuousOn (κ.continuousOn.mono hr)
  -- the sides are constant on the two halves
  have half : ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ Metric.ball 0 r → (∀ q ∈ U, q.2 ≠ 0) →
      (∀ q ∈ U, 0 < (κ q).2) ∨ (∀ q ∈ U, (κ q).2 < 0) := by
    intro U cU sU nU
    by_contra w
    push Not at w
    obtain ⟨⟨a, ha, a0⟩, b, hb, b0⟩ := w
    obtain ⟨q, hq, q0⟩ := cU.isPreconnected.intermediate_value ha hb (cont.mono sU) ⟨a0, b0⟩
    exact nU q hq ((κa q (hr (sU hq))).1 q0)
  have up := half (Metric.ball 0 r ∩ {q | 0 < q.2})
    ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
    inter_subset_left (fun q hq => (show 0 < q.2 from hq.2).ne')
  have dn := half (Metric.ball 0 r ∩ {q | q.2 < 0})
    ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
    inter_subset_left (fun q hq => (show q.2 < 0 from hq.2).ne)
  -- the change of charts is open
  have opn : ∀ ε : ℝ, ε ≠ 0 → ∃ q ∈ Metric.ball (0 : ℝ × ℝ) r, 0 < ε * (κ q).2 := by
    intro ε hε
    have o : κ '' (Metric.ball 0 r) ∈ 𝓝 (κ 0) :=
      (κ.isOpen_image_of_subset_source Metric.isOpen_ball hr).mem_nhds
        ⟨0, Metric.mem_ball_self r0, rfl⟩
    have k0 : (κ 0).2 = 0 := (κa _ m0).2 rfl
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 o
    have mem : ((κ 0).1, (ε / |ε|) * (δ / 2)) ∈ Metric.ball (κ 0) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, k0, Real.dist_eq, sub_zero, abs_mul, abs_div,
        abs_abs, div_self (abs_ne_zero.2 hε), one_mul, abs_of_pos (by linarith)]
      exact max_lt δ0 (by linarith)
    obtain ⟨q, hq, e⟩ := hδ mem
    refine ⟨q, hq, ?_⟩
    rw [e]
    have : 0 < |ε| := abs_pos.2 hε
    have : ε * (ε / |ε| * (δ / 2)) = |ε| * (δ / 2) := by
      field_simp; rw [sq_abs]
    simp only [this]; positivity
  have key : (∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, (0 ≤ q.2 ↔ 0 ≤ (κ q).2)) ∨
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, (0 ≤ -q.2 ↔ 0 ≤ (κ q).2) := by
    have z : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, q.2 = 0 → (κ q).2 = 0 := fun q hq e =>
      (κa q (hr hq)).2 e
    rcases up with up | up <;> rcases dn with dn | dn
    · exfalso
      obtain ⟨q, hq, k⟩ := opn (-1) (by norm_num)
      rcases lt_trichotomy q.2 0 with c | c | c
      · linarith [dn q ⟨hq, c⟩]
      · linarith [z q hq c]
      · linarith [up q ⟨hq, c⟩]
    · left; intro q hq
      rcases lt_trichotomy q.2 0 with c | c | c
      · have := dn q ⟨hq, c⟩; constructor <;> intro <;> linarith
      · have := z q hq c; rw [this, c]
      · have := up q ⟨hq, c⟩; constructor <;> intro <;> linarith
    · right; intro q hq
      rcases lt_trichotomy q.2 0 with c | c | c
      · have := dn q ⟨hq, c⟩; constructor <;> intro <;> linarith
      · have := z q hq c; rw [this, c]; simp
      · have := up q ⟨hq, c⟩; constructor <;> intro <;> linarith
    · exfalso
      obtain ⟨q, hq, k⟩ := opn 1 (by norm_num)
      rcases lt_trichotomy q.2 0 with c | c | c
      · linarith [dn q ⟨hq, c⟩]
      · linarith [z q hq c]
      · linarith [up q ⟨hq, c⟩]
  -- restrict the chart
  have oN : IsOpen (φ.symm '' (Metric.ball 0 r)) :=
    φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun q hq => ((κs q).1 (hr hq)).1
  have facts : ∀ Q ∈ φ.source ∩ φ.symm '' (Metric.ball 0 r), φ Q ∈ Metric.ball (0 : ℝ × ℝ) r ∧
      Q ∈ Φ.target ∧ κ (φ Q) = Φ.symm Q := by
    rintro Q ⟨hQ, q, hq, rfl⟩
    obtain ⟨m1, m2⟩ := (κs q).1 (hr hq)
    refine ⟨by rwa [φ.right_inv m1], m2, ?_⟩
    change Φ.symm (φ.symm (φ (φ.symm q))) = _
    rw [φ.right_inv m1]
  have in0 : Φ (ξ, 0) ∈ φ.source ∩ φ.symm '' (Metric.ball 0 r) :=
    ⟨h1, 0, Metric.mem_ball_self r0, e0⟩
  rcases key with key | key
  · refine ⟨φ.restrOpen _ oN, in0, h2, fun Q hQ => (facts Q hQ).2.1, fun Q hQ => ?_⟩
    obtain ⟨k1, k2, k3⟩ := facts Q hQ
    refine ⟨(h3 Q hQ.1).1, (h3 Q hQ.1).2, ?_⟩
    have := key _ k1
    rw [k3] at this; exact this
  · let F : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
    have Fa : ∀ q, F q = (q.1, -q.2) := fun q => rfl
    refine ⟨(φ.restrOpen _ oN).transHomeomorph F, in0, ?_, fun Q hQ => (facts Q hQ).2.1,
      fun Q hQ => ?_⟩
    · change F (φ (Φ (ξ, 0))) = 0
      rw [h2, Fa]; simp
    obtain ⟨k1, k2, k3⟩ := facts Q hQ
    change (Q ∈ K ↔ (F (φ Q)).2 = 0) ∧ (Q ∈ K' ↔ (F (φ Q)).1 = 0) ∧ (0 ≤ (F (φ Q)).2 ↔ _)
    rw [Fa]
    refine ⟨by rw [(h3 Q hQ.1).1]; exact neg_eq_zero.symm, (h3 Q hQ.1).2, ?_⟩
    have := key _ k1
    rw [k3] at this; exact this

/-- A chart that is the chart of the strip on the lower side, and in which the crossing curve is
vertical on the upper side. -/
theorem exists_hat (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {ξ : ℝ} (hξ : (ξ, (0 : ℝ)) ∈ Φ.source)
    {K K' : Set S} (ax : ∀ q ∈ Φ.source, Φ q ∈ K ↔ q.2 = 0) (h : CrossAt K K' (Φ (ξ, 0))) :
    ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), Φ (ξ, 0) ∈ φ.source ∧ φ.source ⊆ Φ.target ∧
      ∀ Q ∈ φ.source, ((Φ.symm Q).2 ≤ 0 → φ Q = Φ.symm Q) ∧
        (0 ≤ (φ Q).2 → (φ Q).1 = ξ → Q ∈ K') := by
  classical
  obtain ⟨φ, h1, h2, sub, h3⟩ := orient Φ hξ ax h
  let κ := φ.symm.trans Φ.symm
  have κs : ∀ q, q ∈ κ.source ↔ q ∈ φ.target ∧ φ.symm q ∈ Φ.target := fun q => by
    simp [κ, OpenPartialHomeomorph.trans_source]
  have κa : ∀ q ∈ κ.source, (κ q).2 = 0 ↔ q.2 = 0 := by
    intro q hq
    obtain ⟨m1, m2⟩ := (κs q).1 hq
    change (Φ.symm (φ.symm q)).2 = 0 ↔ _
    rw [← ax _ (Φ.map_target m2)]
    rw [Φ.right_inv m2, (h3 _ (φ.map_target m1)).1, φ.right_inv m1]
  have κf : ∀ Q ∈ φ.source, φ Q ∈ κ.source ∧ κ (φ Q) = Φ.symm Q := fun Q hQ =>
    ⟨(κs _).2 ⟨φ.map_source hQ, by rw [φ.left_inv hQ]; exact sub hQ⟩, by
      change Φ.symm (φ.symm (φ Q)) = _; rw [φ.left_inv hQ]⟩
  obtain ⟨g, g1, g2⟩ := axis_homeo κ κa
  -- on the upper side the first coordinate is adjusted to the strip
  let φ' := φ.trans (g.prod (OpenPartialHomeomorph.refl ℝ))
  have φs : ∀ Q, Q ∈ φ'.source ↔ Q ∈ φ.source ∧ (φ Q).1 ∈ g.source := fun Q => by
    simp [φ', OpenPartialHomeomorph.trans_source]
  have φa : ∀ Q, φ' Q = (g (φ Q).1, (φ Q).2) := fun Q => rfl
  have m0 : (0 : ℝ) ∈ g.source := by
    rw [g1]; have := (κf _ h1).1; rw [h2] at this; exact this
  have g0 : g 0 = ξ := by
    have a := g2 0 m0
    have b := (κf _ h1).2
    rw [h2, Φ.left_inv hξ] at b
    exact congrArg Prod.fst (a.symm.trans b)
  let N := φ'.source
  have oN : IsOpen N := φ'.open_source
  let a := φ'
  let b := Φ.symm.restrOpen N oN
  have bs : b.source = N := by
    change Φ.target ∩ N = N
    exact inter_eq_right.2 fun Q hQ => sub ((φs Q).1 hQ).1
  let s : Set S := {Q | 0 ≤ (Φ.symm Q).2}
  let t : Set (ℝ × ℝ) := {y | 0 ≤ y.2}
  have Ha : a.IsImage s t := fun Q hQ => (h3 Q ((φs Q).1 hQ).1).2.2
  have Hb : b.IsImage s t := fun Q _ => Iff.rfl
  have fr : ∀ Q ∈ N, Q ∈ frontier s → (Φ.symm Q).2 = 0 := by
    intro Q hQ hf
    have := (Hb.frontier (bs ▸ hQ)).2 hf
    exact (frontier_le_subset_eq continuous_const continuous_snd this).symm
  have on0 : ∀ Q ∈ N, (Φ.symm Q).2 = 0 → a Q = Φ.symm Q := by
    intro Q hQ e
    obtain ⟨q1, q2⟩ := (φs Q).1 hQ
    have : Q ∈ K := by
      have := (ax _ (Φ.map_target (sub q1))).2 e
      rwa [Φ.right_inv (sub q1)] at this
    have y0 : (φ Q).2 = 0 := (h3 Q q1).1.1 this
    have e1 : φ Q = ((φ Q).1, 0) := Prod.ext rfl y0
    change φ' Q = _
    rw [φa, y0, ← g2 _ q2, ← e1, (κf Q q1).2]
  let f := a.piecewise b s t Ha Hb (by rw [bs]) fun Q hQ => on0 Q hQ.1 (fr Q hQ.1 hQ.2)
  have fs : f.source = N := by
    change s.ite a.source b.source = N
    rw [bs]; exact Set.ite_same _ _
  have fu : ∀ Q ∈ s, f Q = φ' Q := fun Q hQ => Set.piecewise_eq_of_mem _ _ _ hQ
  have fl : ∀ Q ∉ s, f Q = Φ.symm Q := fun Q hQ => Set.piecewise_eq_of_notMem _ _ _ hQ
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [fs]; exact (φs _).2 ⟨h1, by rw [h2]; exact m0⟩
  · rw [fs]; exact fun Q hQ => sub ((φs Q).1 hQ).1
  · intro Q hQ
    rw [fs] at hQ
    obtain ⟨q1, q2⟩ := (φs Q).1 hQ
    constructor
    · intro l
      by_cases k : Q ∈ s
      · rw [fu Q k]; exact on0 Q hQ (le_antisymm l k)
      · exact fl Q k
    · intro l e
      have k : Q ∈ s := by
        by_contra k
        rw [fl Q k] at l; exact k l
      rw [fu Q k, φa] at e
      refine (h3 Q q1).2.1.2 (g.injOn q2 m0 (e.trans g0.symm))

end Hat

end DiskGraphs
