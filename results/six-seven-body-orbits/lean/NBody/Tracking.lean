import NBody.Guard
import NBody.Propagation

/-!
# Displacement bounds independent of the smallest pair separation

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {a b d U : ℝ} {x y : ℝ → Space}

lemma open_speed (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ (b-a)*U := by
  have he : ‖x b-x a‖ ≤ ∫ _t in a..b, U := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hx ?_ (Eventually.of_forall ?_)
      intervalIntegrable_const
    · intro t ht
      obtain ⟨v,hv,_⟩ := h t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v,hv,he⟩ := h t ht
      rwa [hv.deriv]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using he

theorem excursion (hab : a ≤ b) (hd : 0 ≤ d) (hx : ContinuousOn x (Icc a b))
    (hy : ∀ t ∈ Icc a b, ∃ v, HasDerivAt y v t ∧ ‖v‖ ≤ U)
    {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ Icc a b)
    (hclose : ∀ t ∈ K, ‖y t - x t‖ ≤ d)
    (hfar : ∀ t ∈ Ioo a b, t ∉ K → ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ 2*d + (b-a)*U := by
  rcases K.eq_empty_or_nonempty with he|he
  · subst K
    exact (open_speed hab hx (fun t ht => hfar t ht (by simp))).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨s,hs⟩ := hc.exists_isLeast he
  obtain ⟨t,ht⟩ := hc.exists_isGreatest he
  have h₁ := hk hs.1
  have h₂ := hk ht.1
  have h₃ := hs.2 ht.1
  have ha := open_speed h₁.1 (hx.mono (Icc_subset_Icc_right h₁.2)) (U := U)
    fun r hr => hfar r ⟨hr.1,hr.2.trans_le h₁.2⟩ (fun h => hr.2.not_ge (hs.2 h))
  have hb := open_speed h₂.2 (hx.mono (Icc_subset_Icc_left h₂.1)) (U := U)
    fun r hr => hfar r ⟨h₂.1.trans_lt hr.1,hr.2⟩ (fun h => hr.1.not_ge (ht.2 h))
  have hm := change_le_const h₃ (f := y) (C := U) fun r hr =>
    hy r (Icc_subset_Icc h₁.1 h₂.2 hr)
  have he := hclose t ht.1
  rw [norm_sub_rev] at he
  linarith only [norm_sub_le_norm_sub_add_norm_sub (x b) (x t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (x t) (y t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y t) (y s) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y s) (x s) (x a),ha,hb,hm,he,hclose s hs.1]


section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

def SpeedCap (m : ι → ℝ) (B U : ℝ) : Prop :=
  0 ≤ U ∧ ∀ i, 2*allowance ι B ≤ m i * U^2

lemma SpeedCap.single (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i : ι) (hi : ∀ j, i ≠ j → d ≤ ‖x j-x i‖) : ‖y i‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (hm i)
  have he := h.free_speed hi
  linarith only [he,hc.2 i,mul_nonneg (hm i).le (sq_nonneg ‖y i‖)]

lemma SpeedCap.group (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i j : ι) (hij : i ≠ j) (hi : ‖x j-x i‖ < 42*d) :
    ‖(massesAt hm i j).center (y i) (y j)‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (massesAt hm i j).total_pos
  have he := h.pair_speed hij hi
  have ht : m i*U^2 ≤ (massesAt hm i j).total*U^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hm j).le) (sq_nonneg _)
  linarith only [he,ht,hc.2 i]

lemma partner_near (hd : 0 < d) (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d)
    {i j : ι} {s : ℝ} (hs : s ∈ Icc a b) (h : ‖q s j-q s i‖ ≤ d) :
    ∀ t ∈ Icc a b, ‖q t j-q t i‖ < 42*d := by
  intro t hu
  have he (k : ι) : ‖q t k - q s k‖ ≤ 20*d := by
    have h₁ : ‖q t k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht t hu)
    have h₂ : ‖q s k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht s hs)
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (q t k) (q a k) (q s k)]
  have hi := he i
  rw [norm_sub_rev] at hi
  linarith only [hi,he j,h,hd,norm_sub_le_norm_sub_add_norm_sub (q t j) (q s j) (q t i),
    norm_sub_le_norm_sub_add_norm_sub (q s j) (q s i) (q t i)]

lemma Regular.tracked (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t))
    (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d) (i : ι) :
    ‖q b i-q a i‖ ≤ 2*d + (b-a)*U := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  have hx (k : ι) : ContinuousOn (fun t => q t k) (Icc a b) :=
    fun t hu => (hasDerivAt_pi.mp (h.position t hu) k).continuousAt.continuousWithinAt
  by_cases hn : ∀ t ∈ Icc a b, ∀ j, i ≠ j → d ≤ ‖q t j-q t i‖
  · have he := change_le_const hab (f := fun t => q t i) (C := U) fun t hu =>
      ⟨_,hasDerivAt_pi.mp (h.position t hu) i,hc.single (hg t hu) i (hn t hu)⟩
    exact he.trans (le_add_of_nonneg_left (by positivity))
  push Not at hn
  obtain ⟨s,hs,j,hij,hn⟩ := hn
  have hp := partner_near hd ht hs hn.le
  let p := massesAt hm i j
  let K := {t | t ∈ Icc a b ∧ ‖q t j-q t i‖ ≤ d}
  apply excursion hab hd.le (hx i) (K := K) (y := fun t => p.center (q t i) (q t j))
  · intro t hu
    exact ⟨_,p.center_deriv (hasDerivAt_pi.mp (h.position t hu) i)
      (hasDerivAt_pi.mp (h.position t hu) j),hc.group (hg t hu) i j hij (hp t hu)⟩
  · exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le ((hx j).sub (hx i)).norm continuousOn_const) fun _ hu => hu.1
  · exact fun _ hu => hu.1
  · intro t hu
    rw [PairMass.center,add_sub_cancel_left]
    exact (p.left_norm _).trans hu.2
  · intro t hu hk
    have hu' := Ioo_subset_Icc_self hu
    refine ⟨_,hasDerivAt_pi.mp (h.position t hu') i,hc.single (hg t hu') i ?_⟩
    intro k hik
    by_contra! hne
    obtain rfl := (hg t hu').unique hij hik (hp t hu').le (by linarith)
    exact hk ⟨hu',hne.le⟩

end

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

namespace Regular

theorem short_motion (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hs : (b-a)*U ≤ d) :
    ‖q b-q a‖ ≤ 3*d := by
  have ha := left_mem_Icc.mpr hab
  have hd := (hg a ha).positive
  have hstep (t : ℝ) (ht : t ∈ Icc a b) (hu : ∀ s ∈ Icc a t, ‖q s-q a‖ ≤ 10*d) :
      ‖q t-q a‖ ≤ 3*d := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply ((h.mono hsub).tracked ht.1 hc (fun _ hz => hg _ (hsub hz)) hu i).trans
    linarith only [hs,mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 a) hc.1]
  have hg' : ContinuousOn (fun t => ‖q t-q a‖-10*d) (Icc a b) :=
    ((show ContinuousOn q (Icc a b) from fun t ht =>
      (h.position t ht).continuousAt.continuousWithinAt).sub continuousOn_const).norm.sub
        continuousOn_const
  have he := propagate ordConnected_Icc ha hg' (by simp; positivity) (by
    intro t ht hb
    rw [uIcc_of_le ht.1] at hb
    have hh := hstep t ht fun s hu => sub_nonpos.mp (hb s hu)
    linarith)
  exact hstep b (right_mem_Icc.mpr hab) fun t ht => (sub_neg.mp (he t ht)).le

private lemma iterate_motion (hc : SpeedCap m B U) (n : ℕ)
    (h : Regular m q u (Icc a b)) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hn : (b-a)*U ≤ n*d) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    exact (h.short_motion hab hc hg (hn.trans hd.le)).trans
      (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
  | succ n ih =>
    by_cases hs : (b-a)*U ≤ d
    · exact (h.short_motion hab hc hg hs).trans
        (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    have hp : 0 < U := hc.1.lt_of_ne (by rintro rfl; simp [hd.le] at hs)
    let t := b - d/U
    have hat : a ≤ t := le_sub_iff_add_le'.mpr
      (le_sub_iff_add_le.mp ((div_le_iff₀ hp).mpr (le_of_not_ge hs)))
    have htb : t ≤ b := sub_le_self _ (by positivity)
    have he : (b-t)*U = d := by rw [show b-t = d/U by unfold t; ring,div_mul_cancel₀ _ hp.ne']
    have h₁ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
    have h₂ : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat
    have h₃ := (h.mono h₂).short_motion htb hc (fun _ ht => hg _ (h₂ ht)) he.le
    rw [Nat.cast_succ] at hn
    have h₄ := ih (h.mono h₁) hat (fun _ ht => hg _ (h₁ ht)) (by linarith only [he,hn])
    linarith only [he,h₃,h₄,norm_sub_le_norm_sub_add_norm_sub (q b) (q t) (q a)]

theorem displacement (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  exact iterate_motion hc _ h hab hg ((div_le_iff₀ hd).mp (Nat.le_ceil ((b-a)*U/d)))

end Regular
end

end NBody
