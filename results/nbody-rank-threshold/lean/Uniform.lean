import RankThreshold
import Interfaces
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform displacement on a capped orbit

Isolation and the cap give a fixed separation scale for all but one pair.
Crossing a smaller annulus takes a definite amount of time by the ordinary
kinetic bound. Thus on a sufficiently short segment we can use either the
original coordinates throughout, or one fixed merge throughout.
-/

noncomputable section
namespace RankThreshold
open Set Merge

namespace Displacement

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d}
  {s t T : ℝ}

/-- Take the first hit of the upper level, then the last hit of the lower
level before it. -/
private theorem crossing {f : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ A) (hAB : A < B) (hb : B ≤ f b) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, u ≤ v ∧ f u = A ∧ f v = B ∧
      ∀ w ∈ Icc u v, f w ∈ Icc A B := by
  obtain ⟨v, ⟨hv, hvB⟩, hfirst⟩ :=
    (isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := B)))
      inter_subset_left).exists_isLeast
      (by
        obtain ⟨w, hw, hwB⟩ := intermediate_value_Icc hab hf ⟨ha.trans hAB.le, hb⟩
        exact ⟨w, hw, hwB⟩)
  change f v = B at hvB
  have hsub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv.2
  obtain ⟨u, ⟨hu, huA⟩, hlast⟩ :=
    (isCompact_Icc.of_isClosed_subset
      ((hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := A)))
      inter_subset_left).exists_isGreatest
      (by
        obtain ⟨w, hw, hwA⟩ := intermediate_value_Icc hv.1 (hf.mono hsub)
          ⟨ha, hAB.le.trans_eq hvB.symm⟩
        exact ⟨w, hw, hwA⟩)
  change f u = A at huA
  refine ⟨u, hsub hu, v, hv, hu.2, huA, hvB, ?_⟩
  intro w hw
  have haw := hu.1.trans hw.1
  constructor
  · by_contra! h
    have hsub' : Icc w v ⊆ Icc a v := Icc_subset_Icc_left haw
    obtain ⟨p, hp, hpA⟩ := intermediate_value_Icc hw.2 (hf.mono (hsub'.trans hsub))
      ⟨h.le, hAB.le.trans_eq hvB.symm⟩
    have he : w = u := le_antisymm (hp.1.trans (hlast ⟨hsub' hp, hpA⟩)) hw.1
    exact h.ne (he ▸ huA)
  · by_contra! h
    have hsub' : Icc a w ⊆ Icc a b := Icc_subset_Icc_right (hw.2.trans hv.2)
    obtain ⟨p, hp, hpB⟩ := intermediate_value_Icc haw (hf.mono hsub')
      ⟨ha.trans hAB.le, h.le⟩
    have he : w = v := le_antisymm hw.2 ((hfirst ⟨hsub' hp, hpB⟩).trans hp.2)
    exact h.ne (he ▸ hvB.symm)

private theorem annulus {f : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (uIcc s t)) (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t)
    (hal : f a ≤ r) (hbh : 2*r ≤ f b) :
    ∃ u ∈ uIcc s t, ∃ v ∈ uIcc s t, f u = r ∧ f v = 2*r ∧
      ∀ w ∈ uIcc u v, f w ∈ Icc r (2*r) := by
  rcases le_total a b with h | h
  · have hsub := Icc_subset_uIcc.trans (uIcc_subset_uIcc ha hb)
    obtain ⟨u, hu, v, hv, huv, hfu, hfv, h⟩ :=
      crossing h (hf.mono hsub) hal (by linarith : r < 2*r) hbh
    exact ⟨u, hsub hu, v, hsub hv, hfu, hfv, by rwa [uIcc_of_le huv]⟩
  · have hsub := Icc_subset_uIcc.trans (uIcc_subset_uIcc hb ha)
    obtain ⟨v, hv, u, hu, hvu, hfv, hfu, hw⟩ :=
      crossing h (hf.neg.mono hsub) (neg_le_neg hbh)
        (by linarith : -(2*r) < -r) (neg_le_neg hal)
    refine ⟨u, hsub hu, v, hsub hv, neg_injective hfu, neg_injective hfv, ?_⟩
    rw [uIcc_comm, uIcc_of_le hvu]
    exact fun w h => ⟨neg_le_neg_iff.mp (hw w h).2, neg_le_neg_iff.mp (hw w h).1⟩

private theorem pos_deriv {t : ℝ} (hx : Solves m x t) (i : Fin n) :
    HasDerivAt (fun s => (x s).1 i) ((x t).2 i) t := by
  have hq : HasDerivAt (fun s => (x s).1) (x t).2 t :=
    by simpa using hx.2.hasFDerivAt.fst.hasDerivAt
  exact hasDerivAt_pi.mp hq i

private theorem merged_deriv {t : ℝ} (hx : Solves m x t) (i j k : Fin n) :
    HasDerivAt (fun s => points m (x s).1 i j k) (points m (x t).2 i j k) t := by
  by_cases hk : k = i
  · simp only [points, ite_eq_left hk, bary]
    exact (((pos_deriv hx i).const_smul (m i)).add
      ((pos_deriv hx j).const_smul (m j))).const_smul (m i + m j)⁻¹
  · simp only [points, ite_eq_right hk]
    exact pos_deriv hx k

private theorem travel {u v K : ℝ} {q p : ℝ → Vec d}
    (hu : u ∈ uIcc s t) (hv : v ∈ uIcc s t) (hK : 0 ≤ K)
    (hq : ∀ w ∈ uIcc u v, HasDerivAt q (p w) w)
    (hp : ∀ w ∈ uIcc u v, ‖p w‖ ≤ K) :
    ‖q u - q v‖ ≤ K * |s-t| := by
  have h := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hq w hw).hasDerivWithinAt) hp right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.dist_eq] using Real.dist_le_of_mem_uIcc hu hv) hK)

private theorem speed {μ E : ℝ} (hμ : 0 < μ) (hm : ∀ i, 0 ≤ m i) {v : Points n d}
    (he : Merge.kinetic m v ≤ E) {k : Fin n} (hk : μ ≤ m k) :
    ‖v k‖ ≤ 1 + E / (μ / 2) := by
  have h : μ / 2 * ‖v k‖ ^ 2 ≤ E := calc
    _ ≤ m k / 2 * ‖v k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ Merge.kinetic m v := Finset.single_le_sum
      (f := fun i => m i / 2 * ‖v i‖ ^ 2)
      (fun i _ => mul_nonneg (div_nonneg (hm i) (by norm_num)) (sq_nonneg _)) (Finset.mem_univ k)
    _ ≤ E := he
  have hsq : ‖v k‖ ^ 2 ≤ E / (μ / 2) :=
    (le_div_iff₀' (half_pos hμ)).mpr h
  nlinarith [sq_nonneg (‖v k‖ - 1)]

/-- Isolation at a scale strictly larger than the outer radius. -/
private theorem others {c M r : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hsmall : (2*r)^2 * M < c) (hiso : Isolated m z c) (hcap : B m z ≤ M)
    {i j : Fin n} (hij : i ≠ j) (hp : ‖z.1 i - z.1 j‖ ≤ 2*r) :
    ∀ k l, k ≠ l → (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → r ≤ ‖z.1 k - z.1 l‖ := by
  intro k l hkl h₁ h₂
  by_contra! h
  have hmax := max_le hp (h.le.trans (by linarith : r ≤ 2*r))
  exact (not_le.mpr hsmall) ((hiso i j k l hij hkl h₁ h₂).trans
    ((mul_le_mul_of_nonneg_left hcap (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) hmax 2) hM.le)))

private theorem stays_close {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hshort : (2*K) * |s-t| < r)
    (hx : ∀ w ∈ uIcc s t, Solves m x w)
    (hspeed : ∀ w ∈ uIcc s t,
      (∀ k l, k ≠ l → r ≤ ‖(x w).1 k - (x w).1 l‖) → ∀ k, ‖(x w).2 k‖ ≤ K)
    {i j : Fin n}
    (hother : ∀ w ∈ uIcc s t, ‖(x w).1 i - (x w).1 j‖ ≤ 2*r →
      ∀ k l, k ≠ l → (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → r ≤ ‖(x w).1 k - (x w).1 l‖)
    {a : ℝ} (ha : a ∈ uIcc s t) (hclose : ‖(x a).1 i - (x a).1 j‖ ≤ r) :
    ∀ b ∈ uIcc s t, ‖(x b).1 i - (x b).1 j‖ < 2*r := by
  let q := fun w => (x w).1 i - (x w).1 j
  let p := fun w => (x w).2 i - (x w).2 j
  have hd : ∀ w ∈ uIcc s t, HasDerivAt q (p w) w :=
    fun w hw => (pos_deriv (hx w hw) i).sub (pos_deriv (hx w hw) j)
  intro b hb
  by_contra! hfar
  have hc : ContinuousOn (fun w => ‖q w‖) (uIcc s t) :=
    fun w hw => (hd w hw).continuousAt.norm.continuousWithinAt
  obtain ⟨u, hu, v, hv, hlu, hlv, hband⟩ := annulus hr hc ha hb hclose hfar
  have hsub := uIcc_subset_uIcc hu hv
  have hp : ∀ w ∈ uIcc u v, ‖p w‖ ≤ 2*K := by
    intro w hw
    have hvel := hspeed w (hsub hw) (by
      intro k l hkl
      by_cases h₁ : (k,l) = (i,j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        exact (hband w hw).1
      by_cases h₂ : (k,l) = (j,i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        rw [norm_sub_rev]
        exact (hband w hw).1
      exact hother w (hsub hw) (hband w hw).2 k l hkl h₁ h₂)
    exact (norm_sub_le _ _).trans ((add_le_add (hvel i) (hvel j)).trans_eq (two_mul K).symm)
  have h := travel hu hv (by positivity : 0 ≤ 2*K) (fun w hw => hd w (hsub hw)) hp
  have h' := (norm_sub_norm_le (q v) (q u)).trans_eq (norm_sub_rev _ _)
  change ‖q u‖ = r at hlu
  change ‖q v‖ = 2*r at hlv
  linarith only [hlu, hlv, h', h, hshort]

private theorem within_orbit (hs : s ∈ uIcc 0 T \ {T}) (ht : t ∈ uIcc 0 T \ {T}) :
    uIcc s t ⊆ uIcc 0 T \ {T} := by
  intro w hw
  refine ⟨uIcc_subset_uIcc hs.1 ht.1 hw, ?_⟩
  simp only [mem_sdiff, mem_singleton_iff, mem_uIcc] at hs ht hw ⊢
  grind

private theorem mass_rep {μ : ℝ} (hm : ∀ k, 0 < m k) (hmin : ∀ k, μ ≤ m k)
    {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    μ ≤ masses m i j (rep i j k) := by
  unfold masses
  rw [ite_eq_right (rep_ne_retired hij k)]
  split
  · exact (hmin i).trans (le_add_of_nonneg_right (hm j).le)
  · exact hmin _

end Displacement

open Displacement

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d} {T : ℝ}

/-- A cap on the pair bindings, together with isolation and kinetic bounds,
gives a common modulus for all positions up to either finite endpoint. -/
theorem uniformDisplacement (hn : 3 ≤ n) (_hd : 2 ≤ d) (hm : ∀ i, 0 < m i)
    (he : FiniteEnd m z x T) (hk : OrbitKinetic m x T)
    (hi : OrbitIsolation m x T) (hc : Capped m x T) :
    UniformDisplacement x T := by
  obtain ⟨C, hC, hkin⟩ := hk
  obtain ⟨c, hcpos, hiso⟩ := hi
  obtain ⟨L, hbinding⟩ := hc
  let M := max 1 L
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hcap : ∀ t ∈ uIcc 0 T \ {T}, B m (x t) ≤ M := by
    intro t ht
    apply B_le hM1
    intro i j
    by_cases h : i = j
    · subst j
      rw [binding_self]
      exact hM.le
    exact (hbinding t ht i j h).trans (le_max_right _ _)
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image m
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmin : ∀ k, m a ≤ m k := fun k => ha k (Finset.mem_univ k)
  have hμ := hm a
  intro ε hε
  let r := min (ε / 6) (Real.sqrt (c / M) / 3)
  have hsqrt := Real.sqrt_pos.mpr (div_pos hcpos hM)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have heps : 6*r ≤ ε := by linarith only [show r ≤ ε / 6 from min_le_left _ _]
  have hsmall : (2*r)^2 * M < c := by
    have hlt : 2*r < Real.sqrt (c / M) := by
      linarith only [hsqrt, show r ≤ Real.sqrt (c / M) / 3 from min_le_right _ _]
    apply (lt_div_iff₀ hM).mp
    exact (pow_lt_pow_left₀ hlt (by positivity) (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt (div_pos hcpos hM).le)
  let E := C * (M + 1/r)
  let K := 1 + E / (m a / 2)
  have hE : 0 < E := by unfold E; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r / (2*K), by positivity, ?_⟩
  intro s hs t ht hst k
  have hshort := (lt_div_iff₀' (by positivity : 0 < 2*K)).mp hst
  have htime : K * |s-t| < r := by linarith only [hr, hshort]
  have hsub := within_orbit hs ht
  have hx : ∀ w ∈ uIcc s t, Solves m x w := fun w hw => he.2.2.1 w (hsub hw)
  have hspeed : ∀ w ∈ uIcc s t,
      (∀ i j, i ≠ j → r ≤ ‖(x w).1 i - (x w).1 j‖) → ∀ l, ‖(x w).2 l‖ ≤ K := by
    intro w hw hsep l
    have hke : Merge.kinetic m (x w).2 ≤ E :=
      ((hkin w (hsub hw)).1 r hr hsep).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hM1 _) hC.le)
    exact speed hμ (fun i => (hm i).le) hke (hmin l)
  by_cases hsep : ∀ w ∈ uIcc s t, ∀ i j, i ≠ j → r ≤ ‖(x w).1 i - (x w).1 j‖
  · have hmove := travel (left_mem_uIcc (a := s) (b := t)) right_mem_uIcc hK.le
      (fun w hw => pos_deriv (hx w hw) k) (fun w hw => hspeed w hw (hsep w hw) k)
    exact hmove.trans_lt (htime.trans (by linarith only [hr, heps]))
  push Not at hsep
  obtain ⟨b, hb, i, j, hij, hnear⟩ := hsep
  have hother := fun w (hw : w ∈ uIcc s t) =>
    others hr hM hsmall (hiso w (hsub hw)) (hcap w (hsub hw)) hij
  have hstay := stays_close hr hK.le hshort hx hspeed hother hb hnear.le
  let l := rep i j k
  have hmerged : ∀ w ∈ uIcc s t, ‖points m (x w).2 i j l‖ ≤ K := by
    intro w hw
    have hke : Merge.kinetic (masses m i j) (points m (x w).2 i j) ≤ E :=
      ((hkin w (hsub hw)).2 i j hij r hr (hother w hw (hstay w hw).le)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (hcap w (hsub hw)) _) hC.le)
    exact speed hμ (masses_nonneg (fun p => (hm p).le) i j) hke (mass_rep hm hmin hij k)
  have hmove := travel (left_mem_uIcc (a := s) (b := t)) right_mem_uIcc hK.le
    (fun w hw => merged_deriv (hx w hw) i j l) hmerged
  have hleft := (points_rep_dist hm (x s).1 i j k).trans_lt (hstay s left_mem_uIcc)
  have hright := (points_rep_dist hm (x t).1 i j k).trans_lt (hstay t right_mem_uIcc)
  rw [norm_sub_rev] at hleft
  apply (norm_sub_le_norm_sub_add_norm_sub _ (points m (x s).1 i j l) _).trans_lt
  apply (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (points m (x t).1 i j l) _)).trans_lt
  exact (add_lt_add hleft (add_lt_add (hmove.trans_lt htime) hright)).trans
    (by linarith only [hr, heps])

#print axioms uniformDisplacement

end RankThreshold
