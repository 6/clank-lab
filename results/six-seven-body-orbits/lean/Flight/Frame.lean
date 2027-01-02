import Flight.Canonical

/-! # Transport from physical variables to two constrained columns -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Metric Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {m : ι → ℝ} {i j s : ι} {B W : ℝ}
local notation "d" => Setting.d

structure Frame (m : ι → ℝ) (B W : ℝ) (z : FullPhase ι) : Prop where
  x : ‖moment m z.1‖ ≤ B
  p : ‖moment m z.2‖ ≤ B
  spin : ∀ u w : Space, ‖u‖ = 1 → ‖w‖ = 1 → |totalSpin m z.1 z.2 u w| ≤ B
  cap : ‖z‖ ≤ W

omit [Setting] in
lemma indices (hc : Fintype.card ι = k+3) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) :
    ∃ e : Fin (k+2) ≃ {l // l ≠ i}, (e (b k)).val = j ∧ (e (a k)).val = s := by
  obtain ⟨e,h⟩ := Relative.index (k := k+1) hc hij
  have he : e.symm ⟨s,his.symm⟩ ≠ b k := by
    intro hh
    have := e.apply_symm_apply ⟨s,his.symm⟩
    rw [hh] at this
    exact hjs (h.symm.trans (congrArg Subtype.val this))
  refine ⟨(Equiv.swap (a k) (e.symm ⟨s,his.symm⟩)).trans e,?_,by simp⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm he.symm]
  exact h

variable (e : Fin (k+2) ≃ {l // l ≠ i}) (r : ℝ)
def cols (m : ι → ℝ) (z : FullPhase ι) : Phase k :=
  (Relative.shear r (linear e m z)).2

lemma frame_spin (hm : ∀ l, 0 < m l) {z : FullPhase ι} (h : Frame m B W z) :
    angular (cols e r m z) (B + (∑ l, m l)⁻¹*(2*B*B)) := by
  have hM := Finset.sum_nonneg (s := Finset.univ) fun l _ => (hm l).le
  intro u w hu hw
  unfold cols
  rw [shear_spin,Relative.spin e hm]
  refine (abs_sub _ _).trans (add_le_add (h.spin _ _ hu hw) ?_)
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hM)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM)
  rw [mul_assoc]
  exact (wedge_bound _ _ _ _ hu hw).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h.x h.p (norm_nonneg _) ((norm_nonneg _).trans h.x)) (by norm_num))

lemma tilt_cap {A K : ℝ} {z : Phase k} {t : Fin (k+2) → ℝ}
    (h : ‖z‖ ≤ A*W) (ht : ∀ l, ‖t l • z.1 l‖ ≤ K*W) (hw : 0 < W) (ha : 0 < A) (hk : 0 ≤ K) :
    ‖tilt t z‖ ≤ (A+K)*W := by
  rw [Prod.norm_def,max_le_iff] at h ⊢
  rw [add_mul]
  refine ⟨h.1.trans (le_add_of_nonneg_right (by positivity)),(pi_norm_le_iff_of_nonneg
    (by positivity)).mpr fun l => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ l).trans h.2) (ht l))

set_option maxHeartbeats 800000 in
theorem transfer (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = k+3) (hk : k+2 ≤ d)
    (hb : 0 < B) {K : ℝ} (hK : 0 ≤ K) {o p : Fin (k+2)} (hop : o ≠ p) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W U V Q : ℝ) (t : Fin (k+2) → ℝ) (S : Set (FullPhase ι)),
      0 < W → 0 < U → 0 < V → 0 < Q →
      (∀ z ∈ S, let y := cols e r m z
                let u := mix o p c (tilt t y)
                Frame m B W z ∧ (∀ l, ‖t l • y.1 l‖ ≤ K*W) ∧
                  ‖u.1 (a k)‖ ≤ U ∧ ‖u.1 (b k)‖ ≤ V ∧ ‖u.2 (b k)‖ ≤ Q) →
      volume S ≤ ENNReal.ofReal
        (C * W^(k*(k+1)) * (U*W)^(k+1) * (V*Q)^(k+2)) := by
  let L := (chart e hm hc).trans (marked r)
  obtain ⟨l,hl,hL⟩ := relative_measure L
  obtain ⟨A,hA,hz⟩ := L.toContinuousLinearEquiv.toContinuousLinearMap.bound
  obtain ⟨D,hD,hx⟩ := (change c hop).toContinuousLinearEquiv.toContinuousLinearMap.bound
  obtain ⟨g,hg,hG⟩ := mix_volume c hop
  let H := B + (∑ l, m l)⁻¹*(2*B*B)
  have hM := Finset.sum_nonneg (s := Finset.univ) fun l _ => (hm l).le
  have hh : 0 ≤ H := by unfold H; positivity
  let E := closedBall (0 : Space × Space) B
  have he : volume E ≠ ⊤ := measure_closedBall_lt_top.ne
  let F := D*(A+K)
  have hf : 0 < F := by unfold F; positivity
  have hs := spinConst_nonneg hh d (k+2)
  refine ⟨l*(volume E).toReal*g*spinConst H d (k+2)*F^(k*(k+1))*F^(k+1),
    by positivity,fun W U V Q t S hw hu hv hq ha => ?_⟩
  let R := box k H (F*W) U V Q
  have hsub : S ⊆ L ⁻¹' (E ×ˢ (tilt t ⁻¹' (mix o p c ⁻¹' R))) := by
    intro z h
    obtain ⟨hfr,ht,h₁,h₂,h₃⟩ := ha z h
    refine ⟨?_,mix_spin c hop _ (tilt_spin _ _ (frame_spin e r hm hfr)),?_,h₁,h₂,h₃⟩
    · change (moment m z.1,moment m z.2) ∈ E
      rw [show E = closedBall _ _ from rfl,mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      exact ⟨hfr.x,hfr.p⟩
    have hn : ‖cols e r m z‖ ≤ A*W := by
      have h' : ‖L z‖ ≤ A*W := (hz z).trans (mul_le_mul_of_nonneg_left hfr.cap hA.le)
      rw [Prod.norm_def,max_le_iff] at h'
      exact h'.2
    unfold F
    rw [mul_assoc]
    exact (hx (tilt t (cols e r m z))).trans
      (mul_le_mul_of_nonneg_left (tilt_cap hn ht hw hA hK) hD.le)
  apply (measure_mono hsub).trans
  rw [hL,Measure.volume_eq_prod,Measure.prod_prod]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((tilt_mp t).measure_preimage_le _) bot_le) bot_le).trans
  rw [hG]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (volume_box hk hh (mul_pos hf hw) hu hv hq) bot_le) bot_le) bot_le).trans_eq
  rw [←ENNReal.ofReal_mul hg,← ENNReal.ofReal_toReal he,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hl,ENNReal.ofReal_toReal he]
  congr 1
  simp only [mul_pow]
  ring

end SixSeven.Flight.Twin
