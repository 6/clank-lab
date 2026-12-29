import PositiveKernel
import Contract

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace KLPS

lemma Global.eq_jet {f g : Fn} (hf : Global f) (hg : Global g) (he : EqOn f g I) (j : ℕ) :
    EqOn (iteratedDeriv j f) (iteratedDeriv j g) I :=
  ((hf.within j).symm.trans (iteratedDerivWithin_congr he)).trans (hg.within j)

lemma box4 {x t : ℝ} (hx : x ∈ I) (ht : t ∈ Icc (-3 : ℝ) 3) :
    x-t ∈ Icc (-4 : ℝ) 4 :=
  ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩

lemma kernel_limit {g : Fn} (hg : Continuous g) :
    Approaches atTop (fun N => slide (kernel N) g) g := by
  intro ε hε
  have hc := hg.continuousOn (s := Icc (-4 : ℝ) 4)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  simp only [Real.norm_eq_abs] at hM
  have hM' := (abs_nonneg _).trans (hM 0 (by norm_num))
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (half_pos hε)
  let δ := min d 1
  have hd' : 0 < δ := lt_min hd zero_lt_one
  have hδ : δ ≤ 1 := min_le_right _ _
  obtain ⟨h₀,h₁⟩ := ratio_mem hd' hδ
  have ht : Tendsto (fun N : ℕ => (6*(M+M)/δ)*ratio δ^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul (6*(M+M)/δ)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with N hN x hx
  have hx' : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine (kernel_estimate hg hd' hδ (add_nonneg hM' hM') (half_pos hε).le ?_ ?_ N).trans
    (by linarith)
  · intro t ht
    exact (abs_sub _ _).trans (add_le_add (hM _ (box4 hx ht)) (hM x hx'))
  intro t ht'
  have ht₁ : t ∈ Icc (-3 : ℝ) 3 := abs_le.mp (by linarith : |t| ≤ 3)
  rw [← Real.dist_eq]
  exact h _ (box4 hx ht₁) _ hx' (by simpa [Real.dist_eq] using ht'.trans (min_le_left d 1))

variable {g : Fn} (hg : Seed g)

namespace Seed

lemma poly_exists (hg : Seed g) (N : ℕ) :
    ∃ P : Poly, P.natDegree ≤ 2*N ∧ EqOn (val P) (slide (kernel N) g) I := by
  obtain ⟨p,hp,he⟩ := kernel_poly N
  obtain ⟨P,hP,h⟩ := slide_poly p hg.smooth.continuous hg.supp
  exact ⟨P,hP.trans hp,by rwa [he] at h⟩

def poly (hg : Seed g) (N : ℕ) := (hg.poly_exists N).choose
lemma degree (hg : Seed g) (N : ℕ) : (hg.poly N).natDegree ≤ 2*N :=
  (hg.poly_exists N).choose_spec.1

lemma on_I (hg : Seed g) (N : ℕ) :
    EqOn (val (hg.poly N)) (slide (kernel N) g) I := (hg.poly_exists N).choose_spec.2

lemma jets (hg : Seed g) (N j : ℕ) :
    EqOn (iteratedDeriv j (val (hg.poly N))) (slide (kernel N) (iteratedDeriv j g)) I := by
  rw [← slide_jet (kernel_cont _) hg.smooth]
  exact (global_val _).eq_jet (slide_global (kernel_cont _) hg.smooth) (hg.on_I _) _

lemma limit (hg : Seed g) (j : ℕ) :
    Approaches atTop (fun N => iteratedDeriv j (val (hg.poly N))) (iteratedDeriv j g) :=
  (kernel_limit (hg.smooth.jet j).continuous).congr
    (Eventually.of_forall fun N => (hg.jets N j).symm) (fun _ _ => rfl)

lemma poly_nn (hg : Seed g) (N : ℕ) {x : ℝ} (hx : x ∈ I) : 0 ≤ val (hg.poly N) x := by
  rw [hg.on_I N hx,slide]
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun t ht => mul_nonneg (kernel_nn N ht) (hg.nn _))

lemma zero_jet (hg : Seed g) {x : ℝ} (hx : |x| < radius + 2*hg.δ) (j : ℕ) :
    iteratedDeriv j g x = 0 := by
  have e : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact hg.gap y (le_of_lt hy)
  rw [e.iteratedDeriv_eq, iteratedDeriv_const]
  simp

lemma decay (hg : Seed g) (j : ℕ) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (N : ℕ) (x : ℝ), |x| ≤ radius + hg.δ →
      |iteratedDeriv j (val (hg.poly N)) x| ≤ C * ρ^N := by
  have hc := (hg.smooth.jet j).continuous
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-4 : ℝ) 4))
  simp only [Real.norm_eq_abs] at hM
  have hM' := (abs_nonneg _).trans (hM 0 (by norm_num))
  have hd := half_pos hg.pos
  have hδ : hg.δ/2 ≤ 1 := by linarith [hg.small]
  obtain ⟨h₀,h₁⟩ := ratio_mem hd hδ
  refine ⟨6*M/(hg.δ/2), ratio (hg.δ/2), by positivity, h₀, h₁, fun N x hx => ?_⟩
  have hx' : x ∈ I := abs_le.mp (hx.trans (by unfold radius; linarith [hg.small]))
  rw [hg.jets N j hx']
  have h := kernel_estimate hc hd hδ hM' le_rfl (x := x) (c := 0)
    (fun t ht => by rw [sub_zero]; exact hM _ (box4 hx' ht))
    (fun t ht => by
      rw [hg.zero_jet ((abs_sub _ _).trans_lt (by linarith [hg.pos])), sub_zero, abs_zero]) N
  simpa using h

end Seed
end KLPS

#print axioms KLPS.Seed.limit
#print axioms KLPS.Seed.decay
