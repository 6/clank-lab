import Flight.Edges

/-! # Integral upper bounds on a compact time interval -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {b A B K : ℝ} {f g : ℝ → E} {u : ℝ → F}

def Cost (b : ℝ) (f : ℝ → E) (B : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 b) ∧ (∀ t ∈ Icc 0 b, ‖f t‖ ≤ r t) ∧
    (∫ t in (0:ℝ)..b, r t) ≤ B

namespace Cost

lemma mono (h : Cost b f A) (ha : A ≤ B) : Cost b f B := by
  obtain ⟨r,h₁,h₂,h₃⟩ := h
  exact ⟨r,h₁,h₂,h₃.trans ha⟩

lemma zero (b : ℝ) (hb : 0 ≤ B) : Cost b (fun _ => (0 : E)) B :=
  ⟨fun _ => 0,continuousOn_const,by simp,by simpa⟩

lemma dominated (h : Cost b f A) (he : ∀ t ∈ Icc 0 b, ‖u t‖ ≤ ‖f t‖) : Cost b u A := by
  obtain ⟨r,h₁,h₂,h₃⟩ := h
  exact ⟨r,h₁,fun t ht => (he t ht).trans (h₂ t ht),h₃⟩

lemma mul (h : Cost b f A) (hk : 0 ≤ K)
    (he : ∀ t ∈ Icc 0 b, ‖u t‖ ≤ K * ‖f t‖) : Cost b u (K*A) := by
  obtain ⟨r,h₁,h₂,h₃⟩ := h
  refine ⟨fun t => K*r t,continuousOn_const.mul h₁,fun t ht =>
    (he t ht).trans (mul_le_mul_of_nonneg_left (h₂ t ht) hk),?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h₃ hk

lemma smul [NormedSpace ℝ E] (h : Cost b f A) (k : ℝ) :
    Cost b (fun t => k • f t) (|k| * A) :=
  h.mul (abs_nonneg k) fun _ _ => by rw [norm_smul,Real.norm_eq_abs]

lemma combine (hf : Cost b f A) (hg : Cost b g B) (hb : 0 ≤ b)
    (he : ∀ t ∈ Icc 0 b, ‖u t‖ ≤ ‖f t‖ + ‖g t‖) : Cost b u (A+B) := by
  obtain ⟨r,hr,hr',hr''⟩ := hf
  obtain ⟨s,hs,hs',hs''⟩ := hg
  refine ⟨fun t => r t + s t,hr.add hs,fun t ht =>
    (he t ht).trans (add_le_add (hr' t ht) (hs' t ht)),?_⟩
  rw [intervalIntegral.integral_add (hr.intervalIntegrable_of_Icc hb)
    (hs.intervalIntegrable_of_Icc hb)]
  exact add_le_add hr'' hs''

lemma add (hf : Cost b f A) (hg : Cost b g B) (hb : 0 ≤ b) :
    Cost b (fun t => f t + g t) (A+B) :=
  hf.combine hg hb fun _ _ => norm_add_le _ _

lemma sub (hf : Cost b f A) (hg : Cost b g B) (hb : 0 ≤ b) :
    Cost b (fun t => f t - g t) (A+B) :=
  hf.combine hg hb fun _ _ => norm_sub_le _ _

lemma sum {ι : Type*} [Fintype ι] {w : ι → ℝ → E} (hb : 0 ≤ b)
    (h : ∀ i, Cost b (w i) B) :
    Cost b (fun t => ∑ i, w i t) (Fintype.card ι * B) := by
  choose r hr hle hint using h
  refine ⟨fun t => ∑ i, r i t,continuousOn_finsetSum _ fun i _ => hr i,
    fun t ht => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hle i t ht),?_⟩
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hr i).intervalIntegrable_of_Icc hb)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hint i)

lemma change [NormedSpace ℝ E] (h : Cost b f A) (hb : 0 ≤ b)
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt g (f t) t) : ‖g b - g 0‖ ≤ A := by
  obtain ⟨r,hr,hle,hint⟩ := h
  exact (change_le_integral hb hr fun t ht => ⟨_,hd t ht,hle t ht⟩).trans hint

end Cost
end SixSeven.Flight
