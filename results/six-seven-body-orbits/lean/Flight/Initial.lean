import Flight.UniformPlan
import Flight.Scattering

/-! # From outgoing states to comparison data -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set
open scoped Classical Topology
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (d : Triple n) (hm : ∀ i, 0 < m i)
    {c C v z : ℝ}

def snapshot (q : Config (Fin n)) (P : Space) (u : Config (Fin n)) : Snapshot d.Exterior :=
  ⟨node d hm q,corrected d hm u (initialU (d.my hm) P - d.y hm u),d.cm hm q⟩

def badEdges (v z : ℝ) (p : Snapshot d.Exterior) : Prop :=
  ¬p.Safe (v^(-delta n)) (v^(beta n z)) (v^(0.04:ℝ))
    (v^(0.42:ℝ)) (speedCut v) (v^(1.02:ℝ))

def amplitude (C : ℝ) := C + 1 + C/(d.my hm).μ

lemma amplitude_pos (hc : 0 < C) : 0 < amplitude d hm C := by
  have := (d.my hm).μ_pos
  unfold amplitude
  positivity

lemma nodes_le {q : Config (Fin n)} {D : ℝ}
    (h : ‖d.cm hm q‖ ≤ C*v) (he : ∀ i, d.Outside i → ‖q i‖ ≤ C*v)
    (hy : ‖d.y hm q‖ ≤ D) (i : Node d) : ‖node d hm q i‖ ≤ C*v + D := by
  by_cases hi : exterior i
  · cases i with
    | inl i => exact (he i i.prop).trans (le_add_of_nonneg_right ((norm_nonneg _).trans hy))
    | inr i => exact False.elim hi
  rw [node_eq _ _ _ _ hi]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add h ((mul_le_of_le_one_left (norm_nonneg _) (arm_le d hm i)).trans hy)

lemma initial_bounds (hα : α = 1) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ q u, Function.Injective q → outgoing hm c C v d (q,u) →
    Down v ‖d.y hm q‖ (-a n-0.0001) ∧ ‖d.y hm q‖ ≤ 1 ∧
    (∀ i, ‖node d hm u i‖ ≤ amplitude d hm C*v) ∧
    (∀ i, ‖node d hm q i‖ ≤ amplitude d hm C*v) := by
  have hμ := (d.my hm).μ_pos
  have hD : 0 ≤ d.upper hm := by unfold Triple.upper; positivity
  have ha : -a n < 0 := by unfold a; split <;> norm_num
  filter_upwards [eventual_base,eventual_projection d hm hα hc hC,
    eventually_power ha (d.upper hm*2),up_const (2*Real.sqrt (d.my hm).μ) (by positivity)]
    with v h hp hs hd q u hf ho
  have hv := h.pos
  have h₁ := (hp _ hf ho).1
  obtain ⟨_,_,_,h₂,_,_,⟨hq,hu,ho'⟩,_,_,h₃⟩ := ho
  simp only [Triple.p,norm_smul,Real.norm_eq_abs,abs_of_pos hμ,s] at h₁ h₂ h₃
  rw [Real.rpow_zero] at hs
  have hy : ‖d.y hm q‖ ≤ 1 := by
    refine ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((d.xy_le hm q).trans (mul_le_mul_of_nonneg_left h₂ hD))).trans ?_
    rwa [←mul_assoc]
  have hy' : ‖d.y hm u‖ ≤ C/(d.my hm).μ*v := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hμ).mpr h₃
  refine ⟨?_,hy,fun i => (nodes_le d hm hu (fun i hi => (ho' i hi).2) hy' i).trans ?_,
    fun i => (nodes_le d hm hq (fun i hi => (ho' i hi).1) hy i).trans ?_⟩
  · exact (h.dd (h.down (-a n)) hd (by positivity)).trans ((div_le_iff₀' (by positivity)).mpr h₁)
  · unfold amplitude; linarith
  · unfold amplitude; linarith [h.large,show 0 ≤ C/(d.my hm).μ*v by positivity]

lemma speed_bin {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ v in atTop, ∀ z u, b*v^z ≤ ‖d.p hm u‖ → ‖d.p hm u‖ ≤ B*v^z →
      Down v ‖d.y hm u‖ (z-0.0001) ∧ Up v ‖d.y hm u‖ (z+0.0001) := by
  have hμ := (d.my hm).μ_pos
  filter_upwards [eventual_base,down_const (b/(d.my hm).μ) (by positivity),
    up_const (B/(d.my hm).μ) (by positivity)] with v h hl hu z u h₁ h₂
  rw [Triple.p,norm_smul,Real.norm_eq_abs,abs_of_pos hμ] at h₁ h₂
  have hL := h.dm (h.down z) hl
  have hU := h.um (h.up z) hu
  rw [←mul_div_assoc,mul_comm (v^z),← sub_eq_add_neg] at hL
  rw [←mul_div_assoc,mul_comm (v^z)] at hU
  exact ⟨le_trans hL ((div_le_iff₀' hμ).mpr h₁),norm_nonneg _,
    ((le_div_iff₀' hμ).mpr h₂).trans hU.2⟩

end SixSeven.Flight
