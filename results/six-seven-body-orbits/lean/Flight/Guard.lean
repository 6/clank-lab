import Flight.Balance

/-! # Three bounds on the displacement of an edge -/

noncomputable section
namespace SixSeven.Flight.Network
open NBody Set
open scoped Classical
variable {ι : Type} [Setting] [Fintype ι] {p : Network ι}
  {b K O F H D W Z A R T P : ℝ} {i j : ι ⊕ Bool}

omit [Setting] in
lemma scale_le {a c J Z : ℝ} (hj : 0 < J) (hz : 0 < Z) (h : a ≤ c*Z) :
    a*(J/Z) ≤ c*J := by
  rw [←mul_div_assoc,div_le_iff₀ hz]
  nlinarith only [mul_le_mul_of_nonneg_right h hj.le]

namespace Control
variable (c : p.Control b K O F H D W Z A R) (m : Margin K O F H D W Z A R T P)
  (hl : link i j) (hb : b ∈ Icc 0 T)
  (h₁ : p.start.Separated Z i j) (h₂ : p.start.Separated Z j i)
include c m hl hb

omit m in
lemma origin : ‖p.start.L i j‖ ≤ R ∧ ‖p.start.V i j‖ ≤ R :=
  c.cap 0 (left_mem_Icc.mpr hb.1) i j hl

lemma near_budget (hL : ‖p.start.L i j‖ ≤ 2)
    (hi : ∀ k, link i k → F < p.start.J i k) (hj : ∀ k, link j k → F < p.start.J j k) :
    EdgeBudget (diff p.x i j) b (p.start.J i j) (turnFactor*R) P := by
  have hp := c.positive m hl
  have hv := (c.origin hl hb).2
  have hs (t) (ht : t ∈ Icc 0 b) :
      ‖p.start.L i j + t • p.start.V i j‖ ≤ 2 * ‖diff p.x i j t‖ := by
    have h := c.motion.restrict ht.2
    have hu := h.line (i := i) (j := j) ht.1 (R := 2*(A*(1/F))) fun r hr =>
      sub_change (c.all_change m ⟨hr.1,hr.2.trans ht.2⟩ hi)
        (c.all_change m ⟨hr.1,hr.2.trans ht.2⟩ hj)
    have he := h.correction ht.1 (c.tail t ht i j hl)
    apply nearby_line hL hp ht.1 (R := 2*(A*(1/F))) (A := 2*(p.start.J i j/Z))
    · rw [mul_one_div,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ m.target]
      change 10*(2*A) ≤ p.start.J i j * F
      nlinarith [m.near, mul_le_mul_of_nonneg_right (hi j hl).le m.target.le]
    · have h' := scale_le hp m.product (a := 20*R) (c := 1) (by simpa using m.shear)
      change _ ≤ p.start.J i j
      nlinarith only [h',mul_le_mul_of_nonneg_right hv (div_nonneg hp.le m.product.le)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (diff p.z i j t) _).trans (add_le_add hu he)
  constructor
  · have h := (line_min (p.start.L i j) (p.start.V i j) b).trans
      (mul_le_mul (hv.trans (le_refl _)) (hs b (right_mem_Icc.mpr hb.1)) (norm_nonneg _)
        (zero_le_one.trans m.large))
    have ha := mul_le_mul_of_nonneg_right m.turn (zero_le_one.trans m.large)
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg (diff p.x i j b))])
  exact (line_budget hb.1 hp (by norm_num) (c.motion.dx i j) hs).trans
    (div_le_div_of_nonneg_right (by norm_num; exact m.nearK) hp.le)

include h₁ h₂

omit hb in
lemma change {t} (ht : t ∈ Icc 0 b) :
    ‖diff p.u i j t - p.start.V i j‖ ≤
      2 * (K / p.start.J i j + A*(p.start.J i j/Z)) := by
  have h := c.motion.restrict ht.2
  have e := h.speed ht.1 hl.symm (c.costs t ht) (c.rest_cost m hl.symm ht h₂)
  rw [p.start.flip j i] at e
  exact sub_change (h.speed ht.1 hl (c.costs t ht) (c.rest_cost m hl ht h₁)) e

lemma motion_bound {t} (ht : t ∈ Icc 0 b) :
    2*‖diff p.u i j t - p.start.V i j‖ ≤ 4*K / p.start.J i j + ‖p.start.V i j‖/2 := by
  have hj := c.positive m hl
  have hu : p.start.J i j ≤ R * ‖p.start.V i j‖ :=
    (area_le _ _).trans (mul_le_mul_of_nonneg_right (c.origin hl hb).1 (norm_nonneg _))
  have he : 8*A*(p.start.J i j/Z) ≤ ‖p.start.V i j‖ := by
    rw [←mul_div_assoc,div_le_iff₀ m.product]
    nlinarith only [mul_le_mul_of_nonneg_left hu (c.nonneg m),
      mul_le_mul_of_nonneg_right m.impulse (norm_nonneg (p.start.V i j))]
  rw [mul_div_assoc]
  linarith only [c.change m hl h₁ h₂ ht,he]

lemma far_budget (ho : ordinaryEdge i j) (hj : p.start.J i j ≤ H) (hv : ‖p.start.V i j‖ ≤ W) :
    EdgeBudget (diff p.x i j) b (p.start.J i j) (turnFactor*R) P := by
  have hp := c.positive m hl
  have hw := c.safe.ordinary i j hl ho
  have hW := zero_le_one.trans m.speed
  have hK : 4*K / p.start.J i j ≤ W/2 := by
    rw [div_le_iff₀ hp]
    nlinarith [m.fast,mul_le_mul_of_nonneg_left hw.le hW]
  apply distant_budget hb (c.motion.dx i j) hp (m.slow.trans m.size) (hj.trans m.size) m.farK
    (by nlinarith [m.turn,m.large]) (c.safe.slow i j hl ho hj hv).le
  intro t ht
  have h := change_le_const ht.1 (f := diff p.x i j) (C := 2*W) (by
    intro r hr
    have ht' : r ∈ Icc 0 b := ⟨hr.1,hr.2.trans ht.2⟩
    refine ⟨diff p.u i j r, ((c.motion.position r ht' i).fun_sub
      (c.motion.position r ht' j)).congr_deriv (by
        rw [c.fixed r ht' i ho.1,c.fixed r ht' j ho.2,sub_zero,sub_zero]; rfl),?_⟩
    linarith [c.motion_bound m hl hb h₁ h₂ ht',norm_sub_norm_le (diff p.u i j r) (p.start.V i j)])
  change 2*‖diff p.x i j t - diff p.x i j 0‖ ≤ D
  nlinarith only [h,m.drift,mul_le_mul_of_nonneg_right (ht.2.trans hb.2) hW]

lemma normal_budget (ha : H ≤ p.start.J i j ∨ O < p.start.J i j ∧ W ≤ ‖p.start.V i j‖) :
    EdgeBudget (diff p.x i j) b (p.start.J i j) (turnFactor*R) P := by
  have hj := c.positive m hl
  have hv := (c.origin hl hb).2
  apply turn_budget hb (c.motion.dx i j) hj (max_le m.large hv) m.turnK m.shortK (c.motion.dz i j)
  · intro t ht
    apply (c.motion_bound m hl hb h₁ h₂ ht).trans
    have hK : 4*K / p.start.J i j ≤ max 1 ‖p.start.V i j‖ / 2 := by
      rw [div_le_iff₀ hj]
      rcases ha with h|⟨h,h'⟩
      · nlinarith [m.rate, mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ‖p.start.V i j‖) hj.le]
      nlinarith only [m.fast, mul_le_mul h.le (h'.trans (le_max_right (1:ℝ) _))
        (zero_le_one.trans m.speed) hj.le]
    linarith [le_max_right (1:ℝ) ‖p.start.V i j‖]
  · intro hv'
    exact m.slow.trans (ha.resolve_right (fun h => hv'.not_ge (m.speed.trans h.2)))
  · intro t ht
    have h := (c.motion.restrict ht.2).correction ht.1 (c.tail t ht i j hl)
    have h' := scale_le hj m.product (a := 2*turnFactor*R) (c := 1) (by simpa using m.shift)
    change _ ≤ p.start.J i j
    nlinarith only [h',mul_le_mul (mul_le_mul_of_nonneg_left hv turn_pos.le) h
      (norm_nonneg _) (mul_nonneg turn_pos.le (zero_le_one.trans m.large))]
  intro t ht a e
  have hh := c.rest_cost m hl.symm ht h₂
  rw [p.start.flip j i] at hh
  have hd := ((c.motion.restrict ht.2).turn hl).torque ht.1 (zero_le_one.trans m.large)
    (fun r hr => (c.cap r ⟨hr.1,hr.2.trans ht.2⟩ i j hl).1)
    (fun r hr => (c.cap r ⟨hr.1,hr.2.trans ht.2⟩ i j hl).2)
    ((c.rest_cost m hl ht h₁).sub hh ht.1) (c.tail t ht i j hl) a e
  refine (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2*Setting.d by positivity)).trans ?_
  have he := scale_le hj m.product (a := 2*Setting.d*(4*R*A + 4*R))
    (c := 1) (by simpa using m.torque)
  change _ ≤ p.start.J i j
  nlinarith only [he]

omit h₁ h₂ in
theorem improve : EdgeBudget (diff p.x i j) b (p.start.J i j) (turnFactor*R) P := by
  rcases c.safe.dichotomy hl c.center m.target with ⟨h₁,h₂⟩|⟨-,hL,hi,hj⟩
  · by_cases hj : H ≤ p.start.J i j
    · exact c.normal_budget m hl hb h₁ h₂ (.inl hj)
    have ho : ordinaryEdge i j := by
      by_contra he
      exact hj (m.broad.trans (c.safe.target i j hl he).le)
    rcases le_total ‖p.start.V i j‖ W with hv|hv
    · exact c.far_budget m hl hb h₁ h₂ ho (not_le.mp hj).le hv
    exact c.normal_budget m hl hb h₁ h₂ (.inr ⟨c.safe.ordinary i j hl ho,hv⟩)
  exact c.near_budget m hl hb hL hi hj

end Control
end SixSeven.Flight.Network
