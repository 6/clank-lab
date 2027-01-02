import Flight.PairCost
import Common.SingleO

/-! # Eliminating the common momentum at a shared exterior particle -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    {m : ι → ℝ} {k t : ℕ} {B W U P R S θ φ : ℝ}
local notation "d" => Setting.d

omit [DecidableEq ι] in
lemma edge_of_frame {z : FullPhase ι} (h : Frame m B W z)
    (hx : ‖z.1 j-z.1 i‖ ≤ U)
    (hw : ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 →
      |wedge (z.1 j-z.1 i) (z.2 j-z.2 i) a b| ≤ R) :
    z ∈ mergedEdge m i j B W U (2*W) R := by
  refine ⟨⟨h.x,h.p,fun a b => ?_,h.cap,hx⟩,?_,hw⟩
  · simpa only [totalSpin,Relative.spin_minor] using h.spin _ _ (unit_axis a) (unit_axis b)
  · have hu := (le_max_right _ _).trans (show max ‖z.1‖ ‖z.2‖ ≤ W from h.cap)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans hu)
      ((norm_le_pi_norm _ _).trans hu))

lemma wedge_sum (x u p a b : Space) (θ : ℝ) :
    wedge x (u + θ • p) a b = wedge x u a b + θ * wedge x p a b := by
  simp only [wedge,inner_add_left,real_inner_smul_left]
  ring

omit [Setting] in
lemma between {x y : ℝ} (hs : θ*φ < 0) (hr : R ≤ S)
    (h₁ : |x + θ*y| ≤ R) (h₂ : |x + φ*y| ≤ S) : |x| ≤ S := by
  have ha : θ*y ≤ 0 ∧ 0 ≤ φ*y ∨ φ*y ≤ 0 ∧ 0 ≤ θ*y := by
    have hh : θ*y*(φ*y) ≤ 0 := by
      rw [show θ*y*(φ*y) = θ*φ*y^2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg _)
    exact mul_nonpos_iff.mp hh |>.symm.imp_right And.symm
  rw [abs_le] at h₁ h₂ ⊢
  rcases ha with h|h <;> constructor <;> linarith

omit [Setting] in
lemma exterior_cost (ht : 1 ≤ t) (hu : 1/2 ≤ U) (hp : 0 < P) (hr : 0 < R) :
    (min 1 (R/U/P))^t * U ≤ 2^(t-1)*R^t/P^t := by
  have hu' : 0 < U := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (min_le_right ..) t) hu'.le)
  rw [div_pow,div_pow,show U^t = U^(t-1)*U by rw [←pow_succ,Nat.sub_add_cancel ht]]
  have hh : 1 ≤ (2:ℝ)^(t-1)*U^(t-1) := by
    rw [←mul_pow]
    exact one_le_pow₀ (by linarith)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ R^t by positivity)]

def double (m : ι → ℝ) (i j : ι) (B W P θ φ U R S : ℝ) :=
  {a : FullPhase ι × Space | Frame m B W a.1 ∧ shot i j θ P W U R a ∧ shot i j φ P W U S a}

theorem exterior_bound (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = k+2)
    (hk : k+1 ≤ d) (ht : 1 ≤ t) (ht' : t ≤ d-1) (hij : i ≠ j)
    (hb : 0 < B) (hθ : θ*φ < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W P U R S : ℝ, 0 < W → 0 < P → 1/2 ≤ U → 0 < R → R ≤ S →
      volume (double m i j B W P θ φ U R S) ≤
        ENNReal.ofReal (C * P^d * W^((k+1)*k+1) * S^k * R^t / P^t) := by
  obtain ⟨C,hC,h⟩ := single_O hm hc hk hij hb
  have hf := fee_nn θ
  have hn : θ ≠ 0 := by intro he; rw [he,zero_mul] at hθ; exact lt_irrefl _ hθ
  refine ⟨fee θ*C*2*2^(t-1),by positivity,fun W P U R S hw hp hu hr hrs => ?_⟩
  have hs := hr.trans_le hrs
  have hu' : 0 < U := by linarith
  have ha := h W U (2*W) S hw hu' (by positivity) hs
  refine (charge (i := i) (j := j) ht' (by omega) hu' hp hr hn ha ?_).trans ?_
  · rintro a ⟨hfr,h₁,h₂⟩
    refine ⟨edge_of_frame hfr h₁.2.1 ?_,h₁.1⟩
    intro x y hx hy
    have h₃ := h₁.1.2.2 x y hx hy
    have h₄ := h₂.1.2.2 x y hx hy
    rw [wedge_sum] at h₃ h₄
    exact between hθ hrs h₃ h₄
  apply ENNReal.ofReal_le_ofReal
  let A := fee θ*P^d*C*W^((k+1)*k)*(2*W)*S^k
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * ((min 1 (R/U/P))^t*U) * (min 1 S)^(d-(k+1)) := by unfold A; ring
    _ ≤ A * (2^(t-1)*R^t/P^t) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (exterior_cost ht hu hp hr) hA)
        (pow_le_one₀ (by positivity) (min_le_left ..)) (by positivity) (by positivity)
    _ = _ := by unfold A; rw [pow_succ]; ring

end SixSeven.Flight.Twin
