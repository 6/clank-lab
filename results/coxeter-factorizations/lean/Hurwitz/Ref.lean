import Hurwitz.Trans

/-! The lift asymptotic to `z^(1/h) v`, and the labels of a line. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- `f` near `v` as a homeomorphism. -/
noncomputable def loc : OpenPartialHomeomorph V (Fin S.n → ℂ) := (S.exists_homeo S.reg).choose

lemma loc_mem : S.v ∈ S.loc.source := (S.exists_homeo S.reg).choose_spec.1
lemma loc_coe : ⇑S.loc = S.f := (S.exists_homeo S.reg).choose_spec.2

/-- The point of the line, scaled back to a neighbourhood of `b`. -/
noncomputable def near (u : (Fin S.n → ℂ) × ℂ) : Fin S.n → ℂ := fun i =>
  S.b i + powb (-(1 / S.h : ℝ) : ℝ) u.2 ^ S.d i * u.1 i

/-- The lift asymptotic to `z^(1/h) v`. -/
noncomputable def Lam (u : (Fin S.n → ℂ) × ℂ) : V :=
  powb (1 / S.h : ℝ) u.2 • S.loc.symm (S.near u)

lemma pt_eq (a : Fin S.n → ℂ) {z : ℂ} (hz : z ≠ 0) (i : Fin S.n) :
    S.pt a z i = powb (1 / S.h : ℝ) z ^ S.d i * S.near (a, z) i := by
  have h1 : powb (1 / S.h : ℝ) z ^ S.d i * powb (-(1 / S.h : ℝ) : ℝ) z ^ S.d i = 1 := by
    rw [← mul_pow, ofReal_neg, mul_comm, powb_neg_mul, one_pow]
  have h2 : powb (1 / S.h : ℝ) z ^ S.d i * S.b i = z * S.b i := by
    by_cases hd : S.d i = S.h
    · have : (S.d i : ℂ) * ((1 / S.h : ℝ) : ℂ) = 1 := by
        rw [hd]; push_cast; rw [mul_one_div, div_self]; exact_mod_cast S.hpos.ne'
      rw [powb_pow, this, one_mul, exp_logb hz]
    · rw [S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]; simp
  simp only [near, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, h2, ← mul_assoc, h1, one_mul, add_comm]

/-- Uniform validity of the asymptotic lift. -/
lemma exists_radius (ρ : ℝ) : ∃ R, 0 < R ∧ ∀ (a : Fin S.n → ℂ) (z : ℂ), ‖a‖ ≤ ρ → R < ‖z‖ →
    S.near (a, z) ∈ S.loc.target ∧ S.Reg (S.near (a, z)) := by
  have hopen : IsOpen (S.loc.target ∩ {p | S.Reg p}) := S.loc.open_target.inter S.isOpen_reg
  have hb : S.b ∈ S.loc.target ∩ {p | S.Reg p} := by
    refine ⟨?_, S.reg⟩
    have := S.loc.map_source S.loc_mem
    rwa [S.loc_coe] at this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hb
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hs : (0 : ℝ) < 1 / S.h := by positivity
  have hlim : Tendsto (fun t : ℝ => t ^ (-(1 / S.h : ℝ)) * (|ρ| + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hs).mul_const (|ρ| + 1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨max T 1, by positivity, fun a z ha hz => ?_⟩
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := hT ‖z‖ ((le_max_left _ _).trans hz.le)
  refine hball ?_
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) h1
  have h2 : (S.near (a, z) - S.b) i = powb (-(1 / S.h : ℝ) : ℝ) z ^ S.d i * a i := by
    simp [near]
  rw [h2, norm_mul, norm_pow, norm_powb _ hz0]
  have h3 : ‖z‖ ^ (-(1 / S.h : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith)
  have h4 : (‖z‖ ^ (-(1 / S.h : ℝ))) ^ S.d i ≤ ‖z‖ ^ (-(1 / S.h : ℝ)) :=
    pow_le_of_le_one (by positivity) h3 (by have := S.two_le i; omega)
  have h5 : ‖a i‖ ≤ |ρ| + 1 := by
    have := norm_le_pi_norm a i; have := le_abs_self ρ; linarith
  gcongr

lemma reg_pt {a : Fin S.n → ℂ} {z : ℂ} (hz : z ≠ 0) (h : S.Reg (S.near (a, z))) :
    S.Reg (S.pt a z) := by
  have h1 : S.pt a z = fun i => powb (1 / S.h : ℝ) z ^ S.d i * S.near (a, z) i :=
    funext (S.pt_eq a hz)
  unfold Reg
  rw [h1, S.wt]
  exact mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) h

lemma f_Lam {a : Fin S.n → ℂ} {z : ℂ} (hz : z ≠ 0) (h : S.near (a, z) ∈ S.loc.target) :
    S.f (S.Lam (a, z)) = S.pt a z := by
  funext i
  rw [Lam, S.hom, S.pt_eq a hz, ← S.loc_coe, S.loc.right_inv h]

/-- The region where the asymptotic lift is used. -/
def slit : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 0}

lemma powb_continuousAt (s : ℂ) {z : ℂ} (hz : z ∈ slit) : ContinuousAt (powb s) z :=
  (powb_hasDerivAt s hz).continuousAt

lemma Lam_continuousAt {a : Fin S.n → ℂ} {z : ℂ} (hz : z ∈ slit)
    (h : S.near (a, z) ∈ S.loc.target) : ContinuousAt S.Lam (a, z) := by
  have h1 : ∀ s : ℂ, ContinuousAt (fun u : (Fin S.n → ℂ) × ℂ => powb s u.2) (a, z) := fun s =>
    ContinuousAt.comp (f := fun u : (Fin S.n → ℂ) × ℂ => u.2) (g := powb s)
      (powb_continuousAt s hz) continuousAt_snd
  refine (h1 _).smul ?_
  have h2 : ContinuousAt S.near (a, z) := by
    refine continuousAt_pi.2 fun i => continuousAt_const.add (((h1 _).pow _).mul ?_)
    exact ((continuous_apply i).comp continuous_fst).continuousAt
  exact ContinuousAt.comp (g := S.loc.symm) (S.loc.continuousAt_symm h) h2

/-- A lift asymptotic to `z^(1/h) v` along the imaginary axis is the asymptotic lift. -/
lemma eq_Lam {a : Fin S.n → ℂ} {F : ℂ → V}
    (hF : ∀ᶠ t : ℝ in atTop, S.f (F (t * I)) = S.pt a (t * I))
    (hlim : Tendsto (fun t : ℝ => powb (-(1 / S.h : ℝ) : ℝ) (t * I) • F (t * I)) atTop (𝓝 S.v)) :
    ∀ᶠ t : ℝ in atTop, F (t * I) = S.Lam (a, t * I) := by
  filter_upwards [hF, hlim.eventually (S.loc.open_source.mem_nhds S.loc_mem),
    eventually_gt_atTop 0] with t h1 h2 h3
  have ht : (t : ℂ) * I ≠ 0 := by simp [h3.ne']
  have h4 : powb (1 / S.h : ℝ) (t * I) * powb (-(1 / S.h : ℝ) : ℝ) (t * I) = 1 := by
    rw [mul_comm, ofReal_neg, powb_neg_mul]
  have h5 : S.near (a, t * I) = S.loc (powb (-(1 / S.h : ℝ) : ℝ) (t * I) • F (t * I)) := by
    rw [S.loc_coe]
    funext i
    rw [S.hom, h1, S.pt_eq a ht, ← mul_assoc, ← mul_pow, mul_comm (powb _ _), h4, one_pow, one_mul]
  rw [Lam, h5, S.loc.left_inv h2, smul_smul, h4, one_smul]

/-- `g` is the label of the vertical line through `x`, between the heights `Y` and `-Y`. -/
def Lab (a : Fin S.n → ℂ) (Y x : ℝ) (g : V ≃ₗᵢ[ℂ] V) : Prop :=
  S.Lam (a, x - Y * I) = g (S.tr (S.Lam (a, x + Y * I)) (S.pt a (x - Y * I)))

end Inv

end CaseFree
