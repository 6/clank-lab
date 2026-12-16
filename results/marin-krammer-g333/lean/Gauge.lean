import OpenFlow
import SeriesODE

/- Restrict a regular frame to the half-turn,
   close with the reflection, then allow arbitrary downstairs access. -/
namespace Marin.Paths
open Rigidity Set
open Explicit (Mat)
noncomputable section
set_option maxHeartbeats 1500000
local notation "A₀" => PowerSeries ℂ
local notation "P" => permutation A₀ 0

variable {r : Root} {m : ℂ}

/-- The regular gauge equation along z = exp(πit). Its two endpoints
    are related by the reflection. No transport appears in the input. -/
def RegularGauge (r : Root) (m : ℂ) : Prop :=
  ∃ U : ℝ → Mat A₀, (PowerSeries.constantCoeff ℂ).mapMatrix (U 0) = 1 ∧
    P * U 1 = U 0 * P ∧ ∀ t ∈ Icc (0:ℝ) 1,
      DAt U (hTimes (rate (residues m) (halfVelocity r) t) * U t -
        U t * hTimes (residueS m)) t

lemma constant_closed (m : ℂ) :
    P * flow (fun _ => residueS m) 1 = localS m := by
  have lift : P = (PowerSeries.C ℂ).mapMatrix (permutation ℂ 0) := by
    apply Matrix.ext; intro i j
    simp only [permutation,e,Pi.single_apply,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    split <;> simp
  ext i j n
  rw [lift]
  simp only [localS,Matrix.of_apply,PowerSeries.coeff_mk,Matrix.mul_apply,map_sum,
    RingHom.mapMatrix_apply,Matrix.map_apply,PowerSeries.coeff_C_mul,coeff_flow,
    constant_terms,powers,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_one,one_pow,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma mapped_conjugate {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x y : A) (W : Aˣ)
    (e : x = W.val * y * (W⁻¹).val) : ∃ V : Bˣ, f x = V.val * f y * (V⁻¹).val := by
  refine ⟨Units.map f.toMonoidHom W,?_⟩
  rw [e,map_mul,map_mul]
  rfl

lemma unit_of_red {F n : Type} [Fintype n] [DecidableEq n] [CommRing F]
    (V : Matrix n n (PowerSeries F)) (red : (PowerSeries.constantCoeff F).mapMatrix V = 1) :
    IsUnit V := by
  rw [Matrix.isUnit_iff_isUnit_det,PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det,red,Matrix.det_one]
  exact isUnit_one

lemma twist_link (U : ℝ → Mat A₀)
    (ode : ∀ t ∈ Icc (0:ℝ) 1, DAt U (hTimes (rate (residues m) (halfVelocity r) t) * U t -
        U t * hTimes (residueS m)) t) :
    halfFlow r m * U 0 = U 1 * flow (fun _ => residueS m) 1 :=
  gauge_flow (A := rate (residues m) (halfVelocity r)) (B := fun _ => residueS m) (U := U)
    (continuous_rate r _ (half_arc r)) (fun _ _ => continuous_const) ode

theorem gauge_half (h : RegularGauge r m) : HalfConjugate r m := by
  obtain ⟨U,red,twist,ode⟩ := h
  have link := twist_link U ode
  have unit := unit_of_red _ red
  obtain ⟨W,hw⟩ := unit
  have eq : P * halfFlow r m = W.val * localS m * (W⁻¹).val := by
    apply W.mul_left_inj.mp
    rw [mul_assoc _ (W⁻¹).val W.val,Units.inv_mul,mul_one,hw,mul_assoc,link,← mul_assoc,
      twist,mul_assoc,constant_closed]
  exact mapped_conjugate series.mapMatrix _ _ W eq

theorem gauge_local (h : Independent r m) (g : RegularGauge r m) :
    local23 (canonical h) m := by
  intro a p hp
  obtain ⟨rfl,ha⟩ := hp
  obtain ⟨x,hx⟩ := conjugacy ha
  obtain ⟨V,hV⟩ := gauge_half g
  let R := transport (canonical h)
  let F : B r →* Mat (LaurentSeries ℂ) := series.mapMatrix.toMonoidHom.comp R
  have e : F (generator r 0) = V.val * series.mapMatrix (localS m) * (V⁻¹).val := by
    change series.mapMatrix (transport (canonical h) _) = _
    rw [generator,transport_spec,Flat.value,closing,closing,one_mul,canonical_half,hV]
  let W : (Mat (LaurentSeries ℂ))ˣ := ⟨F x⁻¹,F x,by rw [← map_mul,inv_mul_cancel,map_one],
    by rw [← map_mul,mul_inv_cancel,map_one]⟩
  refine ⟨W*V,?_⟩
  rw [J_zero,at_zero]
  change F a = F x⁻¹ * V.val * series.mapMatrix (localS m) * ((V⁻¹).val * F x)
  rw [mul_assoc (F x⁻¹),← mul_assoc _ (V⁻¹).val, mul_assoc (F x⁻¹),← e,← hx,
    ← map_mul,← map_mul]
  simp [mul_assoc]

theorem via_gauge (mark : Marked cubic) (hm : ∀ z : ℚ, m ≠ z)
    (h : Independent cubic m) (g : RegularGauge cubic m) :
    Function.Injective (fun b => series.mapMatrix (transport (canonical h) b)) :=
  via_recursion mark hm h (gauge_half g)

#print axioms gauge_half
#print axioms gauge_local
#print axioms via_gauge
end
end Marin.Paths
