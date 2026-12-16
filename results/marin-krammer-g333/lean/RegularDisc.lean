import RayFlip
import Instance

/- Assemble the formal series and remove the
   gauge hypothesis from the application. -/
namespace Marin.Paths
noncomputable section
open Rigidity
open Explicit (Mat)
set_option maxHeartbeats 1200000

local notation "A₀" => PowerSeries ℂ
local notation "c" => PowerSeries.coeff ℂ
variable (r : Root) (m : ℂ)

def discSeries (t : ℝ) : Mat A₀ :=
  Matrix.of fun i j => PowerSeries.mk fun n => averageCoeff r m n t i j

lemma disc_component (n t) : component n (discSeries r m t) = averageCoeff r m n t := by
  ext i j
  simp only [discSeries,component,Matrix.of_apply,PowerSeries.coeff_mk]

lemma disc_twist : permutation A₀ 0 * discSeries r m 1 =
    discSeries r m 0 * permutation A₀ 0 := by
  have e : permutation A₀ 0 = (PowerSeries.C ℂ).mapMatrix (permutation ℂ 0) := by
    apply Matrix.ext; intro i j
    simp only [permutation,e,Pi.single_apply,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    split <;> simp
  rw [e]
  ext i j n
  simp only [Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_C,discSeries,Matrix.of_apply,PowerSeries.coeff_mk]
  exact congrArg (fun M => M i j) (average_twist r m n)

lemma right_step (A V n i j) :
    c (n+1) ((V * hTimes A) i j) = (component n V * A) i j := by
  simp only [hTimes,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
    PowerSeries.coeff_succ_X_mul]
  simp only [Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply,
    Matrix.map_apply,PowerSeries.coeff_mul_C,component,Matrix.of_apply]

theorem disc_ode (t : ℝ) : DAt (discSeries r m)
    (hTimes (rate (residues m) (halfVelocity r) t) * discSeries r m t -
      discSeries r m t * hTimes (residueS m)) t := by
  intro n i j
  rw [Matrix.sub_apply,map_sub]
  cases n with
  | zero =>
    rw [component_base]
    have right (V A) : c 0 ((V * hTimes A) i j) = 0 := by
      simp [hTimes,Matrix.mul_smul,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [right,sub_zero]
    simp only [discSeries,Matrix.of_apply,PowerSeries.coeff_mk,average_base]
    exact hasDerivAt_const _ _
  | succ n =>
    rw [component_step,right_step,disc_component]
    simp only [discSeries,Matrix.of_apply,PowerSeries.coeff_mk]
    exact average_deriv r m n t i j

theorem regular_disc : RegularGauge r m := by
  refine ⟨discSeries r m,?_,disc_twist r m,fun t _ => disc_ode r m t⟩
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,discSeries,Matrix.of_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,average_base]

theorem half_conjugate : HalfConjugate r m := gauge_half (regular_disc r m)

theorem via_disc {a b : FundamentalGroup UConf fourBase}
    (mark : BMR a b) {m : ℂ} (hm : ∀ z : ℚ, m ≠ z)
    (h : Independent cubic m) :
    Function.Injective (fun x => series.mapMatrix (transport (canonical h) x)) :=
  via_circle mark hm h (regular_disc cubic m)

#print axioms disc_ode
#print axioms regular_disc
#print axioms half_conjugate
#print axioms via_disc
end
end Marin.Paths
