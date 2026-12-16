import BallFrame
import ArcRate
import Gauge

/- The radial series is an invertible frame.
   Its equation along arcs holds up to both ends of the time interval. -/
namespace Marin.Paths
open Rigidity Set Metric
open Explicit (Ix Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 450000
local notation "A₀" => PowerSeries ℂ
local notation "cf" => PowerSeries.coeff ℂ

variable (r : Root) (m : ℂ)

def ballSeries (c x : V) : Mat A₀ :=
  Matrix.of fun i j => PowerSeries.mk fun n => ballCoeff r m c n x i j

lemma ball_component (c x : V) (n : ℕ) :
    component n (ballSeries r m c x) = ballCoeff r m c n x := by
  ext i j
  simp only [ballSeries,component,Matrix.of_apply,PowerSeries.coeff_mk]

theorem ball_unit (c x : V) : IsUnit (ballSeries r m c x) := by
  apply unit_of_red
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,ballSeries,Matrix.of_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,ballCoeff]

theorem ball_center (c : V) : ballSeries r m c c = 1 := by
  ext i j n
  simp only [ballSeries,Matrix.of_apply,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [ballCoeff,Matrix.one_apply,apply_ite]
  | succ n => simp [ballCoeff_center,Matrix.one_apply,apply_ite]

variable {r} {c : V} {ρ : ℝ} {x y : X} {p : Path x y} {L : Mirror → ℝ → ℂ}

theorem ball_arc_at (reg : ∀ z ∈ ball c ρ, Regular z) (h : Arc r p L)
    (t : I) (inside : (p t).val ∈ ball c ρ) (n : ℕ) (i j : Ix) :
    HasDerivWithinAt (fun s => cf n (ballSeries r m c (p.extend s).val i j))
      (cf n ((hTimes (rate (residues m) L t) * ballSeries r m c (p t).val) i j))
      (Icc 0 1) (t:ℝ) := by
  cases n with
  | zero =>
    simp only [component_base,ballSeries,Matrix.of_apply,PowerSeries.coeff_mk,ballCoeff]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  | succ n =>
    obtain ⟨v,d,hv⟩ := arc_pullback r m h t
    have e : (p t).val = (p.extend (t:ℝ)).val := by rw [p.extend_extends t.property]
    have a := (ballCoeff_step r m reg n i j).2 _ inside
    rw [component_step,ball_component,← hv]
    simp only [ballSeries,Matrix.of_apply,PowerSeries.coeff_mk]
    simpa only [Function.comp_def,frameForm_apply] using a.comp_hasDerivWithinAt_of_eq (t:ℝ) d e

theorem ball_arc (reg : ∀ z ∈ ball c ρ, Regular z) (h : Arc r p L)
    (inside : ∀ t, (p t).val ∈ ball c ρ) (t : I) (n : ℕ) (i j : Ix) :
    HasDerivWithinAt (fun s => cf n (ballSeries r m c (p.extend s).val i j))
      (cf n ((hTimes (rate (residues m) L t) * ballSeries r m c (p t).val) i j))
      (Icc 0 1) (t:ℝ) :=
  ball_arc_at m reg h t (inside t) n i j

#print axioms ball_unit
#print axioms ball_center
#print axioms ball_arc
end
end Marin.Paths
