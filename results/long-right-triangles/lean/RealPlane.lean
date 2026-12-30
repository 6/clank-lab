import Graham
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Theorem 1.
The two hypotheses here are exactly the Std reduction's Inputs. -/
namespace Graham
open Complex

theorem real_reduction (h : Inputs ℝ) : Claim ℝ := main_of_inputs h

def point (p : Plane ℝ) : ℂ := ⟨p.1,p.2⟩

theorem square_distance (p q : Plane ℝ) : dist (point p) (point q) ^ 2 = sq p q := by
  rw [dist_comm,dist_eq_norm,Complex.sq_norm,normSq_apply]
  rfl

/-- Ordinary congruence, both orientations allowed, including maps omitting colours. -/
theorem euclidean (inputs : Inputs ℝ) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      let d := Real.sqrt (1+h^2)
      0 < h ∧ 0 < d ∧ 1+h > d ∧ 1+d > h ∧ h+d > 1 ∧
      ∀ c : ℂ → Fin 3, ∃ x y z : ℂ, dist x y = 1 ∧ dist x z = h ∧
        dist y z = d ∧ c x = c y ∧ c x = c z := by
  obtain ⟨h₀,hl,hit⟩ := real_reduction inputs
  refine ⟨h₀,hl,fun h hh => ?_⟩
  have hp : 1 < h := hl.trans_lt hh
  have dp := Real.sqrt_pos.mpr (show 0 < 1+h^2 by positivity)
  have ds := Real.sq_sqrt (show 0 ≤ 1+h^2 by positivity)
  refine ⟨by linarith,dp,?_,?_,by linarith,fun c => ?_⟩
  · nlinarith
  · nlinarith
  obtain ⟨x,y,z,a,b,e,f,g⟩ := hit h hh (c ∘ point)
  rw [← square_distance] at a b e
  refine ⟨point x, point y, point z, ?_, ?_, ?_, f, g⟩
  · nlinarith [dist_nonneg (x := point x) (y := point y)]
  · nlinarith [dist_nonneg (x := point x) (y := point z)]
  · nlinarith [dist_nonneg (x := point y) (y := point z)]

/-- In the placement formulation. -/
theorem placements (inputs : Inputs ℝ) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h → ∀ c : ℂ → Fin 3,
      ∃ (x t : ℂ) (k : ℝ), ‖t‖ = 1 ∧ (k = h ∨ k = -h) ∧
        c x = c (x + t) ∧ c x = c (x + I * k * t) := by
  obtain ⟨h₀,hl,hit⟩ := inputs.measurable
  refine ⟨h₀,hl,fun h hh c => ?_⟩
  by_contra no
  have avoid : avoids h (c ∘ point) := by
    intro p u v k hu hk first second
    let t : ℂ := ⟨u,v⟩
    have ht : ‖t‖ = 1 := by
      rw [norm_def,normSq_apply]
      change Real.sqrt (u*u+v*v) = 1
      rw [hu, Real.sqrt_one]
    have eq : point p + I * k * t = point (p.1-k*v,p.2+k*u) := by
      apply Complex.ext <;> simp [point,t]
      ring
    apply no
    exact ⟨point p,t,k,ht,hk,first,by rw [eq]; exact second⟩
  obtain ⟨b,hb,hz⟩ := inputs.transfer h (hl.trans_lt hh) _ avoid
  exact hit h hh b hb hz

/-- Theorem 1 under the two inputs. The same conditional conclusion in Mathlib's
two-coordinate Euclidean space, with ordinary congruence. -/
theorem euclideanSpace (inputs : Inputs ℝ) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      let d := Real.sqrt (1+h^2)
      0 < h ∧ 0 < d ∧ 1+h > d ∧ 1+d > h ∧ h+d > 1 ∧
      ∀ c : EuclideanSpace ℝ (Fin 2) → Fin 3,
        ∃ x y z : EuclideanSpace ℝ (Fin 2), dist x y = 1 ∧ dist x z = h ∧
          dist y z = d ∧ c x = c y ∧ c x = c z := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨h₀, lo, hit⟩ := euclidean inputs
  refine ⟨h₀, lo, fun h hh => ?_⟩
  obtain ⟨a, b, u, v, w, hc⟩ := hit h hh
  refine ⟨a, b, u, v, w, fun c => ?_⟩
  obtain ⟨x, y, z, xy, xz, yz, p, q⟩ := hc (c ∘ e)
  exact ⟨e x, e y, e z, (e.isometry.dist_eq x y).trans xy,
    (e.isometry.dist_eq x z).trans xz, (e.isometry.dist_eq y z).trans yz, p, q⟩

#print axioms euclideanSpace
#print axioms placements
#print axioms euclidean
end Graham
