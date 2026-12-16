import FrameLift

/- On a closed subinterval, align the two solutions
   at the left endpoint by a constant right factor. No regularity of the
   path outside the unit interval is needed. -/
namespace Marin.Paths
open Set Rigidity
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 800000
local notation "M₀" => Mat (PowerSeries ℂ)

theorem lift_flow {r : Root} (m : ℂ) {x y : X} {p : Path x y} {L} (h : Arc r p L)
    (P : M₀) : FrameLift r m p (fun t => flow (rate (residues m) L) t * P) := by
  intro B a b ab _ inside
  let A := rate (residues m) L
  let F := fun t => ballSeries r m B.c (p t).val
  let W := fun s => ballSeries r m B.c (p.extend s).val
  have point (t : I) : W t = F t := by
    dsimp only [W,F]
    rw [p.extend_extends t.property]
  have unit := unit_of_red _ (reduction_flow A a)
  obtain ⟨C,inv,undo⟩ : ∃ C : M₀, flow A a * C = 1 ∧ C * flow A a = 1 :=
    ⟨_,unit.unit.val_inv,unit.unit.inv_val⟩
  have eq : flow A b * (C * F a) = F b := by
    rw [← point b]
    apply segment_unique (a := (a:ℝ)) (A := A) (U := fun s => flow A s * (C * F a)) ab
    · intro t _
      simpa only [mul_zero,add_zero,mul_assoc,A] using
        (DAt.flow (continuous_rate r (residues m) h) t).mul (DAt.const (C * F a) t)
    · intro t ht n i j
      have sub := Icc_subset_Icc a.property.1 b.property.2
      let s : I := ⟨t,sub ht⟩
      rw [point s]
      exact (ball_arc_at m B.reg h s (inside (show s ∈ Icc a b from ⟨ht.1,ht.2⟩)) n i j).mono sub
    · rw [point a,← mul_assoc,inv,one_mul]
  obtain ⟨R,hr⟩ : ∃ R : M₀, F a * R = flow A a * P :=
    ⟨_,B.recover r m (p a) (flow A a * P)⟩
  change flow A b * P = B.move r m (p a) (p b) (flow A a * P)
  rw [← hr,B.act]
  change flow A b * P = F b * R
  rw [← eq,mul_assoc,mul_assoc,hr,← mul_assoc C,undo,one_mul]

#print axioms lift_flow
end
end Marin.Paths
