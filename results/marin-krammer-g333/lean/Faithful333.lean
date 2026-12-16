import PathIndependence
import SharpInput

/- The marked pair is internal to the proof. -/
namespace Marin.Paths
open Rigidity

theorem faithful333 {m : ℂ} (hm : ∀ z : ℚ, m ≠ z) :
    Function.Injective (fun x : B cubic =>
      series.mapMatrix (transport (canonical (independent cubic m)) x)) := by
  obtain ⟨a, b, mark⟩ := bmr_exists
  exact via_independent mark hm

#print axioms faithful333
end Marin.Paths
