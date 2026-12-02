import SignedDistance
/-! A repeated real position with two different signed labels.
The ordered-pair sum is −4, the prefix product integral is 2,
and the inertia inequality reads −6 ≤ −5. -/

open Grunbaum

private def sites : List (Site ℝ) := [⟨0, 1, 2⟩, ⟨0, 1, -1⟩, ⟨1, -2, -1⟩]

example : sites.Pairwise (fun a b => a.pos ≤ b.pos) ∧ massU sites = 0 ∧ massV sites = 0 := by
  norm_num [sites, List.pairwise_cons, massU, massV]
  grind

example : D sites Site.u Site.v = -4 := by
  norm_num [D, sites]
  grind

example : prefixSum sites = 2 := by
  norm_num [prefixSum, gaps, merge, sites]
  grind

example : D sites Site.u Site.u + D sites Site.v Site.v - D sites Site.u Site.v = -6 := by
  norm_num [D, sites]
  grind

example : -gapIntegral sites (fun p q => p ^ 2 + q ^ 2) = -5 := by
  norm_num [gapIntegral, weightedGaps, merge, sites]
  grind
