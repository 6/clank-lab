import RepeatedSiteControl

open Grunbaum

/-- Each entry is a real position with two signed weights. -/
example (xs : List (Site ℝ))
    (ordered : xs.Pairwise (fun a b => a.pos ≤ b.pos))
    (hu : massU xs = 0) (hv : massV xs = 0) :
    (xs.map (fun a => (xs.map (fun b => |a.pos - b.pos| * (a.u * b.v))).sum)).sum =
      -(2 * prefixSum xs) :=
  real_signed_distance xs ordered hu hv

example (xs : List (Site ℝ))
    (ordered : xs.Pairwise (fun a b => a.pos ≤ b.pos))
    (hu : massU xs = 0) (hv : massV xs = 0) :
    D xs Site.u Site.u + D xs Site.v Site.v - D xs Site.u Site.v ≤
      -gapIntegral xs (fun p q => p ^ 2 + q ^ 2) :=
  real_inertia_bound xs ordered hu hv

/-- info: 'Grunbaum.real_signed_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grunbaum.real_signed_distance

/-- info: 'Grunbaum.real_inertia_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grunbaum.real_inertia_bound
