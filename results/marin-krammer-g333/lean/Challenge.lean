import Faithful333

/- Challenge statement for Marin's Conjecture 6.3 on G(3,3,3).

   Headline definitions in the formalization:
   - `Marin.Paths.cubic` fixes the primitive cube root of unity ω = (-1 + i√3)/2.
   - `Marin.Paths.X` is the hyperplane complement {x ∈ ℂ³ : x₀³, x₁³, x₂³ pairwise distinct}.
   - `Marin.Paths.Y cubic` is the quotient of `X` by the four order-two reflections
     s_{(0,0)} and s_{(1,j)} (j ∈ 𝔽₃), which generate G(3,3,3).
   - `Marin.Paths.B cubic` is the fundamental group π₁(X / G(3,3,3), [(0, 1, 3)]).
   - `Marin.Paths.residues m` implements Marin's endomorphisms t_s on the 9-dimensional
     mirror space, and `Marin.Paths.independent cubic m` proves path-homotopy independence
     of Picard parallel transport for Ω = (iπ)⁻¹ ∑_p t_p d log b_p.
   - `Marin.Paths.transport (Marin.Paths.canonical (Marin.Paths.independent cubic m))`
     is the resulting G(3,3,3)-equivariant monodromy homomorphism B(3,3,3) → M₉(ℂ[[h]]),
     and `Marin.Paths.series.mapMatrix` extends scalars along ℂ[[h]] ↪ ℂ((h)). -/
namespace Marin.Challenge

open Marin.Paths

example : cubic.ω ^ 3 = 1 := cubic.cube
example : cubic.ω ≠ 1 := cubic.prim

theorem marin_conjecture_6_3_g333 {m : ℂ} (hm : ∀ z : ℚ, m ≠ z) :
    Function.Injective (fun x : B cubic =>
      series.mapMatrix (transport (canonical (independent cubic m)) x)) :=
  faithful333 hm

/-- info: 'Marin.Paths.faithful333' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Marin.Paths.faithful333

/-- info: 'Marin.Challenge.marin_conjecture_6_3_g333' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms marin_conjecture_6_3_g333

end Marin.Challenge
