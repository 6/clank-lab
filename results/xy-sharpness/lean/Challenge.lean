import Certified

/- The analytic bound is unconditional. The second statement is for the
   abstract walk data defined in Five and the hypotheses in Certified.
   Neither statement assumes or concludes an equality of thresholds. -/
namespace Rotor.Five.Challenge
open Real MeasureTheory Set
noncomputable section

/- Average the even power of the mean cosine over five uniform angles.
   At j = n + 401 this gives the return term r₅(j) beyond the table.
   The g tail uses r₅(j) and the M tail uses (2j − 1) r₅(j). -/
def moment (j : ℕ) : ℕ → ℝ → ℝ
  | 0, x => (x / 5)^(2*j)
  | n+1, x => (∫ a in Ioc (0:ℝ) π, moment j n (x + cos a)) / π

def remainder (n : ℕ) := moment (n+401) 5 0
def weighted (n : ℕ) := (2*((n:ℝ)+401)-1) * remainder n

example : moment = Rotor.Five.moment := by
  funext j n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [moment, Rotor.Five.moment, ih]
example : remainder = Rotor.Five.remainder := rfl
example : weighted = Rotor.Five.weighted := rfl

example : (Summable weighted ∧ ∑' n, weighted n ≤ 2/25) ∧
    (Summable remainder ∧ ∑' n, remainder n ≤ 1/10000) :=
  gaussian_tails

/- Data for two distinct vertices in a finite graph, with I indexing completed walks.
   D.a and D.b are the initial and final log inverse temperatures.
   D.r is the ℓ¹ distance between the two vertices.
   D.g is the walk Green function at zero and D.M is the second return sum.
   D.A and D.B are the initial and final correlations.
   D.len p counts steps, excluding the stop.
   D.logWeight p t is log q at inverse temperature exp t.
   D.drop p t i is the mean energy decrease at visit i.
   D.defect p t i is the mean of 1 − √sᵢ under the completed walk law.

   LocalInputs requires the following facts from the paper and the table.
   start      D.a = log a.
   finish     D.b = log (min b (5a/3)).
   returns    g ≥ 1 and M ≥ 0. Each is bounded by its dimension-five tail
              plus the corresponding table ceiling (1.156292 and 0.582443).
   distance   Each walk has at least D.r steps.
   first      The masses at D.a sum to D.A.
   last       The masses at D.b sum to D.B.
   two_sites  The off-diagonal infrared estimate gives 2 D.B² ≤ D.M.
   masses     On the closed interval, q' = q (length + E_final − E_initial)
              in log time, with successive energy differences equal to drop.
   visits     In the interior, each visit including the stop has a continuous
              nondecreasing probability density. The weighted energy has
              a derivative with incident and paired covariance bounds.
              Visit and Response specify these local hypotheses. -/
example {I : Type} (D : Data I) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : LocalInputs D a b) :
    D.A ≤ exp (-(2/5) * min (log (b/a)) (log (5/3)) * D.r) :=
  certified_comparison D ha hab h

example : (2 : ℚ) * ((29/25) * (29/25-1) + 2/3) / 3 < 3/5 := by norm_num
example : (582443 : ℚ)/1000000 + 2/25 < 2/3 := by norm_num
example : (1156292 : ℚ)/1000000 + 1/10000 < 29/25 := by norm_num

/-- info: 'Rotor.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rotor.main_of_inputs

/-- info: 'Rotor.Five.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rotor.Five.main_of_inputs

/-- info: 'Rotor.Five.comparison_of_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rotor.Five.comparison_of_visits

/-- info: 'Rotor.Five.gaussian_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rotor.Five.gaussian_tails

/-- info: 'Rotor.Five.certified_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rotor.Five.certified_comparison

end
end Rotor.Five.Challenge
