import HomSimplePresentation

namespace HomSimpleInputs
open HomHardness HomHardness.Blocks HomLoopScan HomTransfer HomRelCode HomExplicitSAT
variable {m : ℕ} (H : SimpleGraph (Fin m)) (bad : ∀ r,List (Row simpleGraphSignature r m))
    (hb : target bad=simpleGraphRelations H)
include hb

/-- The original-list machine queries the graph oracle only after checking every row for
a loop. The all-loopless branch sends the original sparse edge list, isolates included. -/
theorem plain_to_simple {q : ℕ} (hq : 0<q) :
    PolyTuringLe (plainProblem [()] bad q) (problem H q) := by
  let A := plainProblem [()] bad q
  let B := problem H q
  have ho := givesAnswers_of_injective B (problem_injective H q)
  refine ⟨ho,solver.machine R.src R.src,5*q+51,1,?_⟩
  intro (g : GraphInput)
  let y := A.value g
  have hy : y≤q := (Nat.mod_lt _ hq).le
  have he : A.encode g=dataWord g.vertices (pairs g) := physical_word g
  have hj (hz : count (pairs g)=0) : standardOracle B (dataWord g.vertices (pairs g))=some y :=
    (ho _ _).mpr ⟨⟨g,hz⟩,he,(value_eq H bad hb q ⟨g,hz⟩).symm⟩
  have hk := solve g.vertices (pairs g) y q hy hj (value_zero H bad hb q g)
  change (solver.machine R.src R.src).execute _ ((5*q+51)*(1+(A.encode g).length)^1) (A.encode g)=_
  simpa only [he,pow_one] using hk

theorem standard_equivalence {q : ℕ} (hq : 0<q) :
    PolyTuringLe (plainProblem [()] bad q) (problem H q) ∧
    PolyTuringLe (problem H q) (plainProblem [()] bad q) :=
  ⟨plain_to_simple H bad hb hq,simple_to_plain H bad hb q⟩

end HomSimpleInputs
#print axioms HomSimpleInputs.standard_equivalence
