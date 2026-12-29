import MarkSize

namespace Gompf

/-- Only the finite component obligations remain. -/
structure Estimates : Prop where
  coreSize : ∀ {A}, Core A → 70 ≤ N A ∧ N A ≤ 30000
  coreDual : ∀ {A}, Core A → Dual A
  coreOne : ∀ {A r}, Core A → Small A r 1 → ¬Mark r
  coreThree : ∀ {A r}, Core A → Small A r 3 → ¬ReverseThree A r

theorem fill (e : Estimates) : Inputs :=
  ⟨same,simRev,simRay,twistRay,center,e.coreSize,e.coreDual,e.coreOne,
   e.coreThree,Gram.liftDual,Gram.largeMark,Gram.pair⟩

theorem main_of_estimates (e : Estimates) : Claim := main_of_inputs (fill e)
#print axioms main_of_estimates

end Gompf
