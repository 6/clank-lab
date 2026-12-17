import Join
import Spenko

namespace Width.Moments.Spenko

theorem assemble {n : ℕ} (hn : 2 ≤ n) (I : Inputs n) (gen : Generic ℂ n)
    (orb : Orbit ℂ n) (sm : Small ℂ n) : Width.Inputs ℂ n :=
  ⟨hn, scalarLine, gen, conjugate, orb, sm, square_nilpotent, traceGraph I, residual gen orb⟩

#print axioms assemble
end Width.Moments.Spenko
