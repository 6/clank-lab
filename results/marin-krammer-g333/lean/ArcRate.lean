import FlatRate
import Mathlib.Analysis.Calculus.FDeriv.Prod

/- Recover an actual velocity from Arc's scalar data. -/
namespace Marin.Paths
open Rigidity Set
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

private lemma pairDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℂ} {b : ℝ → E} {a' : ℂ} {b' : E} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => (a s,b s)) (a',b') t :=
  HasFDerivAt.prodMk ha hb

/-- Three independent mirror forms determine a differentiable extension
at t. The other six have the required derivatives by uniqueness on I,
including at both endpoints. -/
theorem arc_pullback (r : Root) (m : ℂ) {x y : X} {p : Path x y} {L}
    (h : Arc r p L) (t : I) :
    ∃ v : V, HasDerivWithinAt (fun s => (p.extend s).val) v (Icc 0 1) (t:ℝ) ∧
      omega r m (p t).val v = rate (residues m) L t := by
  choose f eq d using fun a => (h a).2
  let B := fun s => (f (0,0) s - f (0,1) s) / (phase r 1 - 1)
  let A := fun s => B s - f (1,0) s
  let C := fun s => B s + f (0,0) s
  let u := fun s => (A s,B s,C s)
  have bEq (s : I) : B s = (p s).val.2.1 := by
    have nz : phase r 1 ≠ 1 := by simpa [phase] using r.prim
    dsimp only [B]
    rw [eq,eq,div_eq_iff (sub_ne_zero.mpr nz)]
    simp [form,show phase r 0 = 1 by rfl]
    ring
  have pathEq (s : I) : u s = (p s).val := by
    dsimp only [u,A,C]
    rw [bEq,eq,eq]
    simp [form,show phase r 0 = 1 by rfl]
  have db := ((d (0,0) t t.property).sub (d (0,1) t t.property)).div_const (phase r 1 - 1)
  have da := db.sub (d (1,0) t t.property)
  have dc := db.add (d (0,0) t t.property)
  have du := pairDeriv da (pairDeriv db dc)
  refine ⟨_,du.hasDerivWithinAt.congr ?_ ?_,?_⟩
  · intro s hs
    rw [p.extend_extends hs]
    exact (pathEq ⟨s,hs⟩).symm
  · rw [p.extend_extends t.property]
    exact (pathEq t).symm
  apply omega_rate
  intro a
  have unique := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) t t.property
  rw [← eq,← (d a t t.property).hasDerivWithinAt.derivWithin unique]
  symm
  apply HasDerivWithinAt.derivWithin _ unique
  refine HasDerivWithinAt.congr (f := fun s => hyperplane r a (u s)) ?_ ?_ ?_
  · apply HasDerivAt.hasDerivWithinAt
    unfold hyperplane
    split_ifs
    · exact dc.sub (db.const_mul _)
    · exact db.sub (da.const_mul _)
    · exact dc.sub (da.const_mul _)
  · intro s hs
    exact (eq a ⟨s,hs⟩).trans (congrArg (hyperplane r a) (pathEq ⟨s,hs⟩).symm)
  · exact (eq a t).trans (congrArg (hyperplane r a) (pathEq t).symm)

#print axioms arc_pullback
end
end Marin.Paths
