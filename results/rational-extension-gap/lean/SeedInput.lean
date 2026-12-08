import Factors
import Mathlib.Data.Real.Basic

namespace FieldGap

def seedRows : List (List ℚ) := [[5/44, 5/11, 85/121, 0, 0, 0, 0, 133/165, 640/2233, 0, 0],
  [0, 0, 0, 2/11, 3/11, 7/33, 1/111540, 0, 0, 17209/58047, 997/5082],
  [1/11, 1/44, 2/121, 1/44, 15/88, 17/88, 114721/892320, 1/146850, 17/506, 385/1759, 2921/203280],
  [1/44, 1/44, 8/121, 1/44, 19/88, 5/24, 47/1248, 413/5874, 1/102718, 2915/10554, 4381/203280],
  [3/11, 3/11, 12/121, 8/11, 2/11, 2/33, 36/169, 22/267, 18674/51359, 1/116094, 3252/4235],
  [1/2, 5/22, 14/121, 1/22, 7/44, 43/132, 276953/446160, 1009/24475, 16239/51359, 1100/5277, 1/101640]]

def seed (i : Fin 6) (j : Fin 11) : ℚ := ((seedRows.getD i.val []).getD j.val 0)
noncomputable def realSeed (i : Fin 6) (j : Fin 11) : ℝ := seed i j

/-- Chistikov, Kiefer, Marušić, Shirmohammadi and Worrell,
SIAM Journal on Applied Algebra and Geometry, 2017, Theorem 3.1,
on the particular displayed matrix above. -/
axiom ckmsw_2017_theorem_3_1 : ExactRank realSeed 5 ∧ ExactRank seed 6

end FieldGap
