import HomParityFoldMachine
import HomParityBound
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity
theorem parityFold_cost (F:Transition q h) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (r:Fin q):
    cost g a-1+(r.val+2+componentCost F g a r)+1 ≤
      (3*q+h+1100)*(1+(g.encode [()]).length)^3:=by
  have hp:=cost_cubic g a
  have hc:=componentCost_quadratic F g a r
  have hr:=r.isLt
  have he:(1+(g.encode [()]).length)^2≤(1+(g.encode [()]).length)^3:=by
    have :1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  have hcc:=Nat.mul_le_mul_left (2*q+h+60) he
  have hh:1≤(1+(g.encode [()]).length)^3:=by
    calc 1=1^3:=by norm_num
         _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
  have hsub:cost g a-1≤cost g a:=Nat.sub_le _ _
  have hqq:=Nat.mul_le_mul_left q hh
  nlinarith
theorem parityFoldMachine_cubic (o:Word→Option ℕ) (F:Transition q h)
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) (r:Fin q):
    (parityFoldMachine F r).execute o
      ((3*q+h+1100)*(1+(g.encode [()]).length)^3)
      (unary (2*a.val)++g.encode [()])=
      some (unary ((items g a).foldl (advance F) r).val):=by
  have hh:=(parityFoldMachine F r).execute_mono o
    (cost g a-1+(r.val+2+componentCost F g a r)+1)
    ((3*q+h+1100)*(1+(g.encode [()]).length)^3-
      (cost g a-1+(r.val+2+componentCost F g a r)+1)) _ _
      (parityFoldMachine_encode o F g a r)
  rwa[Nat.add_sub_of_le (parityFold_cost F g a r)] at hh
end HomPhysicalFold
#print axioms HomPhysicalFold.parityFoldMachine_cubic
