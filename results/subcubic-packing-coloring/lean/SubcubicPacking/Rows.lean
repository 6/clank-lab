-- The counts of a critical subgraph lie in the finite list.
import SubcubicPacking.ZSums
import SubcubicPacking.Cuts
import SubcubicPacking.RowTable

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
include h

theorem cPos (P : V → Prop) : 0 ≤ count G P := sumNN _ (ib P)
theorem tPos (P Q : V → Prop) : 0 ≤ S G.vs (fun x => ind P x * T G i (ind Q) x) :=
  sumNN _ fun x => Int.mul_nonneg (ib P x) (nNN h.geo (fun w => Int.mul_nonneg (inn h.val w) (nNN h.geo (ib Q) w)) x)
theorem nPos (P Q : V → Prop) : 0 ≤ S G.vs (fun x => ind P x * G.N (ind Q) x) :=
  sumNN _ fun x => Int.mul_nonneg (ib P x) (nNN h.geo (ib Q) x)

/-- The hypotheses are the published edge bound and the elementary order bound. -/
theorem row (n9 : 9 ≤ count G K) (dn : 5 * d G K ≤ 2 * count G K + 8) :
    count G (mixed G i K) = 0 ∧ count G (R G i K) = 0 ∧ q G i K = 0 ∧ d G K = count G (EC G i K) ∧
    ∃ e t l x z A B C : Nat, [e,t,l,x,z,A,B,C] ∈ Rows.rows ∧
      count G (EC G i K) = e ∧ count G (tight G i K) = t ∧ count G (loose G i K) = l ∧ count G (XC G i K) = x ∧
      count G (ZC G i K) = z ∧ count G (tA G i K) = A ∧ count G (tB G i K) = B ∧ count G (tC G i K) = C := by
  have kc := keyCounts h.core
  dsimp only at kc
  have ms := h.mixedSum
  obtain ⟨s1,s2,s3⟩ := h.slotSums
  have mt := h.mateSum
  have es := h.eSums
  dsimp only at es
  have ps := h.pSums
  dsimp only at ps
  obtain ⟨Y,W,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := ps
  obtain ⟨Dc,z1,z2,z3⟩ := h.zSums
  have zs := h.zSlots
  have ex := h.exactSlots
  have ce := h.cPos (EC G i K); have ct := h.cPos (tight G i K); have cl := h.cPos (loose G i K)
  have cx := h.cPos (XC G i K); have cz := h.cPos (ZC G i K); have cr := h.cPos (R G i K)
  have cm := h.cPos (mixed G i K); have cA := h.cPos (tA G i K); have cB := h.cPos (tB G i K)
  have cC := h.cPos (tC G i K); have cF := h.cPos (tF G i K)
  have cD := h.cPos (dbl G i K); have ca := h.cPos (fa G i K); have cb := h.cPos (fb G i K)
  have cj := h.cPos (fj G i K); have ck := h.cPos (fk G i K)
  have n1 := h.nPos (XC G i K) (mixed G i K); have n2 := h.nPos (tight G i K) (mixed G i K)
  have n3 := h.nPos (loose G i K) (mixed G i K)
  have t1 := h.tPos (bd G i K) (XC G i K); have t2 := h.tPos (bd G i K) (tight G i K)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := kc
  have sy : Rows.Sys _ _ _ _ _ _ _ (q G i K) _ _ _ (d G K) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    ⟨ms,s1,s2,s3,mt,es.1,es.2.1,es.2.2.1,es.2.2.2.1,es.2.2.2.2,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,z1,z2,z3,zs,k1,
      ce,ct,cl,cx,cz,cr,cm,k2,cA,cB,cC,n1,n2,n3,t1,t2,cD,ca,cb,cj,ck⟩
  have c1 := sy.k1; have c2 := sy.k2; have c3 := sy.k3; have c4 := sy.k4; have c5 := sy.k5
  have c6 := sy.k6; have c7 := sy.k7; have c8 := sy.k8; have c9 := sy.k9; have c10 := sy.k10
  have c11 := sy.k11; have c12 := sy.k12; have c13 := sy.k13; have c14 := sy.k14; have c15 := sy.k15
  clear sy es p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 z2 z3 s1 s2 s3 mt ms n1 n2 n3 t1 t2 cD ca cb cj ck
  rw [k0] at n9 dn
  clear k0
  generalize count G (EC G i K) = e at *
  generalize count G (tight G i K) = t at *
  generalize count G (loose G i K) = l at *
  generalize count G (XC G i K) = x at *
  generalize count G (ZC G i K) = z at *
  generalize count G (R G i K) = r at *
  generalize count G (mixed G i K) = m at *
  generalize count G (tA G i K) = A at *
  generalize count G (tB G i K) = B at *
  generalize count G (tC G i K) = C at *
  generalize count G (tF G i K) = F at *
  generalize q G i K = q at *
  generalize d G K = d at *
  have cd : 0 ≤ d := by clear * - k3 ce cm k2 cr; omega
  have be : e < 14 := by clear * - c3 c5 c10 c13 k3 dn zs ce ct cl cx cz cr cm cA cB cC k2; linarith
  have bt : t < 9 := by clear * - c3 c8 c10 k3 dn zs ce ct cl cx cz cr cm cA cB cC k2; linarith
  have bl : l < 9 := by clear * - c1 c2 k3 dn ce ct cl cx cz cr cm k2; linarith
  have bx : x < 9 := by clear * - c3 c9 c15 k3 dn ce ct cl cx cz cr cm cA cB k2; linarith
  have bz : z < 9 := by clear * - c3 k3 dn ce ct cl cx cz cr cm k2; linarith
  have br : r < 2 := by clear * - c3 c9 c15 k3 dn ce ct cl cx cz cr cm cA cB k2; linarith
  have bm : m < 2 := by clear * - c1 c2 c3 c4 k3 dn ce ct cl cx cz cr cm k2; linarith
  have bq : q < 2 := by clear * - c2 c3 k3 dn ce ct cl cx cz cr cm k2; linarith
  have bA : A < 10 := by clear * - c5 c8 c15 k3 dn zs ce ct cl cx cz cr cm cA cB cC k2; linarith
  have bB : B < 9 := by clear * - c5 c6 c12 k3 dn zs ce ct cl cx cz cr cm cA cB cC k2; linarith
  have bC : C < 4 := by clear * - c3 c5 c14 c15 k3 dn ce ct cl cx cz cr cm cA cB cC k2; linarith
  have bd : d < 14 := by clear * - c3 c5 c10 c13 k3 dn zs ce ct cl cx cz cr cm cA cB cC k2; linarith
  lift e to Nat using ce; lift t to Nat using ct; lift l to Nat using cl; lift x to Nat using cx
  lift z to Nat using cz; lift r to Nat using cr; lift m to Nat using cm; lift A to Nat using cA
  lift B to Nat using cB; lift C to Nat using cC; lift q to Nat using k2; lift d to Nat using cd
  have none := Rows.lossy (e:=e) (t:=t) (l:=l) (x:=x) (z:=z) (r:=r) (m:=m) (q:=q) (d:=d)
    (by clear * - be; omega) (by clear * - bt; omega) (by clear * - bl; omega) (by clear * - bx; omega)
    (by clear * - bz; omega) (by clear * - br; omega) (by clear * - bm; omega) (by clear * - bq; omega)
    (by clear * - bd; omega) (by clear * - k1; omega) (by clear * - n9; omega) (by clear * - k3; omega)
    (by clear * - dn; omega) (by clear * - k4; omega) (by clear * - k5; omega)
    (by clear * - k6; intro q; have := k6 (by omega); omega) (by clear * - k7; omega)
    (by clear * - c1; omega) (by clear * - c2; omega) (by clear * - c3; omega) (by clear * - c4; omega)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := none
  obtain ⟨x1,x2⟩ := ex rfl rfl
  have k6' := k6 (.inr rfl)
  refine ⟨rfl,rfl,rfl,rfl,d,t,l,x,z,A,B,C,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply Rows.exact (by clear * - be; omega) (by clear * - bt; omega) (by clear * - bl; omega) (by clear * - bx; omega)
    (by clear * - bA; omega) (by clear * - bB; omega) (by clear * - bC; omega) (by clear * - k4; omega)
    (by clear * - k1; omega) (by clear * - k6'; omega) (by clear * - n9; omega) (by clear * - dn; omega)
    (by clear * - k5; omega) (by clear * - c15; omega) (by clear * - x1 c15; omega) (by clear * - x2; omega)
    (by clear * - c5; omega) (by clear * - c6; omega) (by clear * - c7; omega) (by clear * - c8; omega)
    (by clear * - c9; omega) (by clear * - c10; omega) (by clear * - c11; omega) (by clear * - c12; omega)
    (by clear * - z1; omega) (by clear * - c13; omega) (by clear * - c14; omega)

end SubcubicPacking.Crit
