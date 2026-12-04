import HomPruneWord

namespace HomPruneWord
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomExplicitSAT Function

theorem optCode_length_le {k:ℕ} (p:Option (Fin k)) : (optCode p).length≤k+2 := by
 cases p with
 | none=>simp [optCode]
 | some v=>have hv:=v.isLt;simp [optCode,vertexCode,unary]

theorem flatMap_length_le {A B:Type*} (es:List A) (f:A→List B) (K:ℕ)
    (hf:∀e,(f e).length≤K) : (es.flatMap f).length≤K*es.length := by
 induction es with
 | nil=>simp
 | cons e es ih=>have hh:=hf e;simp only [List.flatMap_cons,List.length_append,List.length_cons];nlinarith

theorem finishCost_bound {h k n:ℕ} (rewritePin:Bool→Option (Fin h)→Option (Fin k))
    (es:List (Bool×Option (Fin h))) (rs:List (Fin 2→Fin n)) (drop:Fin n→Bool)
    (hlen:es.length=n) :
 HomPruneFinishWord.finishCost rewritePin es rs drop ≤
 (32*n+32)*rs.length+(h+3*k+21)*n+
 4*(es.flatMap (fun e=>optCode e.2)).length+2*(rs.flatMap rowCode).length+2*rs.length+20 := by
 have hc:=HomPruneFilterWord.scanCost_le rs
 have hp:=HomPrunePinWord.scanCost_le
   (fun b p=>(optCode (rewritePin b p)).reverse) es (k+2)
   (by intro b p;simpa using optCode_length_le (rewritePin b p))
 have hout:=flatMap_length_le es (fun e=>optCode (rewritePin e.1 e.2)) (k+2)
   (by intro e;exact optCode_length_le _)
 have hkept:(HomPruneFilterWord.kept drop rs).length≤rs.length := List.length_filter_le _ _
 have hrows:((HomPruneFilterWord.kept drop rs).flatMap rowCode).length≤(rs.flatMap rowCode).length := by
   exact (List.filter_sublist.flatMap rowCode).length_le
 simp only [hlen] at hp hout
 dsimp [HomPruneFinishWord.finishCost,HomPruneFinishWord.assembleCost]
 nlinarith

theorem stepCost_quadratic {h k:ℕ} (drop:Fin h→Bool)
    (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (g:Pins simpleGraphSignature h) :
 stepCost drop rewritePin g ≤ (2*h+4*k+500)*(1+(g.encode [()]).length)^2 := by
 let L:=(g.encode [()]).length
 let n:=g.query.vertices
 let rs:=g.query.rows ()
 let ps:=(List.ofFn g.fixAt).flatMap optCode
 have hs:=input_size_le [()] g
 have hr:rowCount [()] g.query.rows=rs.length := by simp [rowCount,rs]
 rw [hr] at hs
 have hn:n≤L := by dsimp [n,L];omega
 have hm:rs.length≤L := by dsimp [L];omega
 have hcode:(g.encode [()]).length=
     (unary n).length+(unary rs.length).length+(rs.flatMap rowCode).length+ps.length := by
   simp [Pins.encode,Input.encode,codeRows,tableCode,n,rs,ps,List.length_append,Nat.add_assoc]
 have hrw:(rs.flatMap rowCode).length≤L := by omega
 have hpw:ps.length≤L := by omega
 have hnm:=Nat.mul_le_mul hn hm
 have hgc:=HomGraphRowScan.cost_le rs
 have hpc:=HomPinDecoder.pinsCost_le [false] (fun v=>[drop v]) 1 (by simp) (by intro v;simp) (List.ofFn g.fixAt)
 simp only [List.length_ofFn] at hpc
 have hforce:=HomPruneForceWord.scanCost_le rs
 have hfinish:=finishCost_bound rewritePin (entries drop g) rs (HomPruneInputWord.sourceDrop drop g)
   (by simp [entries,n])
 have heps:(entries drop g).flatMap (fun e=>optCode e.2)=ps := by
   rw [←List.flatMap_map Prod.snd optCode (entries drop g)]
   simp [entries,ps,List.map_ofFn,Function.comp_def]
 rw [heps] at hfinish
 have hy:L≤(1+L)^2 := by nlinarith
 have hx:=Nat.mul_le_mul_left (2*h+4*k) hy
 have hhn:=Nat.mul_le_mul_left (h+5) hn
 have hhkn:=Nat.mul_le_mul_left (h+3*k+21) hn
 change HomGraphRowScan.cost rs≤(12*n+13)*rs.length+1 at hgc
 change HomPinDecoder.pinsCost [false] (fun v=>[drop v]) (List.ofFn g.fixAt)≤(h+5)*n+1 at hpc
 change HomPruneForceWord.scanCost rs≤(42*n+43)*rs.length+1 at hforce
 change HomPruneFinishWord.finishCost rewritePin (entries drop g) rs (HomPruneInputWord.sourceDrop drop g)≤
   (32*n+32)*rs.length+(h+3*k+21)*n+4*ps.length+2*(rs.flatMap rowCode).length+2*rs.length+20 at hfinish
 have hsbound:HomPruneInputWord.startCost drop g≤
     9*L+10*n+8*rs.length+(12*n+13)*rs.length+(h+5)*n+30 := by
   change (5*L+2)+(4*n+4*rs.length+HomGraphRowScan.cost rs+
     HomPinDecoder.pinsCost [false] (fun v=>[drop v]) (List.ofFn g.fixAt)+10)+
     (2*n+1)+2*(2*L+1)+(4*n+5)+(4*rs.length+5)≤_

   nlinarith only [hgc,hpc]
 have hpbound:HomPrunePrepareWord.prepareCost n rs ps≤
     9*((rs.flatMap rowCode).length+ps.length)+5*rs.length+7*n+
       (42*n+43)*rs.length+2*ps.length+11 := by
   dsimp [HomPrunePrepareWord.prepareCost]
   simp only [List.length_append]
   nlinarith only [hforce]
 have htotal:stepCost drop rewritePin g≤
     9*L+17*n+15*rs.length+(86*n+88)*rs.length+(2*h+3*k+26)*n+
       11*(rs.flatMap rowCode).length+15*ps.length+61 := by
   change HomPruneInputWord.startCost drop g+HomPrunePrepareWord.prepareCost n rs ps+
     HomPruneFinishWord.finishCost rewritePin (entries drop g) rs (HomPruneInputWord.sourceDrop drop g)≤_
   nlinarith only [hsbound,hpbound,hfinish]
 have hcoeff:=Nat.mul_le_mul_left (2*h+3*k+26) hn
 nlinarith only [htotal,hn,hm,hrw,hpw,hnm,hcoeff,hx,hy]


end HomPruneWord
