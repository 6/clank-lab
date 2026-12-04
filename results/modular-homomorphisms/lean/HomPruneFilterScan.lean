import HomPruneFilterRow

namespace HomPruneFilterWord
open HomHardness HomHardness.Blocks Function
open HomPruneForceWord (bits)

theorem replicate_true_commute (n:ℕ) (w:Word) :
    List.replicate n true ++ true::w = true::(List.replicate n true++w) := by
  induction n with
  | zero=>simp
  | succ n ih=>simpa [List.replicate_succ] using congrArg (List.cons true) ih

theorem result_other (s:Store (Fin 16)) (i j:ℕ) (a b:Bool) (k:Fin 16)
    (h12:k≠12) (h13:k≠13) (h7:k≠7) (h9:k≠9) (h15:k≠15) :
    result s i j a b k=s k := by
  unfold result
  split <;> (try split) <;> simp_all

def scan : Block (Fin 16) := .loop 11 .skip row
def scanCost (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>16*((r 0).val+(r 1).val)+32)).sum+1
def kept (drop:Fin n→Bool) (rs:List (Fin 2→Fin n)) : List (Fin 2→Fin n) :=
  rs.filter (fun r=> !(drop (r 0)||drop (r 1)))
def conflicts (drop:Fin n→Bool) (rs:List (Fin 2→Fin n)) : Word :=
  rs.reverse.flatMap (fun r=>if drop (r 0)&&drop (r 1) then [true] else [])
def scanResult (s:Store (Fin 16)) (drop:Fin n→Bool) (rs:List (Fin 2→Fin n))
    (tail:Word) : Store (Fin 16) :=
  update (update (update (update (update s 11 []) 1 tail)
    7 (((kept drop rs).flatMap HomRelCode.rowCode).reverse++s 7))
    9 (List.replicate (kept drop rs).length true++s 9)) 15 (conflicts drop rs++s 15)

theorem scan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (drop:Fin n→Bool)
    (tail:Word) (s:Store (Fin 16)) (hs:s 0=bits drop)
    (hr:s 1=rs.flatMap HomRelCode.rowCode++tail) (hc:s 11=List.replicate rs.length true)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o scan s (scanCost rs) (scanResult s drop rs tail) := by
  induction rs generalizing s with
  | nil =>
    have he:=Executes.done (o:=o) (a:=Block.skip) (b:=row) hc
    have hout:scanResult s drop [] tail=s := by
      simp only [List.flatMap_nil,List.nil_append] at hr
      simp only [List.length_nil,List.replicate_zero] at hc
      funext k
      by_cases h1:k=1 <;> by_cases h11:k=11 <;> by_cases h7:k=7 <;>
        by_cases h9:k=9 <;> by_cases h15:k=15 <;> (try subst k) <;>
        simp_all [scanResult,kept,conflicts]
    simpa [scan,scanCost,hout] using he
  | cons r rs ih =>
    let a:=update s 11 (List.replicate rs.length true)
    let b:=result (update a 1 (rs.flatMap HomRelCode.rowCode++tail))
      (r 0).val (r 1).val (drop (r 0)) (drop (r 1))
    have h₁:Executes o row a (16*((r 0).val+(r 1).val)+31) b :=
      row_bits_exec o a drop r _ (by simp [a,hs])
        (by simpa [a,List.append_assoc] using hr)
        (by simp [a,h₂]) (by simp [a,h₃]) (by simp [a,h₄]) (by simp [a,h₁₀])
        (by simp [a,h12]) (by simp [a,h13]) (by simp [a,h14])
    have hbo (k:Fin 16) (hk12:k≠12) (hk13:k≠13) (hk7:k≠7) (hk9:k≠9) (hk15:k≠15):
        b k=(update a 1 (rs.flatMap HomRelCode.rowCode++tail)) k :=
      result_other _ _ _ _ _ k hk12 hk13 hk7 hk9 hk15
    have hb12:b 12=[] := by simp [b,result]; split <;> (try split) <;> simp_all
    have hb13:b 13=[] := by simp [b,result]; split <;> (try split) <;> simp_all
    have h₂':=ih b
      (by rw [hbo 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,hs])
      (by rw [hbo 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp)
      (by rw [hbo 11 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a])
      (by rw [hbo 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,h₂])
      (by rw [hbo 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,h₃])
      (by rw [hbo 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,h₄])
      (by rw [hbo 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,h₁₀])
      hb12 hb13
      (by rw [hbo 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,h14])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂'
    have hout:scanResult b drop rs tail=scanResult s drop (r::rs) tail := by
      funext k
      cases ha:drop (r 0) <;> cases hb:drop (r 1) <;> fin_cases k <;>
        simp [scanResult,kept,conflicts,b,result,a,ha,hb,List.flatMap_append,
          List.reverse_append,List.append_assoc,List.replicate_succ,
          HomGraphRowScan.rowCode_pair,replicate_true_commute,h12,h13]
    rw [hout] at he
    convert he using 1
    simp [scanCost]
    omega

theorem scanCost_le (rs:List (Fin 2→Fin n)) :
    scanCost rs≤(32*n+32)*rs.length+1 := by
  induction rs with
  | nil=>simp [scanCost]
  | cons r rs ih=>
    have h0:=(r 0).isLt
    have h1:=(r 1).isLt
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

end HomPruneFilterWord
