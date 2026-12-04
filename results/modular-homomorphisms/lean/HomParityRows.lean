import HomParityEmit
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace HomPhysicalParity
open HomHardness HomHardness.Blocks Function HomRelCode

def liftVertex (v:Fin n) (b:Bool) : Fin (2*n) :=
  ⟨2*v.val+(if b then 1 else 0),by split <;> omega⟩
@[simp] theorem liftVertex_val (v:Fin n) (b:Bool) :
    (liftVertex v b).val=2*v.val+(if b then 1 else 0) := rfl
def first (r:Fin 2→Fin n) : Fin 2→Fin (2*n) :=
  fun b=>if b=0 then liftVertex (r 0) false else liftVertex (r 1) true
def second (r:Fin 2→Fin n) : Fin 2→Fin (2*n) :=
  fun b=>if b=0 then liftVertex (r 0) true else liftVertex (r 1) false

def row : Block (Fin 16) :=
  .seq (.token 1 2 10) (.seq (.token 1 3 10)
    (.seq (emit pairOps) (.seq (.erase 2) (.seq (.erase 3)
      (.seq (.push 7 true) (.push 7 true))))))

theorem row_exec (o:Word→Option ℕ) (r:Fin 2→Fin n) (tail:Word) (s:Store (Fin 16))
    (hr:s 1=rowCode r++tail) (h2:s 2=[]) (h3:s 3=[])
    (h10:s 10=[]) (h12:s 12=[]) (h14:s 14=[]) :
    Executes o row s (22*((r 0).val+(r 1).val)+33)
      (update (update (update s 1 tail) 6
        (rowCode (first r)++rowCode (second r)++s 6)) 7 (true::true::s 7)) := by
  let i:=(r 0).val
  let j:=(r 1).val
  let a:=update (update s 1 (unary j++tail)) 2 (List.replicate i true)
  let b:=update (update a 1 tail) 3 (List.replicate j true)
  let c:=update b 6 (emitWord i j pairOps++s 6)
  let d:=update c 2 []
  let e:=update d 3 []
  let f:=update e 7 (true::s 7)
  let g:=update f 7 (true::true::s 7)
  have h₁:Executes o (.token (1:Fin 16) 2 10) s (4*i+5) a := by
    simpa [a,h2,i,j] using token_exec (o:=o) (1:Fin 16) 2 10
      (by decide) (by decide) (by decide) i _ s
      (by simpa [HomGraphRowScan.rowCode_pair,List.append_assoc,i,j] using hr) h10
  have h₂:Executes o (.token (1:Fin 16) 3 10) a (4*j+5) b := by
    simpa [a,b,h3] using token_exec (o:=o) (1:Fin 16) 3 10
      (by decide) (by decide) (by decide) j tail a (by simp [a]) (by simp [a,h10])
  have h₃:Executes o (emit pairOps) b (16*(i+j)+19) c := by
    simpa [c,b,a,pair_cost] using emit_exec o pairOps i j b
      (by simp [b,a]) (by simp [b]) (by simp [b,a,h12]) (by simp [b,a,h14])
  have h₄:Executes o (.erase (2:Fin 16)) c (2*i+1) d := by
    simpa [d,c,b,a] using erase_exec (o:=o) (2:Fin 16) (List.replicate i true) c (by simp [c,b,a])
  have h₅:Executes o (.erase (3:Fin 16)) d (2*j+1) e := by
    simpa [e,d,c,b] using erase_exec (o:=o) (3:Fin 16) (List.replicate j true) d (by simp [d,c,b])
  have h₆:Executes o (.push (7:Fin 16) true) e 1 f := by
    simpa [f,e,d,c,b,a] using Executes.push (o:=o) (7:Fin 16) true e
  have h₇:Executes o (.push (7:Fin 16) true) f 1 g := by
    simpa [g,f] using Executes.push (o:=o) (7:Fin 16) true f
  have hout:g=update (update (update s 1 tail) 6
        (rowCode (first r)++rowCode (second r)++s 6)) 7 (true::true::s 7) := by
    have hw:emitWord i j pairOps=rowCode (first r)++rowCode (second r) := by
      rw [pair_word]
      simp [HomGraphRowScan.rowCode_pair,first,second,liftVertex,i,j,List.append_assoc]
    funext k
    fin_cases k <;> simp_all [g,f,e,d,c,b,a]
  rw [hout] at h₇
  have he:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq h₄ (Executes.seq h₅ (Executes.seq h₆ h₇)))))
  convert he using 1
  dsimp [i,j]
  omega

def coverRows (rs:List (Fin 2→Fin n)) : List (Fin 2→Fin (2*n)) :=
  rs.reverse.flatMap (fun r=>[first r,second r])
@[simp] theorem coverRows_length (rs:List (Fin 2→Fin n)) :
    (coverRows rs).length=2*rs.length := by
  induction rs with
  | nil=>simp [coverRows]
  | cons r rs ih=>simpa [coverRows,List.flatMap_append,Nat.mul_add,Nat.add_comm] using ih

def rows : Block (Fin 16) := .loop 9 .skip row
def rowsCost (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>22*((r 0).val+(r 1).val)+34)).sum+1

theorem rows_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (tail:Word)
    (s:Store (Fin 16)) (hr:s 1=rs.flatMap rowCode++tail)
    (hc:s 9=List.replicate rs.length true) (h2:s 2=[]) (h3:s 3=[])
    (h10:s 10=[]) (h12:s 12=[]) (h14:s 14=[]) :
    Executes o rows s (rowsCost rs)
      (update (update (update (update s 9 []) 1 tail) 6
        ((coverRows rs).flatMap rowCode++s 6)) 7
        (List.replicate (2*rs.length) true++s 7)) := by
  induction rs generalizing s with
  | nil =>
    have hout:update (update (update (update s 9 []) 1 tail) 6 (s 6)) 7 (s 7)=s := by
      simp only [List.length_nil,List.replicate_zero] at hc
      simp only [List.flatMap_nil,List.nil_append] at hr
      rw [←hc,←hr]; simp
    simpa [rows,rowsCost,coverRows,hout] using
      (Executes.done (o:=o) (a:=Block.skip) (b:=row) hc)
  | cons r rs ih =>
    let a:=update s 9 (List.replicate rs.length true)
    let b:=update (update (update a 1 (rs.flatMap rowCode++tail)) 6
      (rowCode (first r)++rowCode (second r)++s 6)) 7 (true::true::s 7)
    have h₁:=row_exec o r (rs.flatMap rowCode++tail) a
      (by simpa [a,List.append_assoc] using hr)
      (by simp [a,h2]) (by simp [a,h3]) (by simp [a,h10])
      (by simp [a,h12]) (by simp [a,h14])
    have h₂:=ih b (by simp [b]) (by simp [b,a])
      (by simp [b,a,h2]) (by simp [b,a,h3]) (by simp [b,a,h10])
      (by simp [b,a,h12]) (by simp [b,a,h14])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂
    have hout:update (update (update (update b 9 []) 1 tail) 6
        ((coverRows rs).flatMap rowCode++b 6)) 7
        (List.replicate (2*rs.length) true++b 7)=
      update (update (update (update s 9 []) 1 tail) 6
        ((coverRows (r::rs)).flatMap rowCode++s 6)) 7
        (List.replicate (2*(r::rs).length) true++s 7) := by
      funext k
      fin_cases k <;> simp [b,a,coverRows,List.flatMap_append,
        List.replicate_succ',Nat.mul_add,List.replicate_add,List.append_assoc]
    rw [hout] at he
    convert he using 1
    simp [rowsCost]
    omega
end HomPhysicalParity
#print axioms HomPhysicalParity.rows_exec
