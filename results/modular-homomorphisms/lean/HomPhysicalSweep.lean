import HomIndexedBool
import HomGraphRowScan
import Mathlib.Tactic.Linarith

namespace HomPhysicalSweep
open HomHardness HomHardness.Blocks Function

def popFlag : Block (Fin 16) := .branch 5 .skip .skip .skip
def propagate : Block (Fin 16) :=
  .seq (.cell 0 2 4 5 id)
    (.branch 5 .skip
      (.seq (.cell 0 3 4 5 id) popFlag)
      (.seq (.cell 0 3 4 5 (fun _=>true)) popFlag))

theorem propagate_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (w li ri lj rj:Word) (a b:Bool)
    (hi:w=li++a::ri) (hj:w=lj++b::rj)
    (hs:s 0=w) (h₂:s 2=List.replicate li.length true)
    (h₃:s 3=List.replicate lj.length true) (h₄:s 4=[]) :
    Executes o propagate s (5*(li.length+lj.length)+13)
      (update (update (update s 2 []) 3 []) 0 (lj++(b||a)::rj)) := by
  let t := update (update (update s 2 []) 0 w) 5 (a::s 5)
  have he₁ : Executes o (.cell (0:Fin 16) 2 4 5 id) s (5*li.length+5) t := by
    simpa only [id_eq,←hi] using cell_exec (o:=o) (0:Fin 16) 2 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      id li ri a s (hs.trans hi) h₂ h₄
  let u := update t 5 (s 5)
  let v := update (update (update u 3 []) 0 (lj++(b||a)::rj)) 5 (b::s 5)
  have he₂ : Executes o (.cell (0:Fin 16) 3 4 5 (fun z=>z||a)) u
      (5*lj.length+5) v := by
    simpa [v,u,t] using cell_exec (o:=o) (0:Fin 16) 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z=>z||a) lj rj b u (by simp [u,t,hj]) (by simp [u,t,h₃]) (by simp [u,t,h₄])
  have hf : Executes o popFlag v 2 (update v 5 (s 5)) := by
    cases b
    · exact Executes.zero (by simp [v]) (Executes.skip _)
    · exact Executes.one (by simp [v]) (Executes.skip _)
  have hout : update v 5 (s 5)=
      update (update (update s 2 []) 3 []) 0 (lj++(b||a)::rj) := by
    funext j
    by_cases h0:j=0 <;> by_cases h2:j=2 <;> by_cases h3:j=3 <;> by_cases h5:j=5 <;>
      (try subst j) <;> simp_all [v,u,t]
  rw [hout] at hf
  have hb := Executes.seq he₂ hf
  have hd : Executes o
      (.branch (5:Fin 16) .skip
        (.seq (.cell 0 3 4 5 id) popFlag)
        (.seq (.cell 0 3 4 5 (fun _=>true)) popFlag))
      t (1+(5*lj.length+5+2))
      (update (update (update s 2 []) 3 []) 0 (lj++(b||a)::rj)) := by
    cases a
    · exact Executes.zero (w:=s 5) (by simp [t]) (by simpa only [Bool.or_false] using hb)
    · exact Executes.one (w:=s 5) (by simp [t]) (by simpa only [Bool.or_true] using hb)
  have hh := Executes.seq he₁ hd
  convert hh using 1
  omega

def relax (w:Word) (i j:Fin w.length) : Word :=
  w.set j.val (w[j.val]||w[i.val])

theorem propagate_indexed (o:Word→Option ℕ) (s:Store (Fin 16))
    (w:Word) (i j:Fin w.length) (hs:s 0=w)
    (h₂:s 2=List.replicate i.val true) (h₃:s 3=List.replicate j.val true)
    (h₄:s 4=[]) :
    Executes o propagate s (5*(i.val+j.val)+13)
      (update (update (update s 2 []) 3 []) 0 (relax w i j)) := by
  have decomp (q:Fin w.length) :
      w=w.take q.val++w[q.val]::w.drop (q.val+1) := by
    rw [←List.drop_eq_getElem_cons q.isLt]
    exact (List.take_append_drop q.val w).symm
  have he := propagate_exec o s w (w.take i.val) (w.drop (i.val+1))
    (w.take j.val) (w.drop (j.val+1)) w[i.val] w[j.val]
    (decomp i) (decomp j) hs
    (by simpa [List.length_take,Nat.min_eq_left (Nat.le_of_lt i.isLt)] using h₂)
    (by simpa [List.length_take,Nat.min_eq_left (Nat.le_of_lt j.isLt)] using h₃) h₄
  simpa [relax,List.length_take,Nat.min_eq_left (Nat.le_of_lt i.isLt),
    Nat.min_eq_left (Nat.le_of_lt j.isLt),List.set_eq_take_append_cons_drop,j.isLt] using he


def row : Block (Fin 16) :=
  .seq (.token 1 2 10) (.seq (.token 1 3 10) propagate)

theorem row_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (w:Word)
    (i j:Fin w.length) (tail:Word)
    (hs:s 0=w) (hr:s 1=unary i.val++(unary j.val++tail))
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[]) :
    Executes o row s (9*(i.val+j.val)+23)
      (update (update s 1 tail) 0 (relax w i j)) := by
  let a := update (update s 1 (unary j.val++tail)) 2 (List.replicate i.val true)
  let b := update (update a 1 tail) 3 (List.replicate j.val true)
  have h₁ : Executes o (.token (1:Fin 16) 2 10) s (4*i.val+5) a := by
    simpa [a,h₂] using token_exec (o:=o) (1:Fin 16) 2 10 (by decide) (by decide)
      (by decide) i.val _ s hr h₁₀
  have h₂' : Executes o (.token (1:Fin 16) 3 10) a (4*j.val+5) b := by
    simpa [b,a,h₃] using token_exec (o:=o) (1:Fin 16) 3 10 (by decide) (by decide)
      (by decide) j.val tail a (by simp [a]) (by simp [a,h₁₀])
  have h₃' := propagate_indexed o b w i j (by simp [b,a,hs])
    (by simp [b,a]) (by simp [b]) (by simp [b,a,h₄])
  have he := Executes.seq h₁ (Executes.seq h₂' h₃')
  have hout : update (update (update b 2 []) 3 []) 0 (relax w i j) =
      update (update s 1 tail) 0 (relax w i j) := by
    funext k
    by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h2:k=2 <;> by_cases h3:k=3 <;>
      (try subst k) <;> simp_all [b,a]
  rw [hout] at he
  convert he using 1
  omega

def bits (x:Fin n→Bool) : Word := List.ofFn x

def advance (x:Fin n→Bool) (r:Fin 2→Fin n) : Fin n→Bool :=
  update x (r 1) (x (r 1)||x (r 0))

theorem bits_advance (x:Fin n→Bool) (r:Fin 2→Fin n) :
    bits (advance x r)=
      (bits x).set (r 1).val (x (r 1)||x (r 0)) := by
  apply List.ext_getElem
  · simp [bits]
  · intro k hk hk'
    simp only [bits,List.getElem_ofFn,List.getElem_set]
    by_cases he:k=(r 1).val
    · have hf : (⟨k,by simpa [bits] using hk⟩:Fin n)=r 1 := Fin.ext he
      simp [advance,Function.update,Fin.ext_iff,he,eq_comm]
    · have hf : (⟨k,by simpa [bits] using hk⟩:Fin n)≠r 1 := by
        intro h; exact he (congrArg Fin.val h)
      simp [advance,Function.update,Fin.ext_iff,he,eq_comm]


theorem row_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (x:Fin n→Bool) (r:Fin 2→Fin n) (tail:Word)
    (hs:s 0=bits x) (hr:s 1=HomRelCode.rowCode r++tail)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[]) :
    Executes o row s (9*((r 0).val+(r 1).val)+23)
      (update (update s 1 tail) 0 (bits (advance x r))) := by
  let i : Fin (bits x).length := ⟨(r 0).val,by simp [bits]⟩
  let j : Fin (bits x).length := ⟨(r 1).val,by simp [bits]⟩
  have he := row_exec o s (bits x) i j tail hs
    (by simpa [i,j,HomGraphRowScan.rowCode_pair] using hr) h₂ h₃ h₄ h₁₀
  have hh : relax (bits x) i j=bits (advance x r) := by
    rw [bits_advance]
    simp [relax,bits,i,j]
  simpa only [i,j,hh] using he

def scan : Block (Fin 16) := .loop 9 .skip row

def scanCost (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>9*((r 0).val+(r 1).val)+24)).sum+1

def sweep (rs:List (Fin 2→Fin n)) (x:Fin n→Bool) : Fin n→Bool :=
  rs.foldl advance x

theorem scan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (x:Fin n→Bool)
    (tail:Word) (s:Store (Fin 16)) (hs:s 0=bits x)
    (hr:s 1=rs.flatMap HomRelCode.rowCode++tail)
    (hc:s 9=List.replicate rs.length true)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[]) :
    Executes o scan s (scanCost rs)
      (update (update (update s 9 []) 1 tail) 0 (bits (sweep rs x))) := by
  induction rs generalizing x s with
  | nil =>
    have he := Executes.done (o:=o) (a:=Block.skip) (b:=row) hc
    have hout : update (update (update s 9 []) 1 tail) 0 (bits x)=s := by
      simp only [List.flatMap_nil,List.nil_append] at hr
      simp only [List.length_nil,List.replicate_zero] at hc
      rw [←hs,←hr,←hc]
      simp
    simpa [scan,scanCost,sweep,hout] using he
  | cons r rs ih =>
    let a := update s 9 (List.replicate rs.length true)
    let b := update (update a 1 (rs.flatMap HomRelCode.rowCode++tail)) 0 (bits (advance x r))
    have h₁ := row_bits_exec o a x r (rs.flatMap HomRelCode.rowCode++tail)
      (by simp [a,hs]) (by simpa [a,List.append_assoc] using hr)
      (by simp [a,h₂]) (by simp [a,h₃]) (by simp [a,h₄]) (by simp [a,h₁₀])
    have h₂' := ih (advance x r) b (by simp [b]) (by simp [b]) (by simp [b,a])
      (by simp [b,a,h₂]) (by simp [b,a,h₃]) (by simp [b,a,h₄]) (by simp [b,a,h₁₀])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂'
    have hout : update (update (update b 9 []) 1 tail) 0
        (bits (sweep rs (advance x r))) =
        update (update (update s 9 []) 1 tail) 0 (bits (sweep (r::rs) x)) := by
      funext k
      by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h9:k=9 <;>
        (try subst k) <;> simp_all [b,a,sweep]
    rw [hout] at he
    convert he using 1
    simp [scanCost]
    omega

theorem scanCost_le (rs:List (Fin 2→Fin n)) :
    scanCost rs ≤ (18*n+24)*rs.length+1 := by
  induction rs with
  | nil => simp [scanCost]
  | cons r rs ih =>
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

end HomPhysicalSweep
#print axioms HomPhysicalSweep.row_bits_exec
#print axioms HomPhysicalSweep.scan_exec
#print axioms HomPhysicalSweep.scanCost_le
