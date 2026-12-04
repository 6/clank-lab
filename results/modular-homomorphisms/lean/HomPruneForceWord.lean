import HomPhysicalSweep
import HomUndirectedRow
import HomPinDecoder
import HomUnaryLookup

namespace HomPruneForceWord
open HomHardness HomHardness.Blocks Function

/-- Read the immutable drop table on 0, and OR its bit into the distinct force table on 6. -/
def mark : Block (Fin 16) :=
  .seq (.cell 0 2 4 5 id)
    (.branch 5 .skip
      (.seq (.cell 6 3 4 5 id) HomPhysicalSweep.popFlag)
      (.seq (.cell 6 3 4 5 (fun _=>true)) HomPhysicalSweep.popFlag))

theorem mark_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (li ri lj rj:Word) (a b:Bool)
    (hs:s 0=li++a::ri) (hf:s 6=lj++b::rj)
    (h₂:s 2=List.replicate li.length true)
    (h₃:s 3=List.replicate lj.length true) (h₄:s 4=[]) :
    Executes o mark s (5*(li.length+lj.length)+13)
      (update (update (update s 2 []) 3 []) 6 (lj++(b||a)::rj)) := by
  let t := update (update (update s 2 []) 0 (li++a::ri)) 5 (a::s 5)
  have he₁ : Executes o (.cell (0:Fin 16) 2 4 5 id) s (5*li.length+5) t := by
    simpa only [id_eq] using cell_exec (o:=o) (0:Fin 16) 2 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      id li ri a s hs h₂ h₄
  let u := update t 5 (s 5)
  let v := update (update (update u 3 []) 6 (lj++(b||a)::rj)) 5 (b::s 5)
  have he₂ : Executes o (.cell (6:Fin 16) 3 4 5 (fun z=>z||a)) u
      (5*lj.length+5) v := by
    simpa [v,u,t] using cell_exec (o:=o) (6:Fin 16) 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z=>z||a) lj rj b u (by simp [u,t,hf]) (by simp [u,t,h₃]) (by simp [u,t,h₄])
  have hp : Executes o HomPhysicalSweep.popFlag v 2 (update v 5 (s 5)) := by
    cases b
    · exact Executes.zero (by simp [v]) (Executes.skip _)
    · exact Executes.one (by simp [v]) (Executes.skip _)
  have hout : update v 5 (s 5)=
      update (update (update s 2 []) 3 []) 6 (lj++(b||a)::rj) := by
    funext j
    by_cases h0:j=0 <;> by_cases h2:j=2 <;> by_cases h3:j=3 <;>
      by_cases h5:j=5 <;> by_cases h6:j=6 <;>
      (try subst j) <;> simp_all [v,u,t]
  rw [hout] at hp
  have hb := Executes.seq he₂ hp
  have hd : Executes o
      (.branch (5:Fin 16) .skip
        (.seq (.cell 6 3 4 5 id) HomPhysicalSweep.popFlag)
        (.seq (.cell 6 3 4 5 (fun _=>true)) HomPhysicalSweep.popFlag))
      t (1+(5*lj.length+5+2))
      (update (update (update s 2 []) 3 []) 6 (lj++(b||a)::rj)) := by
    cases a
    · exact Executes.zero (w:=s 5) (by simp [t]) (by simpa only [Bool.or_false] using hb)
    · exact Executes.one (w:=s 5) (by simp [t]) (by simpa only [Bool.or_true] using hb)
  have hh := Executes.seq he₁ hd
  convert hh using 1
  omega

def bits (x:Fin n→Bool) : Word := List.ofFn x

def advance (drop force:Fin n→Bool) (r:Fin 2→Fin n) : Fin n→Bool :=
  update force (r 1) (force (r 1)||drop (r 0))

theorem bits_advance (drop force:Fin n→Bool) (r:Fin 2→Fin n) :
    bits (advance drop force r)=
      (bits force).set (r 1).val (force (r 1)||drop (r 0)) := by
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

theorem mark_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (drop force:Fin n→Bool) (r:Fin 2→Fin n)
    (hs:s 0=bits drop) (hf:s 6=bits force)
    (h₂:s 2=List.replicate (r 0).val true)
    (h₃:s 3=List.replicate (r 1).val true) (h₄:s 4=[]) :
    Executes o mark s (5*((r 0).val+(r 1).val)+13)
      (update (update (update s 2 []) 3 []) 6 (bits (advance drop force r))) := by
  have decomp (x:Fin n→Bool) (i:Fin n) :
      bits x=(bits x).take i.val++x i::(bits x).drop (i.val+1) := by
    have hi : i.val < (bits x).length := by simp [bits]
    have hd := List.drop_eq_getElem_cons hi
    have hv : (bits x)[i.val]=x i := by simp [bits]
    rw [hv] at hd
    rw [←hd]
    exact (List.take_append_drop i.val (bits x)).symm
  have he := mark_exec o s ((bits drop).take (r 0).val) ((bits drop).drop ((r 0).val+1))
    ((bits force).take (r 1).val) ((bits force).drop ((r 1).val+1)) (drop (r 0)) (force (r 1))
    (hs.trans (decomp drop (r 0))) (hf.trans (decomp force (r 1)))
    (by simpa [List.length_take,bits,Nat.min_eq_left (Nat.le_of_lt (r 0).isLt)] using h₂)
    (by simpa [List.length_take,bits,Nat.min_eq_left (Nat.le_of_lt (r 1).isLt)] using h₃) h₄
  rw [bits_advance]
  simpa [List.length_take,bits,Nat.min_eq_left (Nat.le_of_lt (r 0).isLt),
    Nat.min_eq_left (Nat.le_of_lt (r 1).isLt),
    List.set_eq_take_append_cons_drop,(r 1).isLt] using he


open HomPhysicalSweep.Undirected (swapRow)
def edgeAdvance (drop force:Fin n→Bool) (r:Fin 2→Fin n) : Fin n→Bool :=
  advance drop (advance drop force r) (swapRow r)

/-- One legal binary row, read in both directions without changing the original drop table. -/
def row : Block (Fin 16) :=
  .seq (.token 1 2 10) (.seq (.token 1 3 10)
    (.seq (.copy 2 12 14) (.seq (.copy 3 13 14)
      (.seq mark (.seq (.move 13 2) (.seq (.move 12 3) mark))))))

theorem row_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (drop force:Fin n→Bool) (r:Fin 2→Fin n) (tail:Word)
    (hs:s 0=bits drop) (hf:s 6=bits force) (hr:s 1=HomRelCode.rowCode r++tail)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o row s (21*((r 0).val+(r 1).val)+42)
      (update (update s 1 tail) 6 (bits (edgeAdvance drop force r))) := by
  let i:=(r 0).val
  let j:=(r 1).val
  let a:=update (update s 1 (unary j++tail)) 2 (List.replicate i true)
  let b:=update (update a 1 tail) 3 (List.replicate j true)
  let c:=update b 12 (List.replicate i true)
  let d:=update c 13 (List.replicate j true)
  let y:=advance drop force r
  let e:=update (update (update d 2 []) 3 []) 6 (bits y)
  let f:=update (update e 13 []) 2 (List.replicate j true)
  let g:=update (update f 12 []) 3 (List.replicate i true)
  have h₁:Executes o (.token (1:Fin 16) 2 10) s (4*i+5) a := by
    simpa [a,h₂,i,j] using token_exec (o:=o) (1:Fin 16) 2 10
      (by decide) (by decide) (by decide) i _ s
      (by simpa [HomGraphRowScan.rowCode_pair,List.append_assoc,i,j] using hr) h₁₀
  have h₂':Executes o (.token (1:Fin 16) 3 10) a (4*j+5) b := by
    simpa [a,b,h₃] using token_exec (o:=o) (1:Fin 16) 3 10
      (by decide) (by decide) (by decide) j tail a (by simp [a]) (by simp [a,h₁₀])
  have h₃':Executes o (.copy (2:Fin 16) 12 14) b (5*i+2) c := by
    simpa [c,b,a,h12] using copy_exec (o:=o) (2:Fin 16) 12 14
      (by decide) (by decide) (by decide) b (by simp [b,a,h14])
  have h₄':Executes o (.copy (3:Fin 16) 13 14) c (5*j+2) d := by
    simpa [d,c,b,a,h13] using copy_exec (o:=o) (3:Fin 16) 13 14
      (by decide) (by decide) (by decide) c (by simp [c,b,a,h14])
  have h₅:Executes o mark d (5*(i+j)+13) e := by
    exact mark_bits_exec o d drop force r
      (by simp [d,c,b,a,hs]) (by simp [d,c,b,a,hf])
      (by simp [d,c,b,a,i]) (by simp [d,c,b,j]) (by simp [d,c,b,a,h₄])
  have h₆:Executes o (.move (13:Fin 16) 2) e (2*j+1) f := by
    simpa [f,e,d,c,b,a] using move_exec (o:=o) (13:Fin 16) 2 (by decide)
      (List.replicate j true) e (by simp [e,d])
  have h₇:Executes o (.move (12:Fin 16) 3) f (2*i+1) g := by
    simpa [g,f,e,d,c,b,a] using move_exec (o:=o) (12:Fin 16) 3 (by decide)
      (List.replicate i true) f (by simp [f,e,d,c])
  have h₈:=mark_bits_exec o g drop y (swapRow r)
    (by simp [g,f,e,d,c,b,a,hs]) (by simp [g,f,e])
    (by simp [g,f,j]) (by simp [g,i]) (by simp [g,f,e,d,c,b,a,h₄])
  have hout:update (update (update g 2 []) 3 []) 6 (bits (edgeAdvance drop force r))=
      update (update s 1 tail) 6 (bits (edgeAdvance drop force r)) := by
    funext k
    fin_cases k <;> simp_all [g,f,e,d,c,b,a]
  change Executes o mark g _ (update (update (update g 2 []) 3 []) 6
    (bits (edgeAdvance drop force r))) at h₈
  rw [hout] at h₈
  have hh:=Executes.seq h₁ (Executes.seq h₂' (Executes.seq h₃'
    (Executes.seq h₄' (Executes.seq h₅ (Executes.seq h₆ (Executes.seq h₇ h₈))))))
  convert hh using 1
  simp only [HomPhysicalSweep.Undirected.swapRow_zero,HomPhysicalSweep.Undirected.swapRow_one]
  dsimp [i,j]
  omega

end HomPruneForceWord
