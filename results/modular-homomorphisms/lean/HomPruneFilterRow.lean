import HomPruneFilterWord

namespace HomPruneFilterWord
open HomHardness HomHardness.Blocks Function

def choose : Block (Fin 16) :=
  .seq (.cell 0 2 4 5 id) (.seq (.cell 0 3 4 5 id) finish)

theorem choose_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (w li ri lj rj:Word) (a b:Bool)
    (hi:w=li++a::ri) (hj:w=lj++b::rj) (hs:s 0=w)
    (h₂:s 2=List.replicate li.length true) (h₃:s 3=List.replicate lj.length true)
    (h12:s 12=List.replicate li.length true) (h13:s 13=List.replicate lj.length true)
    (h₄:s 4=[]) :
    Executes o choose s (7*(li.length+lj.length)+17)
      (result (update (update s 2 []) 3 []) li.length lj.length a b) := by
  let t:=update (update (update s 2 []) 0 w) 5 (a::s 5)
  let u:=update (update (update t 3 []) 0 w) 5 (b::t 5)
  have h₁:Executes o (.cell (0:Fin 16) 2 4 5 id) s (5*li.length+5) t := by
    simpa only [id_eq,←hi] using cell_exec (o:=o) (0:Fin 16) 2 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      id li ri a s (hs.trans hi) h₂ h₄
  have h₂':Executes o (.cell (0:Fin 16) 3 4 5 id) t (5*lj.length+5) u := by
    simpa only [id_eq,←hj] using cell_exec (o:=o) (0:Fin 16) 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      id lj rj b t (by simp [t,hj]) (by simp [t,h₃]) (by simp [t,h₄])
  have h₃':=finish_exec o u li.length lj.length a b (s 5)
    (by simp [u,t,h12]) (by simp [u,t,h13]) (by simp [u,t])
  have hout:update u 5 (s 5)=update (update s 2 []) 3 [] := by
    funext k
    by_cases h0:k=0 <;> by_cases h2:k=2 <;> by_cases h3:k=3 <;> by_cases h5:k=5 <;>
      (try subst k) <;> simp_all [u,t]
  rw [hout] at h₃'
  have hh:=Executes.seq h₁ (Executes.seq h₂' h₃')
  convert hh using 1
  omega

open HomPruneForceWord (bits)
theorem choose_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (drop:Fin n→Bool) (r:Fin 2→Fin n) (hs:s 0=bits drop)
    (h₂:s 2=List.replicate (r 0).val true) (h₃:s 3=List.replicate (r 1).val true)
    (h12:s 12=List.replicate (r 0).val true) (h13:s 13=List.replicate (r 1).val true)
    (h₄:s 4=[]) :
    Executes o choose s (7*((r 0).val+(r 1).val)+17)
      (result (update (update s 2 []) 3 []) (r 0).val (r 1).val (drop (r 0)) (drop (r 1))) := by
  have decomp (i:Fin n) :
      bits drop=(bits drop).take i.val++drop i::(bits drop).drop (i.val+1) := by
    have hi:i.val<(bits drop).length:=by simp [bits]
    have hd:=List.drop_eq_getElem_cons hi
    have hv:(bits drop)[i.val]=drop i:=by simp [bits]
    rw [hv] at hd
    rw [←hd]
    exact (List.take_append_drop i.val (bits drop)).symm
  have he:=choose_exec o s (bits drop) ((bits drop).take (r 0).val)
    ((bits drop).drop ((r 0).val+1)) ((bits drop).take (r 1).val)
    ((bits drop).drop ((r 1).val+1)) (drop (r 0)) (drop (r 1))
    (decomp (r 0)) (decomp (r 1)) hs
    (by simpa [bits,List.length_take,Nat.min_eq_left (Nat.le_of_lt (r 0).isLt)] using h₂)
    (by simpa [bits,List.length_take,Nat.min_eq_left (Nat.le_of_lt (r 1).isLt)] using h₃)
    (by simpa [bits,List.length_take,Nat.min_eq_left (Nat.le_of_lt (r 0).isLt)] using h12)
    (by simpa [bits,List.length_take,Nat.min_eq_left (Nat.le_of_lt (r 1).isLt)] using h13) h₄
  simpa [bits,List.length_take,Nat.min_eq_left (Nat.le_of_lt (r 0).isLt),
    Nat.min_eq_left (Nat.le_of_lt (r 1).isLt)] using he

def row : Block (Fin 16) :=
  .seq (.token 1 2 10) (.seq (.token 1 3 10)
    (.seq (.copy 2 12 14) (.seq (.copy 3 13 14)
      choose)))

theorem row_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (drop:Fin n→Bool) (r:Fin 2→Fin n) (tail:Word)
    (hs:s 0=bits drop) (hr:s 1=HomRelCode.rowCode r++tail)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o row s (16*((r 0).val+(r 1).val)+31)
      (result (update s 1 tail) (r 0).val (r 1).val (drop (r 0)) (drop (r 1))) := by
  let i:=(r 0).val
  let j:=(r 1).val
  let a:=update (update s 1 (unary j++tail)) 2 (List.replicate i true)
  let b:=update (update a 1 tail) 3 (List.replicate j true)
  let c:=update b 12 (List.replicate i true)
  let d:=update c 13 (List.replicate j true)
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
  have h₅:=choose_bits_exec o d drop r
    (by simp [d,c,b,a,hs]) (by simp [d,c,b,a,i]) (by simp [d,c,b,j])
    (by simp [d,c,b,a,i]) (by simp [d,c,b,j]) (by simp [d,c,b,a,h₄])
  have hout:result (update (update d 2 []) 3 []) i j (drop (r 0)) (drop (r 1))=
      result (update s 1 tail) i j (drop (r 0)) (drop (r 1)) := by
    unfold result
    split <;> (try split) <;> funext k <;> fin_cases k <;>
      simp_all [d,c,b,a]
  change Executes o choose d _
    (result (update (update d 2 []) 3 []) i j (drop (r 0)) (drop (r 1))) at h₅
  rw [hout] at h₅
  have hh:=Executes.seq h₁ (Executes.seq h₂' (Executes.seq h₃' (Executes.seq h₄' h₅)))
  convert hh using 1
  dsimp [i,j]
  omega

end HomPruneFilterWord
