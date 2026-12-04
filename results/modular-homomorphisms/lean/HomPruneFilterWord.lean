import HomPruneForceWord

namespace HomPruneFilterWord
open HomHardness HomHardness.Blocks Function

def emit : Block (Fin 16) :=
  .seq (.move 12 7) (.seq (.push 7 false)
    (.seq (.move 13 7) (.seq (.push 7 false) (.push 9 true))))
def discard : Block (Fin 16) :=
  .seq (.erase 12) (.seq (.erase 13) (.seq .skip (.seq .skip .skip)))
def conflict : Block (Fin 16) :=
  .seq (.erase 12) (.seq (.erase 13) (.seq (.push 15 true) (.seq .skip .skip)))
def body (a b:Bool) : Block (Fin 16) :=
  if a then (if b then conflict else discard) else (if b then discard else emit)
def finish : Block (Fin 16) := .select2 5 body

def result (s:Store (Fin 16)) (i j:ℕ) (a b:Bool) : Store (Fin 16) :=
  let t:=update (update s 12 []) 13 []
  if a&&b then update t 15 (true::s 15)
  else if a||b then t
  else update (update t 7 ((unary i++unary j).reverse++s 7)) 9 (true::s 9)

theorem emit_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (i j:ℕ)
    (hi:s 12=List.replicate i true) (hj:s 13=List.replicate j true) :
    Executes o emit s (2*(i+j)+5) (result s i j false false) := by
  let a:=update (update s 12 []) 7 (List.replicate i true++s 7)
  let b:=update a 7 (false::a 7)
  let c:=update (update b 13 []) 7 (List.replicate j true++b 7)
  let d:=update c 7 (false::c 7)
  have h₁:Executes o (.move (12:Fin 16) 7) s (2*i+1) a := by
    simpa [a] using move_exec (o:=o) (12:Fin 16) 7 (by decide)
      (List.replicate i true) s hi
  have h₂:=Executes.push (o:=o) (7:Fin 16) false a
  change Executes o (.push (7:Fin 16) false) a 1 b at h₂
  have h₃:Executes o (.move (13:Fin 16) 7) b (2*j+1) c := by
    simpa [c] using move_exec (o:=o) (13:Fin 16) 7 (by decide)
      (List.replicate j true) b (by simp [b,a,hj])
  have h₄:=Executes.push (o:=o) (7:Fin 16) false c
  change Executes o (.push (7:Fin 16) false) c 1 d at h₄
  have h₅:=Executes.push (o:=o) (9:Fin 16) true d
  have hout:update d 9 (true::d 9)=result s i j false false := by
    funext k
    fin_cases k <;> simp_all [d,c,b,a,result,unary,List.reverse_append,List.append_assoc]
  rw [hout] at h₅
  have hh:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ h₅)))
  convert hh using 1
  omega

theorem discard_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (i j:ℕ)
    (hi:s 12=List.replicate i true) (hj:s 13=List.replicate j true) :
    Executes o discard s (2*(i+j)+5) (update (update s 12 []) 13 []) := by
  have h₁:=erase_exec (o:=o) (12:Fin 16) (List.replicate i true) s hi
  have h₂:=erase_exec (o:=o) (13:Fin 16) (List.replicate j true)
    (update s 12 []) (by simp [hj])
  have h₃:=Executes.seq (Executes.skip (o:=o) (update (update s 12 []) 13 []))
    (Executes.seq (Executes.skip _) (Executes.skip _))
  have hh:=Executes.seq h₁ (Executes.seq h₂ h₃)
  convert hh using 1
  simp [discard]
  omega

theorem conflict_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (i j:ℕ)
    (hi:s 12=List.replicate i true) (hj:s 13=List.replicate j true) :
    Executes o conflict s (2*(i+j)+5)
      (update (update (update s 12 []) 13 []) 15 (true::s 15)) := by
  have h₁:=erase_exec (o:=o) (12:Fin 16) (List.replicate i true) s hi
  have h₂:=erase_exec (o:=o) (13:Fin 16) (List.replicate j true)
    (update s 12 []) (by simp [hj])
  have h₃:=Executes.push (o:=o) (15:Fin 16) true (update (update s 12 []) 13 [])
  have h₄:=Executes.seq (Executes.skip (o:=o)
    (update (update (update s 12 []) 13 []) 15 (true::s 15))) (Executes.skip _)
  have hh:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))
  convert hh using 1
  simp [conflict]
  omega

theorem body_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (i j:ℕ) (a b:Bool)
    (hi:s 12=List.replicate i true) (hj:s 13=List.replicate j true) :
    Executes o (body a b) s (2*(i+j)+5) (result s i j a b) := by
  cases a <;> cases b
  · exact emit_exec o s i j hi hj
  · simpa [body,result] using discard_exec o s i j hi hj
  · simpa [body,result] using discard_exec o s i j hi hj
  · simpa [body,result] using conflict_exec o s i j hi hj

theorem finish_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (i j:ℕ) (a b:Bool)
    (tail:Word) (hi:s 12=List.replicate i true) (hj:s 13=List.replicate j true)
    (hf:s 5=b::a::tail) :
    Executes o finish s (2*(i+j)+7) (result (update s 5 tail) i j a b) := by
  have hh:=body_exec o (update s 5 tail) i j a b (by simp [hi]) (by simp [hj])
  have he:=select2_exec (5:Fin 16) body a b tail s _ _ hf hh
  convert he using 1
  omega

end HomPruneFilterWord
