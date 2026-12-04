import HomParityRows
set_option maxRecDepth 4096
namespace HomPhysicalParity
open HomHardness HomHardness.Blocks Function HomPhysicalSweep
def doubleDrainN : Block (Fin 16) := .loop 12 .skip (.seq (.push 11 true) (.push 11 true))

theorem doubleDrainN_exec (o:Word→Option ℕ) (k:ℕ) (s:Store (Fin 16))
    (hc:s 12=List.replicate k true) :
    Executes o doubleDrainN s (3*k+1)
      (update (update s 12 []) 11 (List.replicate (2*k) true++s 11)) := by
  induction k generalizing s with
  | zero =>
    have hout:update (update s 12 []) 11 (s 11)=s := by simp only [List.replicate_zero] at hc; rw [←hc]; simp
    simpa [doubleDrainN,hout] using (Executes.done (o:=o)
      (a:=Block.skip) (b:=Block.seq (.push 11 true) (.push 11 true)) hc)
  | succ k ih =>
    let a:=update s 12 (List.replicate k true)
    let b:=update a 11 (true::s 11)
    let c:=update b 11 (true::true::s 11)
    have h₁:Executes o (.push (11:Fin 16) true) a 1 b := by
      simpa [b,a] using Executes.push (o:=o) (11:Fin 16) true a
    have h₂:Executes o (.push (11:Fin 16) true) b 1 c := by
      simpa [c,b] using Executes.push (o:=o) (11:Fin 16) true b
    have hr:=ih c (by simp [c,b,a])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.replicate_succ] using hc) (Executes.seq h₁ h₂) hr
    have hout:update (update c 12 []) 11 (List.replicate (2*k) true++c 11)=
        update (update s 12 []) 11 (List.replicate (2*(k+1)) true++s 11) := by
      funext j
      fin_cases j <;> simp [c,b,a,Nat.mul_add,List.replicate_add,List.append_assoc]
    rw [hout] at he
    convert he using 1; omega

def doubleN : Block (Fin 16) :=
  .seq (.copy 11 12 8) (.seq (.erase 11) doubleDrainN)

theorem doubleN_exec (o:Word→Option ℕ) (n:ℕ) (s:Store (Fin 16))
    (hn:s 11=List.replicate n true) (h12:s 12=[]) (h8:s 8=[]) :
    Executes o doubleN s (10*n+4) (update s 11 (List.replicate (2*n) true)) := by
  let a:=update s 12 (List.replicate n true)
  let b:=update a 11 []
  have h₁:Executes o (.copy (11:Fin 16) 12 8) s (5*n+2) a := by
    simpa [a,hn,h12] using copy_exec (o:=o) (11:Fin 16) 12 8
      (by decide) (by decide) (by decide) s h8
  have h₂:Executes o (.erase (11:Fin 16)) a (2*n+1) b := by
    simpa [b,a] using erase_exec (o:=o) (11:Fin 16) (List.replicate n true) a (by simp [a,hn])
  have h₃:=doubleDrainN_exec o n b (by simp [b,a])
  have hout:update (update b 12 []) 11 (List.replicate (2*n) true++b 11)=
      update s 11 (List.replicate (2*n) true) := by
    funext k; fin_cases k <;> simp [b,a,h12]
  rw [hout] at h₃
  convert Executes.seq h₁ (Executes.seq h₂ h₃) using 1
  omega

def rootInit : Block (Fin 16) :=
  .seq (.copy 11 2 8) (.seq falseFill
    (.seq (.copy 15 3 8) (.seq (.cell 0 3 4 5 (fun _=>true)) popFlag)))

theorem rootWord (a:Fin n) :
    List.replicate a.val false++true::List.replicate (n-a.val-1) false=bits (rootBits a) := by
  apply List.ext_getElem
  · simp [bits]; omega
  · intro k hk hl
    simp only [List.length_append,List.length_replicate,List.length_cons] at hk
    simp only [bits,List.getElem_ofFn,rootBits,Fin.ext_iff]
    by_cases h:k<a.val
    · rw [List.getElem_append_left (by simpa using h)]
      simp [show a.val≠k by omega]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
      by_cases he:k=a.val
      · subst k; simp
      · have hp:k-a.val=(k-a.val-1)+1 := by omega
        simp only [List.length_replicate]
        have hh:∀q (hq:q+1<(true::List.replicate (n-a.val-1) false).length),
            (true::List.replicate (n-a.val-1) false)[q+1]=false := by
          intro q hq; simp
        have hx:=hh (k-a.val-1) (by simp; omega)
        simpa only [←hp,show (a.val=k)=False by simp [show a.val≠k by omega],decide_false] using hx

theorem rootInit_exec (o:Word→Option ℕ) (a:Fin n) (s:Store (Fin 16))
    (hn:s 11=List.replicate n true) (ha:s 15=List.replicate a.val true)
    (h0:s 0=[]) (h2:s 2=[]) (h3:s 3=[]) (h4:s 4=[]) (h8:s 8=[]) :
    Executes o rootInit s (7*n+10*a.val+12)
      (update s 0 (bits (rootBits a))) := by
  let b:=update s 2 (List.replicate n true)
  let c:=update (update b 2 []) 0 (List.replicate n false)
  let d:=update c 3 (List.replicate a.val true)
  let w:=List.replicate a.val false++true::List.replicate (n-a.val-1) false
  let e:=update (update (update d 3 []) 0 w) 5 (false::s 5)
  have h₁:Executes o (.copy (11:Fin 16) 2 8) s (5*n+2) b := by
    simpa [b,hn,h2] using copy_exec (o:=o) (11:Fin 16) 2 8
      (by decide) (by decide) (by decide) s h8
  have h₂:Executes o falseFill b (2*n+1) c := by
    simpa [c,b,h0] using falseFill_exec o n b (by simp [b])
  have h₃:Executes o (.copy (15:Fin 16) 3 8) c (5*a.val+2) d := by
    simpa [d,c,b,h3,ha] using copy_exec (o:=o) (15:Fin 16) 3 8
      (by decide) (by decide) (by decide) c (by simp [c,b,h8])
  have hw:List.replicate n false=
      List.replicate a.val false++false::List.replicate (n-a.val-1) false := by
    rw [←List.replicate_succ,←List.replicate_add]; congr 1; omega
  have h₄:Executes o (.cell (0:Fin 16) 3 4 5 (fun _=>true)) d (5*a.val+5) e := by
    simpa [e,w,d,c,b] using cell_exec (o:=o) (0:Fin 16) 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _=>true) (List.replicate a.val false) (List.replicate (n-a.val-1) false)
      false d (by simpa [d,c] using hw) (by simp [d]) (by simp [d,c,b,h4])
  have h₅:Executes o popFlag e 2 (update e 5 (s 5)) :=
    Executes.zero (by simp [e]) (Executes.skip _)
  have hout:update e 5 (s 5)=update s 0 (bits (rootBits a)) := by
    rw [←rootWord a]
    funext k; fin_cases k <;> simp [e,d,c,b,w,h2,h3]
  rw [hout] at h₅
  convert Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ h₅))) using 1
  omega
end HomPhysicalParity
#print axioms HomPhysicalParity.rootInit_exec
