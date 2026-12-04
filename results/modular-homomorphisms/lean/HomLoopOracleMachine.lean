import HomSimpleLoopScan

namespace HomLoopScan
open HomHardness HomHardness.Blocks Function R
variable {o : Word → Option ℕ}

def dataWord (n : ℕ) (es : List (ℕ × ℕ)) : Word :=
  unary n ++ (unary es.length ++ es.flatMap entry)

def prepare : Block R :=
  .seq (.seq (.copy src saved flag) (.token src left flag)) (.seq (.erase left) (.token src rows flag))

def prepareCost (n : ℕ) (es : List (ℕ × ℕ)) :=
  (5*(dataWord n es).length+2+(4*n+5))+(2*n+1+(4*es.length+5))

theorem prepare_exec (n : ℕ) (es : List (ℕ × ℕ)) :
    Executes o prepare (update (fun _ => []) src (dataWord n es)) (prepareCost n es)
      (st (es.flatMap entry) es.length 0 [] 0 (dataWord n es)) := by
  let w := dataWord n es
  let t := es.flatMap entry
  let start : Store R := update (fun _ => []) src w
  have hc := copy_exec (o:=o) src saved flag (by decide) (by decide) (by decide) start rfl
  have hu : update start saved (start src ++ start saved)=st w 0 0 [] 0 w := by
    funext i; cases i <;> simp [start,st,Function.update]
  rw [hu] at hc
  let u := st w 0 0 [] 0 w
  have ha := token_exec (o:=o) src left flag (by decide) (by decide) (by decide) n
    (unary es.length++t) u rfl rfl
  have hua : update (update u src (unary es.length++t)) left (ones n++u left)=
      st (unary es.length++t) 0 n [] 0 w := by
    funext i; cases i <;> simp [u,st,Function.update]
  rw [hua] at ha
  have he := erase_exec (o:=o) left (ones n) (st (unary es.length++t) 0 n [] 0 w) rfl
  have hue : update (st (unary es.length++t) 0 n [] 0 w) left []=st (unary es.length++t) 0 0 [] 0 w := by
    funext i; cases i <;> rfl
  rw [hue] at he
  let v := st (unary es.length++t) 0 0 [] 0 w
  have hb := token_exec (o:=o) src rows flag (by decide) (by decide) (by decide) es.length t v rfl rfl
  have hub : update (update v src t) rows (ones es.length++v rows)=st t es.length 0 [] 0 w := by
    funext i; cases i <;> simp [v,st,Function.update]
  rw [hub] at hb
  simpa only [ones,List.length_replicate] using Executes.seq (Executes.seq hc ha) (Executes.seq he hb)

/-- The simplest answer register is the previously empty source stack. Reverse transfer
does not preserve unary, so the successful query is copied there without reversing. -/
def solver : Block R :=
  .seq (.seq prepare scan)
    (.branch found (.seq (.query saved) (.copy saved src flag)) .skip (.push src false))

theorem solve (n : ℕ) (es : List (ℕ × ℕ)) (q b : ℕ) (hqb : q ≤ b)
    (legal : count es=0 → o (dataWord n es)=some q) (loop : count es≠0 → q=0) :
    (solver.machine src src).execute o ((5*b+51)*(1+(dataWord n es).length)) (dataWord n es)=
      some (unary q) := by
  let w := dataWord n es
  have prep := prepare_exec (o:=o) n es
  have seen := scan_exec (o:=o) es 0 w
  simp only [Nat.zero_add] at seen
  have pre := Executes.seq prep seen
  have hlen : w.length=n+1+(es.length+1+(es.flatMap entry).length) := by simp [w,dataWord,unary]; omega
  have hbase := scanCost_le es
  have bound : prepareCost n es+scanCost es + (5*b+12) ≤
      (5*b+51)*(1+w.length) := by
    change (5*w.length+2+(4*n+5))+(2*n+1+(4*es.length+5))+scanCost es+(5*b+12) ≤ _
    rw [Nat.mul_add,Nat.mul_one]
    have hh : 51*w.length ≤ (5*b+51)*w.length := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hz : count es=0
  · rw [hz] at pre
    let start := st [] 0 0 [] 0 w
    have ha := Executes.query (o:=o) saved start q (legal hz)
    let u := update start saved (unary q)
    have hc := copy_exec (o:=o) saved src flag (by decide) (by decide) (by decide) u rfl
    have he := Executes.empty (b:=Block.skip) (c:=Block.push src false)
      (show start found=[] from rfl) (Executes.seq ha hc)
    have hm := (Executes.seq pre he).machine (out:=src)
    have hv : update u src (u saved++u src) src=unary q := by simp [u,start,st,Function.update]
    rw [hv] at hm
    have hf : prepareCost n es+scanCost es+
        (1+(1+(5*(u saved).length+2)))+1 ≤ (5*b+51)*(1+w.length) := by
      simp only [u,Function.update_self,unary,List.length_append,List.length_replicate,List.length_cons,
        List.length_nil]
      omega
    have hh := (solver.machine src src).execute_mono o _ ((5*b+51)*(1+w.length)-(prepareCost n es+scanCost es+(1+(1+(5*(u saved).length+2)))+1)) w _ hm
    rw [Nat.add_sub_of_le hf] at hh
    exact hh
  · obtain ⟨z,hz'⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hz'] at pre
    let start := st [] 0 0 [] (z+1) w
    have ht : start found=true :: ones z := List.replicate_succ ..
    have hp := Executes.push (o:=o) src false (update start found (ones z))
    have he := Executes.one (a:=Block.seq (.query saved) (.copy saved src flag))
      (b:=Block.skip) ht hp
    have hm := (Executes.seq pre he).machine (out:=src)
    have hv : update (update start found (ones z)) src (false::update start found (ones z) src) src=unary q := by
      rw [loop hz]; rfl
    rw [hv] at hm
    have hf : prepareCost n es+scanCost es+(1+1)+1 ≤ (5*b+51)*(1+w.length) := by omega
    have hh := (solver.machine src src).execute_mono o _ ((5*b+51)*(1+w.length)-(prepareCost n es+scanCost es+(1+1)+1)) w _ hm
    rw [Nat.add_sub_of_le hf] at hh
    exact hh

end HomLoopScan
#print axioms HomLoopScan.solve
