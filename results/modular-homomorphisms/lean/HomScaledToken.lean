import HomTemplateMachine

namespace HomHardness.Blocks
open Function HomHardness.TemplateMachine
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block
/-- Destructively multiply a clean unary counter by a fixed constant. -/
def scale (src dst : T) (m : ℕ) : Block T := .loop src .skip (.literal dst (ones m))
def scaledToken (src counter flag dst : T) (m : ℕ) : Block T :=
  .seq (.token src counter flag) (.scale counter dst m)
end Block

theorem scale_exec (src dst : T) (hsd : src≠dst) (m n : ℕ) (s : Store T) (hs : s src=ones n) :
    Executes o (.scale src dst m) s ((m+2)*n+1)
      (update (update s src []) dst (ones (n*m) ++ s dst)) := by
  induction n generalizing s with
  | zero =>
    have hu : update (update s src []) dst (ones (0*m) ++ s dst)=s := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=dst <;> (try subst j) <;> simp_all
    rw [hu]
    exact Executes.done (o := o) (a := Block.skip) (b := Block.literal dst (ones m)) hs
  | succ n ih =>
    let s' := update (update s src (ones n)) dst (ones m ++ s dst)
    have hd : (update s src (ones n)) dst=s dst := by simp [Ne.symm hsd]
    have hbody := literal_exec (o := o) (update s src (ones n)) dst (ones m)
    simp only [ones_len,hd] at hbody
    have hr := ih s' (by simp [s',hsd])
    have hout : update (update s' src []) dst (ones (n*m) ++ s' dst) =
        update (update s src []) dst (ones ((n+1)*m) ++ s dst) := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=dst <;> (try subst j) <;>
        simp_all [s',← List.append_assoc,Nat.succ_mul]
    rw [hout] at hr
    have he := Executes.loopOne (o := o) (a := Block.skip)
      (by simpa only [ones_succ] using hs) hbody hr
    convert he using 1
    simp only [Nat.mul_add,Nat.mul_one]
    omega

theorem scaledToken_exec (src counter flag dst : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (hcd : counter≠dst) (m n : ℕ) (tail : Word) (s : Store T)
    (hs : s src=unary n++tail) (hc : s counter=[]) (hf : s flag=[]) :
    Executes o (.scaledToken src counter flag dst m) s (4*n+5+((m+2)*n+1))
      (update (update s src tail) dst
        (ones (n*m) ++ (update s src tail) dst)) := by
  have ht := token_exec (o := o) src counter flag hsc hsf hcf n tail s hs hf
  simp only [hc,List.append_nil] at ht
  have hscale := scale_exec (o := o) counter dst hcd m n
    (update (update s src tail) counter (ones n)) (by simp)
  have he := Executes.seq ht hscale
  have hu : update (update (update (update s src tail) counter (ones n)) counter []) dst
      (ones (n*m) ++ (update (update s src tail) counter (ones n)) dst) =
      update (update s src tail) dst (ones (n*m) ++ (update s src tail) dst) := by
    simp only [update_idem,update_of_ne (Ne.symm hcd)]
    have hc' : (update s src tail) counter=[] := by simpa only [update_of_ne (Ne.symm hsc)] using hc
    rw [← hc',update_eq_self]
  rw [hu] at he
  exact he


namespace Block
/-- Consume a source vertex token and emit the signed literal at m*x+c, in the
reversed-output convention. The temporary unary counter is returned empty. -/
def indexedLiteral (src counter flag dst out : T) (m c : ℕ) (sign : Bool) : Block T :=
  .seq (.scaledToken src counter flag dst m) (.seq (.move dst out)
    (.seq (.literal out (ones c)) (.seq (.push out false) (.push out sign))))
end Block

theorem indexedLiteral_exec (src counter flag dst out : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (hcd : counter≠dst) (hsd : src≠dst) (hdo : dst≠out) (hso : src≠out)
    (m n c : ℕ) (sign : Bool) (tail : Word) (s : Store T)
    (hs : s src=unary n++tail) (hc : s counter=[]) (hf : s flag=[]) (hd : s dst=[]) :
    Executes o (.indexedLiteral src counter flag dst out m c sign) s
      (4*n+5+((m+2)*n+1)+(2*(n*m)+1+(c+1+(1+1))))
      (update (update s src tail) out
        ((unary (n*m+c)++[sign]).reverse ++ s out)) := by
  let s₀ := update s src tail
  have hd₀ : s₀ dst=[] := by simpa [s₀,Ne.symm hsd] using hd
  have ho₀ : s₀ out=s out := by simp [s₀,Ne.symm hso]
  have ht := scaledToken_exec (o := o) src counter flag dst hsc hsf hcf hcd m n tail s hs hc hf
  change Executes o _ s _ (update s₀ dst (ones (n*m) ++ s₀ dst)) at ht
  rw [hd₀,List.append_nil] at ht
  have hm := move_exec (o := o) dst out hdo (ones (n*m)) (update s₀ dst (ones (n*m))) (by simp)
  have hu : update (update s₀ dst (ones (n*m))) dst []=s₀ := by
    rw [update_idem,← hd₀,update_eq_self]
  simp only [ones_len,ones_rev,hu,update_of_ne (Ne.symm hdo),ho₀] at hm
  have hl := literal_exec (o := o) (update s₀ out (ones (n*m)++s out)) out (ones c)
  simp only [ones_len,update_self,update_idem] at hl
  have hp₁ := Executes.push (o := o) out false (update s₀ out (ones c++(ones (n*m)++s out)))
  simp only [update_self,update_idem] at hp₁
  have hp₂ := Executes.push (o := o) out sign (update s₀ out (false::(ones c++(ones (n*m)++s out))))
  simp only [update_self,update_idem] at hp₂
  have he := Executes.seq ht (Executes.seq hm (Executes.seq hl (Executes.seq hp₁ hp₂)))
  convert he using 1
  have hw : ones c++(ones (n*m)++s out)=ones (n*m+c)++s out := by
    rw [← List.append_assoc,ones_add,Nat.add_comm c (n*m)]
  simp only [unary,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_replicate,List.singleton_append,List.append_assoc]
  rw [hw]
  rfl

end HomHardness.Blocks


#print axioms HomHardness.Blocks.scaledToken_exec
