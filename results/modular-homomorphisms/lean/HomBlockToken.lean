import HomBlockWords

namespace HomHardness.Blocks
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

theorem token_loop_exec (src dst flag : T) (hsd : src≠dst) (hsf : src≠flag) (hdf : dst≠flag)
    (n : ℕ) (tail : Word) (s : Store T) (hs : s src=unary n ++ tail)
    (hf : s flag=[true]) :
    Executes o (.tokenLoop src dst flag) s (4*n+4)
      (update (update (update s src tail) dst (List.replicate n true ++ s dst)) flag []) := by
  induction n generalizing s with
  | zero =>
    let s₀ := update s flag []
    let s₁ := update s₀ src tail
    have hsrc : s₀ src = false :: tail := by simpa [s₀,hsf,unary] using hs
    have he : s₁ flag=[] := by simp [s₁,s₀,Ne.symm hsf]
    have hpop := Executes.zero (o := o) (a := Block.skip)
      (c := Block.seq (.push dst true) (.push flag true)) hsrc
      (Executes.skip (update s₀ src tail))
    have hbody := Executes.loopOne (o := o) (a := Block.skip) hf hpop
      (Executes.done he)
    have hout : update (update (update s src tail) dst (List.replicate 0 true ++ s dst))
        flag [] = s₁ := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=dst <;> by_cases hc : j=flag <;>
        (try subst j) <;> simp_all [s₁,s₀,Ne.symm hsd,Ne.symm hsf,Ne.symm hdf]
    rw [hout]
    exact hbody
  | succ n ih =>
    let s₀ := update s flag []
    let s₁ := update s₀ src (unary n ++ tail)
    let s₂ := update s₁ dst (true :: s dst)
    let s₃ := update s₂ flag [true]
    have hsrc : s₀ src = true :: (unary n ++ tail) := by
      simpa [s₀,hsf,unary,List.replicate_succ] using hs
    have hd : s₁ dst=s dst := by simp [s₁,s₀,Ne.symm hsd,hdf]
    have hflag : s₂ flag=[] := by simp [s₂,s₁,s₀,Ne.symm hsf,Ne.symm hdf]
    have hpush₁ := Executes.push (o := o) dst true s₁
    rw [hd] at hpush₁
    have hpush₂ := Executes.push (o := o) flag true s₂
    rw [hflag] at hpush₂
    have hpop := Executes.one (a := Block.skip) (b := Block.skip) hsrc
      (Executes.seq hpush₁ hpush₂)
    have hrec := ih s₃ (by simp [s₃,s₂,s₁,hsd,hsf]) (by simp [s₃])
    have hh := Executes.loopOne (a := Block.skip) hf hpop hrec
    have hout : update (update (update s₃ src tail) dst (List.replicate n true ++ s₃ dst)) flag [] =
        update (update (update s src tail) dst (List.replicate (n+1) true ++ s dst)) flag [] := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=dst <;> by_cases hc : j=flag <;>
        (try subst j) <;> simp_all [s₃,s₂,s₁,s₀,Ne.symm hsd,Ne.symm hsf,Ne.symm hdf,
          List.replicate_succ',List.append_assoc]
    rw [← hout]
    convert hh using 1
    omega

/-- Exact primitive cost including both delimiter consumption and the restored empty flag. -/
theorem token_exec (src dst flag : T) (hsd : src≠dst) (hsf : src≠flag) (hdf : dst≠flag)
    (n : ℕ) (tail : Word) (s : Store T) (hs : s src=unary n ++ tail) (hf : s flag=[]) :
    Executes o (.token src dst flag) s (4*n+5)
      (update (update s src tail) dst (List.replicate n true ++ s dst)) := by
  let s' := update s flag [true]
  have hi := Executes.push (o := o) flag true s
  rw [hf] at hi
  have ht := token_loop_exec (o := o) src dst flag hsd hsf hdf n tail s'
    (by simpa [s',hsf] using hs) (by simp [s'])
  have hout : update (update (update s' src tail) dst (List.replicate n true ++ s' dst)) flag [] =
      update (update s src tail) dst (List.replicate n true ++ s dst) := by
    funext j
    by_cases ha : j=src <;> by_cases hb : j=dst <;> by_cases hc : j=flag <;>
      (try subst j) <;> simp_all [s',Ne.symm hsd,Ne.symm hsf,Ne.symm hdf]
  rw [← hout]
  have he := Executes.seq hi ht
  convert he using 1
  omega

end HomHardness.Blocks

#print axioms HomHardness.Blocks.token_exec
