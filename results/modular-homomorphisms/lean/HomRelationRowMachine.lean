import HomRowReplay

namespace HomHardness.Blocks
open Function HomHardness.TemplateMachine
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block
def consumeToken (src counter flag : T) : Block T :=
  .seq (.token src counter flag) (.erase counter)
def consumeRow (src counter flag : T) : ℕ → Block T
  | 0 => .skip
  | k+1 => .seq (.consumeToken src counter flag) (.consumeRow src counter flag k)
def replayClauses (loc : Fin 7 → T) (m : ℕ) : List (List ℕ) → Block T
  | [] => .skip
  | cs::rest => .seq (.replayClause loc m cs) (.replayClauses loc m rest)
def relationRow (loc : Fin 7 → T) (m k : ℕ) (bad : List (List ℕ)) : Block T :=
  .seq (.replayClauses loc m bad) (.consumeRow (loc 0) (loc 1) (loc 2) k)
end Block

def consumeCost (xs : List ℕ) : ℕ := (xs.map fun n => 6*n+6).sum+1

theorem consumeToken_exec (src counter flag : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (n : ℕ) (tail : Word) (s : Store T)
    (hs : s src=unary n++tail) (hc : s counter=[]) (hf : s flag=[]) :
    Executes o (.consumeToken src counter flag) s (6*n+6) (update s src tail) := by
  have h₁ := token_exec (o := o) src counter flag hsc hsf hcf n tail s hs hf
  simp only [hc,List.append_nil] at h₁
  have h₂ := erase_exec (o := o) counter (ones n) (update (update s src tail) counter (ones n)) (by simp)
  have hu : update (update (update s src tail) counter (ones n)) counter []=update s src tail := by
    rw [update_idem]
    have hz : (update s src tail) counter=[] := by simpa [Ne.symm hsc] using hc
    rw [←hz,update_eq_self]
  rw [hu] at h₂
  convert Executes.seq h₁ h₂ using 1; simp [ones]; omega

theorem consumeRow_exec (src counter flag : T)
    (hsc : src≠counter) (hsf : src≠flag) (hcf : counter≠flag)
    (xs : List ℕ) (tail : Word) (s : Store T)
    (hs : s src=rowWord xs++tail) (hc : s counter=[]) (hf : s flag=[]) :
    Executes o (.consumeRow src counter flag xs.length) s (consumeCost xs) (update s src tail) := by
  induction xs generalizing s with
  | nil =>
    have hh : s src=tail := by simpa [rowWord] using hs
    rw [←hh,update_eq_self]
    exact Executes.skip _
  | cons x xs ih =>
    have h₁ := consumeToken_exec (o := o) src counter flag hsc hsf hcf x (rowWord xs++tail) s
      (by simpa [rowWord,List.append_assoc] using hs) hc hf
    have h₂ := ih (update s src (rowWord xs++tail)) (by simp)
      (by simpa only [update_of_ne (Ne.symm hsc)] using hc)
      (by simpa only [update_of_ne (Ne.symm hsf)] using hf)
    rw [update_idem] at h₂
    simpa [Block.consumeRow,consumeCost] using Executes.seq h₁ h₂

def replayCost (m : ℕ) (xs : List ℕ) (tail : Word) : List (List ℕ) → ℕ
  | [] => 1
  | cs::rest => 5*(rowWord xs++tail).length+2+(cs.length+2+rowLitsCost m cs xs+
      (2*tail.length+1+(2*(rowWord xs++tail).length+1+(2*(rowWord xs++tail).length+1))))+
      replayCost m xs tail rest

def clausesWord (m : ℕ) (xs : List ℕ) (bad : List (List ℕ)) : Word :=
  bad.flatMap fun cs => unary cs.length++rowLitsWord m cs xs

theorem replayClauses_exec (loc : Fin 7 → T) (hinj : Function.Injective loc)
    (m : ℕ) (xs : List ℕ) (tail : Word) (bad : List (List ℕ))
    (hlen : ∀ cs∈bad, xs.length=cs.length) (s : Store T)
    (hs : s (loc 0)=rowWord xs++tail)
    (hc : s (loc 1)=[]) (hf : s (loc 2)=[]) (hd : s (loc 3)=[])
    (hsv : s (loc 5)=[]) (ht : s (loc 6)=[]) :
    Executes o (.replayClauses loc m bad) s (replayCost m xs tail bad)
      (update s (loc 4) ((clausesWord m xs bad).reverse++s (loc 4))) := by
  have hn (i j : Fin 7) (h : i≠j) : loc i≠loc j := fun e => h (hinj e)
  induction bad generalizing s with
  | nil =>
    simp only [clausesWord,List.flatMap_nil,List.reverse_nil,List.nil_append,update_eq_self]
    exact Executes.skip _
  | cons cs rest ih =>
    have h₁ := replayClause_exec (o := o) loc hinj m cs xs (hlen cs (by simp)) tail s hs hc hf hd hsv ht
    let s' := update s (loc 4) ((unary cs.length++rowLitsWord m cs xs).reverse++s (loc 4))
    have h₂ := ih (fun z hz => hlen z (by simp [hz])) s'
      (by simpa only [s',update_of_ne (hn 0 4 (by decide))] using hs)
      (by simpa only [s',update_of_ne (hn 1 4 (by decide))] using hc)
      (by simpa only [s',update_of_ne (hn 2 4 (by decide))] using hf)
      (by simpa only [s',update_of_ne (hn 3 4 (by decide))] using hd)
      (by simpa only [s',update_of_ne (hn 5 4 (by decide))] using hsv)
      (by simpa only [s',update_of_ne (hn 6 4 (by decide))] using ht)
    have he := Executes.seq h₁ h₂
    simpa [Block.replayClauses,replayCost,clausesWord,s',List.reverse_append,List.append_assoc] using he

theorem relationRow_exec (loc : Fin 7 → T) (hinj : Function.Injective loc)
    (m : ℕ) (xs : List ℕ) (tail : Word) (bad : List (List ℕ))
    (hlen : ∀ cs∈bad, xs.length=cs.length) (s : Store T)
    (hs : s (loc 0)=rowWord xs++tail)
    (hc : s (loc 1)=[]) (hf : s (loc 2)=[]) (hd : s (loc 3)=[])
    (hsv : s (loc 5)=[]) (ht : s (loc 6)=[]) :
    Executes o (.relationRow loc m xs.length bad) s
      (replayCost m xs tail bad+consumeCost xs)
      (update (update s (loc 0) tail) (loc 4) ((clausesWord m xs bad).reverse++s (loc 4))) := by
  have hn (i j : Fin 7) (h : i≠j) : loc i≠loc j := fun e => h (hinj e)
  have h₁ := replayClauses_exec (o := o) loc hinj m xs tail bad hlen s hs hc hf hd hsv ht
  let s' := update s (loc 4) ((clausesWord m xs bad).reverse++s (loc 4))
  have h₂ := consumeRow_exec (o := o) (loc 0) (loc 1) (loc 2)
    (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 1 2 (by decide)) xs tail s'
    (by simpa only [s',update_of_ne (hn 0 4 (by decide))] using hs)
    (by simpa only [s',update_of_ne (hn 1 4 (by decide))] using hc)
    (by simpa only [s',update_of_ne (hn 2 4 (by decide))] using hf)
  have he := Executes.seq h₁ h₂
  simpa only [Block.relationRow,s',update_comm (hn 4 0 (by decide))] using he

end HomHardness.Blocks
#print axioms HomHardness.Blocks.relationRow_exec
