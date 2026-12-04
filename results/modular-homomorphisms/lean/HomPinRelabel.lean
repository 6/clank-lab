import HomRelCode
import HomBlockToken
import HomOperational
import HomBlockFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace HomPinRelabel
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function
abbrev T := Fin 7
/-- source=0, header=1, reversed output=2, rows=3, token=4, temporary=5, flag=6. -/
def copyToken (d:T) : Block T :=
 .seq (.token 0 d 6) (.seq (.copy d 2 5) (.literal 2 [false]))
theorem copyToken_exec (o:Word→Option ℕ) (d:T) (hd0:d≠0) (hd2:d≠2)
 (hd5:d≠5) (hd6:d≠6) (n:ℕ) (tail:Word) (s:Store T)
 (hs:s 0=unary n++tail) (hd:s d=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o (copyToken d) s (9*n+9)
 (update (update (update s 0 tail) d (List.replicate n true)) 2
  ((unary n).reverse++s 2)) := by
 let a := update (update s 0 tail) d (List.replicate n true)
 have h₁ : Executes o (.token (0:T) d 6) s (4*n+5) a := by
  simpa [a,hd] using token_exec (o:=o) (0:T) d 6 (Ne.symm hd0) (by decide) hd6 n tail s hs hf
 have h₂ := copy_exec (o:=o) d (2:T) 5 hd2 hd5 (by decide) a (by simp [a,Ne.symm hd5,ht])
 have h₃ := literal_exec (o:=o) (update a 2 (a d++a 2)) (2:T) [false]
 have he := Executes.seq h₁ (Executes.seq h₂ h₃)
 convert he using 1 <;> simp [copyToken,a,Ne.symm hd2,unary,List.reverse_append,List.reverse_replicate] <;> omega

def one : Block T := .seq (copyToken 4) (.erase 4)
theorem one_exec (o:Word→Option ℕ) (n:ℕ) (tail:Word) (s:Store T)
 (hs:s 0=unary n++tail) (hd:s 4=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o one s (11*n+10)
  (update (update s 0 tail) 2 ((unary n).reverse++s 2)) := by
 have h₁ := copyToken_exec o 4 (by decide) (by decide) (by decide) (by decide) n tail s hs hd ht hf
 let a := update (update (update s 0 tail) 4 (List.replicate n true)) 2 ((unary n).reverse++s 2)
 have h₂ := erase_exec (o:=o) (4:T) (List.replicate n true) a (by simp [a])
 have he := Executes.seq h₁ h₂
 have hout : update a 4 [] = update (update s 0 tail) 2 ((unary n).reverse++s 2) := by
  funext j; fin_cases j <;> simp_all [a]
 rw [hout] at he
 convert he using 1 <;> simp [one,a] <;> omega

def copies (k:ℕ) : Block T := match k with
 | 0=>.skip
 | k+1=>.seq one (copies k)
def toks (xs:List ℕ) : Word := xs.flatMap unary
def tokCost (xs:List ℕ) : ℕ := (xs.map (fun n=>11*n+10)).sum+1
theorem copies_exec (o:Word→Option ℕ) (xs:List ℕ) (tail:Word) (s:Store T)
 (hs:s 0=toks xs++tail) (hd:s 4=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o (copies xs.length) s (tokCost xs)
  (update (update s 0 tail) 2 ((toks xs).reverse++s 2)) := by
 induction xs generalizing s with
 | nil =>
  have hout : update (update s 0 tail) 2 (s 2)=s := by rw [show tail=s 0 by simpa [toks] using hs.symm]; simp
  simpa [copies,tokCost,toks,hout] using Executes.skip (o:=o) s
 | cons n xs ih =>
  have h₁ := one_exec o n (toks xs++tail) s (by simpa [toks,List.append_assoc] using hs) hd ht hf
  let a := update (update s 0 (toks xs++tail)) 2 ((unary n).reverse++s 2)
  have h₂ := ih a (by simp [a]) (by simp [a,hd]) (by simp [a,ht]) (by simp [a,hf])
  have he := Executes.seq h₁ h₂
  have hout : update (update a 0 tail) 2 ((toks xs).reverse++a 2)=
    update (update s 0 tail) 2 ((toks (n::xs)).reverse++s 2) := by
   funext j; fin_cases j <;> simp [a,toks,List.reverse_append,List.append_assoc]
  rw [hout] at he
  convert he using 1 <;> simp [copies,tokCost] <;> omega

def rowLoop (k:ℕ) : Block T := .loop 3 .skip (copies k)
def rowCost {k n:ℕ} (rs:List (Fin k→Fin n)) : ℕ :=
 (rs.map (fun r=>tokCost (List.ofFn (fun i=>(r i).val))+1)).sum+1
@[simp] theorem toks_row {k n:ℕ} (r:Fin k→Fin n) :
 toks (List.ofFn (fun i=>(r i).val))=rowCode r := by
 change (List.ofFn (Fin.val ∘ r)).flatMap unary = (List.ofFn r).flatMap (fun x=>unary x.val)
 rw [←List.map_ofFn]
 simp only [List.flatMap_map]
theorem rows_exec (o:Word→Option ℕ) {k n:ℕ} (rs:List (Fin k→Fin n))
 (tail:Word) (s:Store T) (hs:s 0=rs.flatMap rowCode++tail)
 (hc:s 3=List.replicate rs.length true) (hd:s 4=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o (rowLoop k) s (rowCost rs)
 (update (update (update s 3 []) 0 tail) 2 ((rs.flatMap rowCode).reverse++s 2)) := by
 induction rs generalizing s with
 | nil =>
  have he := Executes.done (o:=o) (a:=Block.skip) (b:=copies k) hc
  have hout : update (update (update s 3 []) 0 tail) 2 (s 2)=s := by
   have h0:s 0=tail := by simpa using hs
   have h3:s 3=[] := by simpa using hc
   funext j; fin_cases j <;> simp [←h0,←h3]
  simpa [rowLoop,rowCost,hout] using he
 | cons r rs ih =>
  let a := update s 3 (List.replicate rs.length true)
  let b := update (update a 0 (rs.flatMap rowCode++tail)) 2 ((rowCode r).reverse++a 2)
  have h₁ := copies_exec o (List.ofFn (fun i=>(r i).val)) (rs.flatMap rowCode++tail) a
   (by simpa [a,List.append_assoc] using hs) (by simp [a,hd]) (by simp [a,ht]) (by simp [a,hf])
  simp only [List.length_ofFn,toks_row] at h₁
  have h₂ := ih b (by simp [b]) (by simp [b,a]) (by simp [b,a,hd])
   (by simp [b,a,ht]) (by simp [b,a,hf])
  have he := Executes.loopOne (o:=o) (a:=Block.skip)
   (by simpa [List.replicate_succ] using hc) h₁ h₂
  have hout : update (update (update b 3 []) 0 tail) 2 ((rs.flatMap rowCode).reverse++b 2)=
   update (update (update s 3 []) 0 tail) 2 (((r::rs).flatMap rowCode).reverse++s 2) := by
   funext j; fin_cases j <;> simp [b,a,List.reverse_append,List.append_assoc]
  rw [hout] at he
  convert he using 1 <;> simp [rowLoop,rowCost] <;> omega

def table (k:ℕ) : Block T := .seq (copyToken 3) (rowLoop k)
def tableCost {k n:ℕ} (rs:List (Fin k→Fin n)) : ℕ := 9*rs.length+9+rowCost rs
theorem table_exec (o:Word→Option ℕ) {k n:ℕ} (rs:List (Fin k→Fin n))
 (tail:Word) (s:Store T) (hs:s 0=tableCode rs++tail)
 (hc:s 3=[]) (hd:s 4=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o (table k) s (tableCost rs)
 (update (update s 0 tail) 2 ((tableCode rs).reverse++s 2)) := by
 let a := update (update (update s 0 (rs.flatMap rowCode++tail)) 3 (List.replicate rs.length true))
  2 ((unary rs.length).reverse++s 2)
 have h₁ := copyToken_exec o 3 (by decide) (by decide) (by decide) (by decide) rs.length
  (rs.flatMap rowCode++tail) s (by simpa [tableCode,List.append_assoc] using hs) hc ht hf
 have h₂ := rows_exec o rs tail a (by simp [a]) (by simp [a]) (by simp [a,hd])
  (by simp [a,ht]) (by simp [a,hf])
 have he := Executes.seq h₁ h₂
 have hout : update (update (update a 3 []) 0 tail) 2 ((rs.flatMap rowCode).reverse++a 2)=
  update (update s 0 tail) 2 ((tableCode rs).reverse++s 2) := by
  funext j; fin_cases j <;> simp [a,hc,tableCode,List.reverse_append,List.append_assoc]
 rw [hout] at he
 exact he

variable {σ:Signature.{0}}
def tables (symbols:List σ.Symbol) : Block T :=
 match symbols with
 | []=>.skip
 | r::rs=>.seq (table (σ.arity r)) (tables rs)
def tablesCost {n:ℕ} (symbols:List σ.Symbol) (rows:∀r,List (Row σ r n)) : ℕ :=
 (symbols.map (fun r=>tableCost (rows r))).sum+1
theorem tables_exec (o:Word→Option ℕ) {n:ℕ} (symbols:List σ.Symbol)
 (rows:∀r,List (Row σ r n)) (tail:Word) (s:Store T)
 (hs:s 0=codeRows symbols rows++tail) (hc:s 3=[]) (hd:s 4=[]) (ht:s 5=[]) (hf:s 6=[]) :
 Executes o (tables symbols) s (tablesCost symbols rows)
 (update (update s 0 tail) 2 ((codeRows symbols rows).reverse++s 2)) := by
 induction symbols generalizing s with
 | nil =>
  have hout : update (update s 0 tail) 2 (s 2)=s := by
   have h0:s 0=tail := by simpa [codeRows] using hs
   funext j; fin_cases j <;> simp [←h0]
  simpa [tables,tablesCost,codeRows,hout] using Executes.skip (o:=o) s
 | cons r rs ih =>
  let a := update (update s 0 (codeRows rs rows++tail)) 2 ((tableCode (rows r)).reverse++s 2)
  have h₁ := table_exec o (rows r) (codeRows rs rows++tail) s
   (by simpa [codeRows,List.append_assoc] using hs) hc hd ht hf
  have h₂ := ih a (by simp [a]) (by simp [a,hc]) (by simp [a,hd]) (by simp [a,ht]) (by simp [a,hf])
  have he := Executes.seq h₁ h₂
  have hout : update (update a 0 tail) 2 ((codeRows rs rows).reverse++a 2)=
   update (update s 0 tail) 2 ((codeRows (r::rs) rows).reverse++s 2) := by
   funext j; fin_cases j <;> simp [a,codeRows,List.reverse_append,List.append_assoc]
  rw [hout] at he
  convert he using 1 <;> simp [tables,tablesCost] <;> omega
def select (ws:List Word) : Block (T) :=
  match ws with
  | []=>.skip
  | w::ws=>.branch 0 .skip (.literal 2 w) (select ws)

theorem select_exec (o:Word→Option ℕ) (ws:List Word) (i:Fin ws.length)
    (tail:Word) (s:Store (T)) (hs:s 0=unary i.val++tail) :
    Executes o (select ws) s (i.val+(ws[i]).length+2)
      (update (update s 0 tail) 2 (ws[i]++s 2)) := by
  induction ws generalizing s with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    cases i with
    | mk k hk =>
      cases k with
      | zero =>
        have hsrc : s 0=false::tail := by simpa [unary] using hs
        have he := literal_exec (o:=o) (update s 0 tail) (2:T) w
        have hh := Executes.zero (o:=o) (a:=Block.skip) (c:=select ws) hsrc he
        convert hh using 1; simp [select]
        omega
      | succ k =>
        let j : Fin ws.length := ⟨k,by simpa using hk⟩
        let t := update s 0 (unary k++tail)
        have hr := ih j t (by simp [t,j])
        have hsrc : s 0=true::(unary k++tail) := by
          simpa [unary,List.replicate_succ] using hs
        have hh := Executes.one (o:=o) (a:=Block.skip) (b:=Block.literal 2 w) hsrc hr
        have hout : update (update t 0 tail) 2 (ws[j]++t 2)=
            update (update s 0 tail) 2 (ws[j]++s 2) := by
          simp [t]
        rw [hout] at hh
        convert hh using 1; simp [select,j]
        omega


def pin {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Block (T) :=
  .branch 0 .skip (.literal 2 noneWord) (select (List.ofFn emit))

def mask {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Option (Fin h)→Word
  | none=>noneWord
  | some v=>emit v

def pinCost {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Option (Fin h)→ℕ
  | none=>noneWord.length+2
  | some v=>v.val+(emit v).length+3

theorem pin_exec (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (p:Option (Fin h)) (tail:Word) (s:Store (T)) (hs:s 0=optCode p++tail) :
    Executes o (pin noneWord emit) s (pinCost noneWord emit p)
      (update (update s 0 tail) 2 (mask noneWord emit p++s 2)) := by
  cases p with
  | none =>
    have he := literal_exec (o:=o) (update s 0 tail) (2:T) noneWord
    have hh := Executes.zero (o:=o) (a:=Block.skip)
      (c:=select (List.ofFn emit)) (show s 0=false::tail by simpa [optCode] using hs) he
    convert hh using 1; simp [pin,pinCost,mask]
    omega
  | some v =>
    let j : Fin (List.ofFn emit).length := ⟨v.val,by simp⟩
    let t := update s 0 (unary v.val++tail)
    have he := select_exec o (List.ofFn emit) j tail t (by simp [t,j])
    have hh := Executes.one (o:=o) (a:=Block.skip) (b:=Block.literal 2 noneWord)
      (show s 0=true::(unary v.val++tail) by simpa [optCode,vertexCode] using hs) he
    convert hh using 1 <;> simp [pin,pinCost,mask,t,j]
    omega

def pins {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Block (T) :=
  .loop 1 .skip (pin noneWord emit)

def pinsCost {h:ℕ} (noneWord:Word) (emit:Fin h→Word) (ps:List (Option (Fin h))) : ℕ :=
  (ps.map (fun p=>pinCost noneWord emit p+1)).sum+1

theorem pins_exec (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (ps:List (Option (Fin h))) (tail:Word) (s:Store (T))
    (hs:s 0=ps.flatMap optCode++tail) (hc:s 1=List.replicate ps.length true) :
    Executes o (pins noneWord emit) s (pinsCost noneWord emit ps)
      (update (update (update s 1 []) 0 tail) 2
        (ps.reverse.flatMap (mask noneWord emit)++s 2)) := by
  induction ps generalizing s with
  | nil =>
    have he := Executes.done (o:=o) (a:=Block.skip) (b:=pin noneWord emit) hc
    have hout : update (update (update s 1 []) 0 tail) 2 (s 2)=s := by
      simp only [List.flatMap_nil,List.nil_append] at hs
      simp only [List.length_nil,List.replicate_zero] at hc
      simp [←hs,←hc]
    simpa only [pins,pinsCost,List.map_nil,List.sum_nil,Nat.zero_add,
      List.reverse_nil,List.flatMap_nil,List.nil_append,hout] using he
  | cons p ps ih =>
    let a := update s 1 (List.replicate ps.length true)
    let b := update (update a 0 (ps.flatMap optCode++tail)) 2
      (mask noneWord emit p++a 2)
    have h₁ := pin_exec o noneWord emit p (ps.flatMap optCode++tail) a
      (by simpa [a,List.append_assoc] using hs)
    have h₂ := ih b (by simp [b]) (by simp [b,a])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂
    have hout : update (update (update b 1 []) 0 tail) 2
        (ps.reverse.flatMap (mask noneWord emit)++b 2) =
        update (update (update s 1 []) 0 tail) 2
        ((p::ps).reverse.flatMap (mask noneWord emit)++s 2) := by
      funext j
      by_cases h0:j=0
      · subst j; simp
      · by_cases h1:j=1
        · subst j; simp [b,a]
        · by_cases h2:j=2
          · subst j; simp [b,a,List.flatMap_append,List.append_assoc]
          · simp [b,a,h0,h1,h2]
    rw [hout] at he
    convert he using 1; simp [pinsCost]
    omega


variable {h k:ℕ}
def relabel (f:Fin h→Fin k) (x:Pins σ h) : Pins σ k :=
 ⟨x.query,fun v=>(x.fixAt v).map f⟩
def pinWords (f:Fin h→Fin k) (ps:List (Option (Fin h))) : Word :=
 ps.flatMap (fun v=>optCode (v.map f))
def program (symbols:List σ.Symbol) (f:Fin h→Fin k) : Block T :=
 .seq (copyToken 1) (.seq (tables symbols)
  (.seq (pins [false] (fun v=>(optCode (some (f v))).reverse)) (.move 2 5)))
noncomputable def machine (symbols:List σ.Symbol) (f:Fin h→Fin k) : Machine :=
 (program symbols f).machine 0 5
@[simp] theorem mask_eq (f:Fin h→Fin k) (p:Option (Fin h)) :
 mask [false] (fun v=>(optCode (some (f v))).reverse) p=(optCode (p.map f)).reverse := by
 cases p <;> simp [mask,optCode]
theorem pin_reverse (f:Fin h→Fin k) (ps:List (Option (Fin h))) :
 ps.reverse.flatMap (mask [false] (fun v=>(optCode (some (f v))).reverse))=(pinWords f ps).reverse := by
 induction ps with
 | nil=>rfl
 | cons p ps ih=>simp [pinWords,List.flatMap_append,List.reverse_append,ih]
def fuel (symbols:List σ.Symbol) (f:Fin h→Fin k) (x:Pins σ h) : ℕ :=
 9*x.query.vertices+9+tablesCost symbols x.query.rows+
 pinsCost [false] (fun v=>(optCode (some (f v))).reverse) (List.ofFn x.fixAt)+
 2*((relabel f x).encode symbols).length+2

theorem machine_encode (o:Word→Option ℕ) (symbols:List σ.Symbol) (f:Fin h→Fin k) (x:Pins σ h) :
 (machine symbols f).execute o (fuel symbols f x) (x.encode symbols)=
 some ((relabel f x).encode symbols) := by
 let ps:=List.ofFn x.fixAt
 let tail:=ps.flatMap optCode
 let s:Store T:=update (fun _=>[]) 0 (x.encode symbols)
 let a:=update (update (update s 0 (codeRows symbols x.query.rows++tail)) 1
  (List.replicate x.query.vertices true)) 2 ((unary x.query.vertices).reverse++s 2)
 let b:=update (update a 0 tail) 2 ((codeRows symbols x.query.rows).reverse++a 2)
 let c:=update (update (update b 1 []) 0 []) 2
  ((pinWords f ps).reverse++b 2)
 have h₁ := copyToken_exec o 1 (by decide) (by decide) (by decide) (by decide) x.query.vertices
  (codeRows symbols x.query.rows++tail) s
  (by simp [s,Pins.encode,Input.encode,ps,tail,List.append_assoc])
  (by simp [s]) (by simp [s]) (by simp [s])
 have h₂ := tables_exec o symbols x.query.rows tail a (by simp [a])
  (by simp [a,s]) (by simp [a,s]) (by simp [a,s]) (by simp [a,s])
 have h₃ := pins_exec o [false] (fun v=>(optCode (some (f v))).reverse) ps [] b
  (by simp [b,tail]) (by simp [b,a,ps,s])
 rw [pin_reverse] at h₃
 have hc : c 2=((relabel f x).encode symbols).reverse := by
  simp [c,b,a,s,relabel,Pins.encode,Input.encode,pinWords,ps,tail,
   List.reverse_append,List.append_assoc]
  simpa only [List.flatMap_map,Function.comp_def] using
   congrArg (List.flatMap optCode) (List.map_ofFn x.fixAt (Option.map f))
 have h₄ := move_exec (o:=o) (2:T) 5 (by decide) _ c hc
 have he := (Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))).machine (inp:=0) (out:=5)
 have hc5 : c 5=[] := by simp [c,b,a,s]
 simpa [machine,program,fuel,s,hc5,ps,Nat.add_assoc] using he
end HomPinRelabel
