import HomOuterDigitControl
import HomBlockToken

namespace HomDigitLabels.Bootstrap
open HomHardness HomHardness.Blocks Function
variable {T : Type} [DecidableEq T] {o : Word→Option ℕ}

def zeroCopy (work saved : T) : Block T := .loop work (.push saved false) (.push saved false)

theorem zeroCopy_exec (work saved : T) (hne : work≠saved)
    (n : ℕ) (s : Store T) (hs : s work=List.replicate n true) :
    Executes o (zeroCopy work saved) s (2*n+1)
      (update (update s work []) saved (List.replicate n false++s saved)) := by
  induction n generalizing s with
  | zero =>
    have hf : update (update s work []) saved (List.replicate 0 false++s saved)=s := by
      funext t
      by_cases h : t=work <;> by_cases h' : t=saved <;>
        (try subst t) <;> simp_all
    rw [hf]
    exact Executes.done (o:=o) (a:=Block.push saved false) (b:=Block.push saved false)
      (by simpa using hs)
  | succ n ih =>
    let u := update (update s work (List.replicate n true)) saved (false::s saved)
    have hu : u work=List.replicate n true := by simp [u,hne]
    have he := ih u hu
    have hf : update (update u work []) saved (List.replicate n false++u saved) =
        update (update s work []) saved (List.replicate (n+1) false++s saved) := by
      funext t
      by_cases h : t=work <;> by_cases h' : t=saved <;> (try subst t) <;>
        simp_all [u,List.replicate_succ',List.append_assoc]
    rw [hf] at he
    have hpush : Executes o (.push saved false) (update s work (List.replicate n true)) 1 u := by
      simpa [u,Ne.symm hne] using Executes.push (o:=o) saved false (update s work (List.replicate n true))
    have he' := Executes.loopOne (a:=Block.push saved false)
      (by simpa [List.replicate_succ] using hs) hpush he
    convert he' using 1
    omega

inductive Tape
  | source | saved | scratch | wordTmp | master | work | flag
  deriving DecidableEq, Fintype

open Tape

def program : Block Tape :=
  .seq (.copy source saved scratch)
  (.seq (.token source master flag)
  (.seq (.move saved wordTmp)
  (.seq (.copy master work scratch)
  (.seq (zeroCopy work saved) (.move wordTmp saved)))))

def initial (word : Word) : Store Tape := update (fun _=>[]) source word

def final (n : ℕ) (tail : Word) : Store Tape :=
  update (update (update (fun _=>[]) source tail)
    saved ((unary n++tail)++List.replicate n false)) master (List.replicate n true)

theorem program_exec (n : ℕ) (tail : Word) :
    Executes o program (initial (unary n++tail))
      (9*(unary n++tail).length+11*n+12) (final n tail) := by
  let s₀ := initial (unary n++tail)
  let s₁ := update s₀ saved (unary n++tail)
  let s₂ := update (update s₁ source tail) master (List.replicate n true)
  let s₃ := update (update s₂ saved []) wordTmp (unary n++tail).reverse
  let s₄ := update s₃ work (List.replicate n true)
  let s₅ := update (update s₄ work []) saved (List.replicate n false)
  have h₁ : Executes o (.copy source saved scratch) s₀
      (5*(unary n++tail).length+2) s₁ := by
    simpa [s₁,s₀,initial] using copy_exec (o:=o) source saved scratch
      (by decide) (by decide) (by decide) s₀ (by simp [s₀,initial])
  have h₂ : Executes o (.token source master flag) s₁ (4*n+5) s₂ := by
    simpa [s₂,s₁,s₀,initial] using token_exec (o:=o) source master flag
      (by decide) (by decide) (by decide) n tail s₁
      (by simp [s₁,s₀,initial]) (by simp [s₁,s₀,initial])
  have h₃ : Executes o (.move saved wordTmp) s₂
      (2*(unary n++tail).length+1) s₃ := by
    simpa [s₃,s₂,s₁,s₀,initial] using move_exec (o:=o) saved wordTmp
      (by decide) (unary n++tail) s₂ (by simp [s₂,s₁])
  have h₄ : Executes o (.copy master work scratch) s₃ (5*n+2) s₄ := by
    simpa [s₄,s₃,s₂,s₁,s₀,initial] using copy_exec (o:=o) master work scratch
      (by decide) (by decide) (by decide) s₃ (by simp [s₃,s₂,s₁,s₀,initial])
  have h₅ : Executes o (zeroCopy work saved) s₄ (2*n+1) s₅ := by
    simpa [s₅,s₄,s₃,s₂] using zeroCopy_exec work saved (by decide) n s₄
      (by simp [s₄])
  have h₆ : Executes o (.move wordTmp saved) s₅
      (2*(unary n++tail).length+1) (final n tail) := by
    have he := move_exec (o:=o) wordTmp saved (by decide) (unary n++tail).reverse s₅
      (by simp [s₅,s₄,s₃])
    simp only [List.length_reverse,List.reverse_reverse] at he
    convert he using 1
    funext t
    cases t <;> simp [s₅,s₄,s₃,s₂,s₁,s₀,initial,final]
  have he := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq h₄ (Executes.seq h₅ h₆))))
  convert he using 1
  omega


open HomRelCode HomTransfer
variable {σ : Signature.{0}}

theorem none_stream (h n : ℕ) :
    (List.ofFn (fun _ : Fin n => (none : Option (Fin h)))).flatMap optCode =
      List.replicate n false := by
  simp [List.ofFn_const,optCode,List.flatMap_replicate]

theorem legal_source (symbols : List σ.Symbol) (x : Input σ) (h : ℕ) :
    ∃ k≤20*((x.encode symbols).length+1),
      Executes o program (initial (x.encode symbols)) k
        (update (update (update (fun _=>[]) source (codeRows symbols x.rows))
          saved (x.encode symbols++
            (List.ofFn (fun _ : Fin x.vertices => (none : Option (Fin h)))).flatMap optCode))
          master (List.replicate x.vertices true)) := by
  have he := program_exec (o:=o) x.vertices (codeRows symbols x.rows)
  refine ⟨9*(x.encode symbols).length+11*x.vertices+12,?_,?_⟩
  · have hn : x.vertices+1≤(x.encode symbols).length := by
      simp [Input.encode,unary]
    omega
  · simpa only [final,Input.encode,none_stream] using he

end HomDigitLabels.Bootstrap
