import HomSingletonFP
import Mathlib.Tactic.Linarith

namespace HomGraphRowScan
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function

def discard : Block (Fin 5) := .seq (.token 0 3 4) (.erase 3)

theorem discard_exec (o:Word→Option ℕ) (n:ℕ) (tail:Word)
    (s:Store (Fin 5)) (hs:s 0=unary n++tail) (ht:s 3=[]) (hf:s 4=[]) :
    Executes o discard s (6*n+6) (update s 0 tail) := by
  let t := update (update s 0 tail) 3 (List.replicate n true)
  have hh : Executes o (.token (0:Fin 5) 3 4) s (4*n+5) t := by
    simpa [t,ht] using token_exec (o:=o) (0:Fin 5) 3 4 (by decide) (by decide)
      (by decide) n tail s hs hf
  have he := erase_exec (o:=o) (3:Fin 5) (List.replicate n true) t (by simp [t])
  have hx := Executes.seq hh he
  have hout : update t 3 []=update s 0 tail := by
    funext j
    by_cases h:j=3
    · subst j; simp [t,ht]
    · simp [t,h]
  rw [hout] at hx
  convert hx using 1
  simp only [List.length_replicate]
  omega

def rows : Block (Fin 5) := .loop 2 .skip (.seq discard discard)

def cost {n:ℕ} (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>6*(r 0).val+6*(r 1).val+13)).sum+1

theorem rowCode_pair {n:ℕ} (r:Fin 2→Fin n) :
    rowCode r=unary (r 0).val++unary (r 1).val := by
  simp [rowCode,vertexCode,List.ofFn_succ]

theorem rows_exec (o:Word→Option ℕ) {n:ℕ} (rs:List (Fin 2→Fin n))
    (tail:Word) (s:Store (Fin 5))
    (hs:s 0=rs.flatMap rowCode++tail)
    (hc:s 2=List.replicate rs.length true) (ht:s 3=[]) (hf:s 4=[]) :
    Executes o rows s (cost rs) (update (update s 2 []) 0 tail) := by
  induction rs generalizing s with
  | nil =>
    have hh := Executes.done (o:=o) (a:=Block.skip)
      (b:=Block.seq discard discard) hc
    have hout : update (update s 2 []) 0 tail=s := by
      simp only [List.flatMap_nil,List.nil_append] at hs
      simp only [List.length_nil,List.replicate_zero] at hc
      rw [←hs,←hc]
      simp
    simpa [rows,cost,hout] using hh
  | cons r rs ih =>
    let a := update s 2 (List.replicate rs.length true)
    let b := update a 0 (unary (r 1).val++(rs.flatMap rowCode++tail))
    let c := update b 0 (rs.flatMap rowCode++tail)
    have ha : a 0=unary (r 0).val++(unary (r 1).val++(rs.flatMap rowCode++tail)) := by
      simpa [a,rowCode_pair,List.append_assoc] using hs
    have h₁ := discard_exec o (r 0).val _ a ha
      (by simp [a,ht]) (by simp [a,hf])
    have h₂ := discard_exec o (r 1).val (rs.flatMap rowCode++tail) b (by simp [b])
      (by simp [b,a,ht]) (by simp [b,a,hf])
    have hr := ih c (by simp [c]) (by simp [c,b,a])
      (by simp [c,b,a,ht]) (by simp [c,b,a,hf])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc)
      (Executes.seq h₁ h₂) hr
    have hout : update (update c 2 []) 0 tail=update (update s 2 []) 0 tail := by
      funext j
      by_cases h0:j=0
      · subst j; simp [c,b,a]
      · by_cases h2:j=2
        · subst j; simp [c,b,a]
        · simp [c,b,a,h0,h2]
    rw [hout] at he
    convert he using 1
    simp [cost]
    omega


theorem cost_le {n:ℕ} (rs:List (Fin 2→Fin n)) :
    cost rs ≤ (12*n+13)*rs.length+1 := by
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

def parse : Block (Fin 5) :=
  .seq (.token 0 1 4) (.seq (.token 0 2 4) rows)

noncomputable def machine : Machine := parse.machine 0 0

/-- Uniform physical parser for every legal row/pin word; its output is precisely
the still-encoded pin section, with no inspection of a semantic input object. -/
theorem machine_encode (o:Word→Option ℕ) {h:ℕ} (g:Pins simpleGraphSignature h) :
    machine.execute o
      (4*g.query.vertices+4*(g.query.rows ()).length+cost (g.query.rows ())+11)
      (g.encode [()]) =
      some ((List.ofFn g.fixAt).flatMap optCode) := by
  let rs := g.query.rows ()
  let tail := (List.ofFn g.fixAt).flatMap optCode
  let s : Store (Fin 5) := update (fun _=>[]) 0 (g.encode [()])
  let a := update (update s 0 (unary rs.length++(rs.flatMap rowCode++tail)))
    1 (List.replicate g.query.vertices true)
  let b := update (update a 0 (rs.flatMap rowCode++tail))
    2 (List.replicate rs.length true)
  have hc : g.encode [()]=unary g.query.vertices++
      (unary rs.length++(rs.flatMap rowCode++tail)) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,rs,tail,List.append_assoc]
  have h₁ : Executes o (.token (0:Fin 5) 1 4) s (4*g.query.vertices+5) a := by
    simpa [a,s] using token_exec (o:=o) (0:Fin 5) 1 4 (by decide) (by decide)
      (by decide) g.query.vertices _ s (by simp [s,hc]) (by simp [s])
  have h₂ : Executes o (.token (0:Fin 5) 2 4) a (4*rs.length+5) b := by
    simpa [b,a,s] using token_exec (o:=o) (0:Fin 5) 2 4 (by decide) (by decide)
      (by decide) rs.length _ a (by simp [a]) (by simp [a,s])
  have h₃ := rows_exec o rs tail b (by simp [b]) (by simp [b])
    (by simp [b,a,s]) (by simp [b,a,s])
  have he := (Executes.seq h₁ (Executes.seq h₂ h₃)).machine (inp:=0) (out:=0)
  have hn : 4*g.query.vertices+5+(4*rs.length+5+cost rs)+1 =
      4*g.query.vertices+4*rs.length+cost rs+11 := by omega
  rw [hn] at he
  simpa only [machine,parse,b,Function.update_self] using he

theorem machine_quadratic (o:Word→Option ℕ) {h:ℕ} (g:Pins simpleGraphSignature h) :
    machine.execute o (50*(1+(g.encode [()]).length)^2) (g.encode [()]) =
      some ((List.ofFn g.fixAt).flatMap optCode) := by
  have hs := input_size_le [()] g
  have hr : rowCount [()] g.query.rows=(g.query.rows ()).length := by
    simp [rowCount]
  rw [hr] at hs
  have hn : g.query.vertices ≤ (g.encode [()]).length := by omega
  have hm : (g.query.rows ()).length ≤ (g.encode [()]).length := by omega
  have hh := Nat.mul_le_mul hn hm
  have hc := cost_le (g.query.rows ())
  have hb : 4*g.query.vertices+4*(g.query.rows ()).length+
      cost (g.query.rows ())+11 ≤ 50*(1+(g.encode [()]).length)^2 := by
    nlinarith
  have he := machine.execute_mono o
    (4*g.query.vertices+4*(g.query.rows ()).length+cost (g.query.rows ())+11)
    (50*(1+(g.encode [()]).length)^2-
      (4*g.query.vertices+4*(g.query.rows ()).length+cost (g.query.rows ())+11)) _ _
    (machine_encode o g)
  rwa [Nat.add_sub_of_le hb] at he

end HomGraphRowScan
#print axioms HomGraphRowScan.machine_encode
#print axioms HomGraphRowScan.machine_quadratic
