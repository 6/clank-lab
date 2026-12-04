import HomRelCode
import HomCycle
import HomBlockToken

namespace HomSingletonFP
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function

def bad : ∀ r:simpleGraphSignature.Symbol,List (Row simpleGraphSignature r 1) := fun _=>[fun _=>0]

theorem target_false (r:Unit) (t:Fin 2→Fin 1) : ¬target (σ:=simpleGraphSignature) bad r t := by
  intro h
  apply h
  exact List.mem_singleton.mpr (Subsingleton.elim _ _)

/-- The forbidden-row presentation is exactly the one-vertex edgeless host. -/
theorem host_identity : target bad =
    simpleGraphRelations (⊥ : SimpleGraph (Fin 1)) := by
  funext r t
  apply propext
  constructor
  · intro h
    exact False.elim (target_false r t h)
  · intro h
    simp [simpleGraphRelations] at h

theorem pinned_card (g:Pins simpleGraphSignature 1) :
    Nat.card (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) =
      if g.query.rows ()=[] then 1 else 0 := by
  classical
  by_cases h:g.query.rows ()=[]
  · rw [if_pos h]
    let f : PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt) :=
      ⟨fun _=>0,⟨by intro r t ht; cases r; simp [source,h] at ht,
        fun _=>Subsingleton.elim _ _⟩⟩
    haveI : Nonempty (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) := ⟨f⟩
    haveI : Subsingleton (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) :=
      inferInstance
    exact Nat.card_unique
  · rw [if_neg h]
    have hi : IsEmpty (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) := by
      refine ⟨fun f=>?_⟩
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ h
      exact target_false () _ (f.2.1 () t ht)
    letI := hi
    simp

def answer (q k:ℕ) : ℕ := if k=0 then 1%q else 0

def probe (q:ℕ) : Block (Fin 4) :=
  .seq (.token 0 1 2)
    (.branch 0 (.literal 3 (unary (1%q))) (.literal 3 (unary (1%q)))
      (.literal 3 (unary 0)))

noncomputable def machine (q:ℕ) : Machine := (probe q).machine 0 3

/-- The literal parser reads the vertex header and one edge-count bit.
Trailing row tuples and pins can be arbitrary here. -/
theorem machine_header (o:Word→Option ℕ) (q n k:ℕ) (tail:Word) :
    (machine q).execute o (4*n+(unary (answer q k)).length+8)
      (unary n ++ (unary k ++ tail)) = some (unary (answer q k)) := by
  let s : Store (Fin 4) := update (fun _=>[]) 0 (unary n ++ (unary k ++ tail))
  let s₁ := update (update s 0 (unary k ++ tail)) 1 (List.replicate n true)
  have hp : Executes o (.token (0:Fin 4) 1 2) s (4*n+5) s₁ := by
    simpa [s₁,s] using token_exec (o:=o) (0:Fin 4) 1 2 (by decide) (by decide)
      (by decide) n _ s (by simp [s]) (by simp [s])
  have hb : ∃ v, Executes o
      (.branch (0:Fin 4) (.literal 3 (unary (1%q))) (.literal 3 (unary (1%q)))
        (.literal 3 (unary 0))) s₁ ((unary (answer q k)).length+2) v ∧
        v 3=unary (answer q k) := by
    cases k with
    | zero =>
      let t := update s₁ 0 tail
      have hl := literal_exec (o:=o) t 3 (unary (1%q))
      have hh := Executes.zero (o:=o) (a:=Block.literal 3 (unary (1%q)))
        (c:=Block.literal 3 (unary 0)) (show s₁ 0=false::tail by simp [s₁,unary]) hl
      refine ⟨update t 3 (unary (1%q) ++ t 3),?_,?_⟩
      · convert hh using 1
        simp [answer]
        omega
      · simp [t,s₁,s,answer]
    | succ k =>
      let t := update s₁ 0 (unary k ++ tail)
      have hl := literal_exec (o:=o) t 3 (unary 0)
      have hh := Executes.one (o:=o) (a:=Block.literal 3 (unary (1%q)))
        (b:=Block.literal 3 (unary (1%q)))
        (show s₁ 0=true::(unary k ++ tail) by simp [s₁,unary,List.replicate_succ]) hl
      refine ⟨update t 3 (unary 0 ++ t 3),?_,?_⟩
      · convert hh using 1
      · simp [t,s₁,s,answer]
  obtain ⟨v,hv,hout⟩ := hb
  have he := Executes.seq hp hv
  have hm := he.machine (inp:=0) (out:=3)
  have hn : 4*n+5+((unary (answer q k)).length+2)+1=
      4*n+(unary (answer q k)).length+8 := by omega
  rw [hn,hout] at hm
  exact hm

theorem machine_linear (o:Word→Option ℕ) (q n k:ℕ) (tail:Word) :
    (machine q).execute o (4*n+10) (unary n ++ (unary k ++ tail)) =
      some (unary (answer q k)) := by
  have hv : answer q k ≤ 1 := by
    unfold answer
    split
    · exact Nat.mod_le 1 q
    · omega
  have hl : (unary (answer q k)).length ≤ 2 := by simpa [unary] using Nat.add_le_add_right hv 1
  have he := (machine q).execute_mono o (4*n+(unary (answer q k)).length+8)
    (2-(unary (answer q k)).length) _ _ (machine_header o q n k tail)
  have hn : 4*n+(unary (answer q k)).length+8+(2-(unary (answer q k)).length)=4*n+10 := by omega
  rwa [hn] at he

noncomputable def problem (q:ℕ) : CountingProblem :=
  pinnedProblem [()] bad q

theorem value (q:ℕ) (g:Pins simpleGraphSignature 1) :
    (problem q).value g=answer q (g.query.rows ()).length := by
  change Nat.card (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) % q = _
  rw [pinned_card]
  by_cases h:g.query.rows ()=[]
  · simp [h,answer]
  · have hn : (g.query.rows ()).length≠0 := by simpa using h
    simp [h,answer,hn]

/-- Uniform actual binary-word machine, arbitrary source rows and pins, fixed singleton host. -/
theorem inFP (q:ℕ) : InFP (problem q) := by
  refine ⟨machine q,10,1,?_⟩
  intro g
  let tail : Word := (g.query.rows ()).flatMap rowCode ++
    (List.ofFn g.fixAt).flatMap optCode
  have hcode : g.encode [()]=unary g.query.vertices ++
      (unary (g.query.rows ()).length ++ tail) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,tail,List.append_assoc]
  have hs := input_size_le [()] g
  have hn : 4*g.query.vertices+10 ≤ 10*(1+(g.encode [()]).length)^1 := by
    simp only [pow_one]
    omega
  have he := (machine q).execute_mono (fun _=>none) (4*g.query.vertices+10)
    (10*(1+(g.encode [()]).length)^1-(4*g.query.vertices+10)) _ _
    (machine_linear (fun _=>none) q g.query.vertices (g.query.rows ()).length tail)
  rw [Nat.add_sub_of_le hn] at he
  rw [value q g]
  simpa only [problem,pinnedProblem,hcode] using he
end HomSingletonFP
