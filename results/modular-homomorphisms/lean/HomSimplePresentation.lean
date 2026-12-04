import HomLoopOracleMachine
import HomRelCode
import HomSimpleQueries

/-! Loopless adjacency-list presentations of arbitrary finite simple graphs. Both orientations
and duplicate entries are harmless; the vertex count includes isolated vertices. -/
namespace HomSimpleInputs
open HomHardness HomTransfer HomRelCode HomExplicitSAT HomLoopScan
abbrev GraphInput := HomRelCode.Input simpleGraphSignature
abbrev GraphRow (n : ℕ) := Row simpleGraphSignature () n

def endpoints {n : ℕ} (e : GraphRow n) : ℕ × ℕ := ((e (0 : Fin 2)).val,(e (1 : Fin 2)).val)
def pairs (g : GraphInput) := (g.rows ()).map endpoints

theorem rowCode_entry {n : ℕ} (e : GraphRow n) : rowCode e=entry (endpoints e) := by
  change (List.ofFn (n:=2) e).flatMap vertexCode=_
  simp [List.ofFn_succ,vertexCode,entry,endpoints,Fin.succ_zero_eq_one]

theorem physical_word (g : GraphInput) : g.encode [()]=dataWord g.vertices (pairs g) := by
  simp [Input.encode,codeRows,tableCode,pairs,dataWord,rowCode_entry,List.flatMap_map,Function.comp_def]
  exact congrArg (fun f => (g.rows ()).flatMap f) (funext rowCode_entry)

theorem count_zero (xs : List (ℕ × ℕ)) : count xs=0 ↔ ∀ e∈xs,e.1≠e.2 := by
  induction xs with
  | nil => simp [count]
  | cons e es ih =>
    simp only [count,Nat.add_eq_zero,ih,List.forall_mem_cons]
    by_cases h : e.1=e.2 <;> simp [mark,h]

theorem count_zero_rows (g : GraphInput) :
    count (pairs g)=0 ↔ ∀ e∈g.rows (),e (0 : Fin 2)≠e (1 : Fin 2) := by
  rw [count_zero]
  simp [pairs,endpoints,Fin.val_ne_iff]

theorem count_zero_iff (g : GraphInput) : count (pairs g)=0 ↔ ¬QueryHasLoop (source g.rows) := by
  rw [count_zero_rows]
  constructor
  · rintro h ⟨v,hv⟩
    exact h (edgeTuple v v) hv rfl
  · intro h e he eq
    apply h
    refine ⟨e (0 : Fin 2),?_⟩
    change edgeTuple (e (0 : Fin 2)) (e (0 : Fin 2)) ∈ g.rows ()
    have ht : edgeTuple (e (0 : Fin 2)) (e (0 : Fin 2))=e := by
      funext i
      have hi : i=0 ∨ i=1 := by omega
      obtain rfl | rfl := hi
      · rfl
      · exact eq
    simpa [ht] using he

abbrev Presentation := {g : GraphInput // count (pairs g)=0}

def graph (g : Presentation) : SimpleGraph (Fin g.val.vertices) := simpleQueryGraph (source g.val.rows)

theorem all_graphs {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (g : GraphInput) (hn : g.vertices=n), count (pairs g)=0 ∧
      ∀ u v : Fin g.vertices, (simpleQueryGraph (source g.rows)).Adj u v ↔
        G.Adj (Fin.cast hn u) (Fin.cast hn v) := by
  classical
  let rows : List (GraphRow n) := (Finset.univ.filter (fun e : GraphRow n => G.Adj (e (0 : Fin 2)) (e (1 : Fin 2)))).toList
  let g : GraphInput := ⟨n,fun _ => rows⟩
  have mem (e : GraphRow n) : e ∈ rows ↔ G.Adj (e (0 : Fin 2)) (e (1 : Fin 2)) := by simp [rows]
  refine ⟨g,rfl,(count_zero_rows g).mpr (fun e he => ((mem e).mp he).ne),?_⟩
  intro u v
  change (u≠v ∧ (edgeTuple u v ∈ rows ∨ edgeTuple v u ∈ rows)) ↔ G.Adj u v
  rw [mem,mem]
  change (u≠v ∧ (G.Adj u v ∨ G.Adj v u)) ↔ G.Adj u v
  exact ⟨fun h => h.2.elim id (fun e => e.symm),fun e => ⟨e.ne,Or.inl e⟩⟩

variable {m : ℕ} (H : SimpleGraph (Fin m))

noncomputable def problem (q : ℕ) : CountingProblem :=
  ⟨Presentation,fun x => x.val.encode [()],fun x => Nat.card (SimpleQueryHom (graph x) H) % q⟩

theorem problem_injective (q : ℕ) : Function.Injective (problem H q).encode := by
  intro x y he
  apply Subtype.ext
  exact prefix_injective (input_prefix (σ:=simpleGraphSignature) [()] (by intro a; cases a; simp)) he

variable (bad : ∀ r, List (Row simpleGraphSignature r m))
variable (hb : target bad=simpleGraphRelations H)
include hb

theorem value_eq (q : ℕ) (g : Presentation) :
    (plainProblem [()] bad q).value g.val=(problem H q).value g := by
  change Nat.card {f // Preserves (source g.val.rows) (target bad) f} % q=_
  rw [hb]
  exact congrArg (· %q) (Nat.card_congr (Equiv.subtypeEquivRight
    (simpleQuery_preserves_iff ((count_zero_iff g.val).mp g.property))))

theorem value_zero (q : ℕ) (g : GraphInput) (hg : count (pairs g)≠0) :
    (plainProblem [()] bad q).value g=0 := by
  classical
  have hl : QueryHasLoop (source g.rows) := by by_contra hn; exact hg ((count_zero_iff g).mpr hn)
  change Nat.card {f // Preserves (source g.rows) (target bad) f} % q=0
  rw [hb,query_count_eq_simpleQueryCount,simpleQueryCount,if_pos hl,Nat.zero_mod]

theorem simple_to_plain (q : ℕ) :
    PolyTuringLe (problem H q) (plainProblem [()] bad q) :=
  polyTuringLe_same_words _ _ (prefix_injective (input_prefix (σ:=simpleGraphSignature) [()]
    (by intro a; cases a; simp))) Subtype.val (fun _ => rfl) (value_eq H bad hb q)

end HomSimpleInputs
#print axioms HomSimpleInputs.all_graphs
#print axioms HomSimpleInputs.simple_to_plain
