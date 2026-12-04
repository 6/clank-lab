import HomPruneCompose
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

set_option linter.unusedSectionVars false
namespace HomPruneMachine
open SimpleGraph HomPrune
universe u

/-- Dense standard graph rows, optional colour codes, and a live-domain bit.
All transformations keep the original source numbering. -/
structure Input (V : Type u) (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ x y, adj x y = adj y x
  loop : ∀ x, adj x x = false
  live : Fin n → Bool
  pins : Fin n → Option V

def Input.graph (I : Input V n) : SimpleGraph (Fin n) where
  Adj x y := I.adj x y = true
  symm := fun x y h => (I.symm y x).trans h
  loopless := fun x h => by have := I.loop x; simp_all

abbrev Input.Vertex (I : Input V n) := {x // I.live x = true}
def Input.source (I : Input V n) := I.graph.induce {x | I.live x = true}
def Input.sourcePins (I : Input V n) : I.Vertex → Option V := fun x => I.pins x.val

noncomputable def count (I : Input V n) (G : SimpleGraph V) :=
  Nat.card (PinnedColoring I.source G I.sourcePins)

variable {V : Type u} [DecidableEq V] (I : Input V n) (D : Finset V)

def drop (x : Fin n) : Bool :=
  match I.pins x with
  | none => false
  | some v => decide (v ∈ D)

def force (x : Fin n) : Bool :=
  (List.finRange n).any (fun y => I.live y && drop I D y && I.adj x y)

def consistent (parent : V) : Bool :=
  ((List.finRange n).all fun x => (List.finRange n).all fun y =>
    !(I.live x && I.live y && drop I D x && drop I D y && I.adj x y)) &&
  ((List.finRange n).all fun x => !I.live x || drop I D x || !force I D x ||
    match I.pins x with | none => true | some v => decide (v = parent))

theorem drop_correct (x : Fin n) :
    drop I D x = true ↔ removed I.pins (D : Set V) x := by
  unfold drop removed
  cases he : I.pins x <;> simp

theorem force_correct (x : I.Vertex) :
    force I D x.val = true ↔ forced I.source I.sourcePins (D : Set V) x := by
  rw [force,List.any_eq_true]
  constructor
  · rintro ⟨y,_,hy⟩
    obtain ⟨⟨hyl,hyd⟩,hya⟩ := (by simpa only [Bool.and_eq_true] using hy :
      (I.live y = true ∧ drop I D y = true) ∧ I.adj x.val y = true)
    exact ⟨⟨y,hyl⟩,(drop_correct I D y).mp hyd,hya⟩
  · rintro ⟨y,hd,he⟩
    exact ⟨y.val,List.mem_finRange _,by
      simp only [Bool.and_eq_true]
      exact ⟨⟨y.property,(drop_correct I D y.val).mpr hd⟩,he⟩⟩

theorem consistent_correct (parent : V) :
    consistent I D parent = true ↔
      preprocessingConsistent I.source I.sourcePins (D : Set V) parent := by
  simp only [consistent,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.not_eq_true',Bool.or_eq_true]
  constructor
  · rintro ⟨hpair,hpin⟩
    constructor
    · intro x y hx hy hxy
      have hh := hpair x.val y.val
      have dx := (drop_correct I D x.val).mpr hx
      have dy := (drop_correct I D y.val).mpr hy
      have hxl : I.live x.val = true := x.property
      have hyl : I.live y.val = true := y.property
      have he : I.adj x.val y.val = true := hxy
      simp [hxl,hyl,dx,dy,he] at hh
    · intro x hx hf v hv
      have hh := hpin x.val
      have dx : drop I D x.val = false := by
        cases hd : drop I D x.val
        · rfl
        · exact (hx ((drop_correct I D x.val).mp hd)).elim
      have ff := (force_correct I D x).mpr hf
      have hxl : I.live x.val = true := x.property
      simpa [hxl,dx,ff,show I.pins x.val = some v from hv] using hh
  · intro hc
    constructor
    · intro x y
      by_cases hx : I.live x = true
      · by_cases hy : I.live y = true
        · by_cases dx : drop I D x = true
          · by_cases dy : drop I D y = true
            · have hn : I.adj x y = false := by
                cases he : I.adj x y
                · rfl
                · exact (hc.1 ⟨x,hx⟩ ⟨y,hy⟩ ((drop_correct I D x).mp dx)
                    ((drop_correct I D y).mp dy) he).elim
              simp [hn]
            · simp [show drop I D y = false from Bool.eq_false_iff.mpr dy]
          · simp [show drop I D x = false from Bool.eq_false_iff.mpr dx]
        · simp [show I.live y = false from Bool.eq_false_iff.mpr hy]
      · simp [show I.live x = false from Bool.eq_false_iff.mpr hx]
    · intro x
      by_cases hx : I.live x = true
      · by_cases dx : drop I D x = true
        · simp [dx]
        · by_cases ff : force I D x = true
          · have hn : ¬removed I.sourcePins (D : Set V) ⟨x,hx⟩ :=
              fun hd => dx ((drop_correct I D x).mpr hd)
            have hh := hc.2 ⟨x,hx⟩ hn ((force_correct I D ⟨x,hx⟩).mp ff)
            cases he : I.pins x with
            | none => simp [he]
            | some v => have hv := hh v he; simp [he,hv]
          · simp [show force I D x = false from Bool.eq_false_iff.mpr ff]
      · simp [show I.live x = false from Bool.eq_false_iff.mpr hx]

def stepPins (parent : V) (hp : parent ∉ D) (x : Fin n) : Option ↥((D : Set V)ᶜ) :=
  if force I D x then some ⟨parent,hp⟩ else
    match I.pins x with
    | none => none
    | some v => if hv : v ∈ D then none else some ⟨v,hv⟩

def step (parent : V) (hp : parent ∉ D) : Input ↥((D : Set V)ᶜ) n where
  adj := I.adj
  symm := I.symm
  loop := I.loop
  live x := I.live x && !(drop I D x)
  pins := stepPins I D parent hp

theorem step_live (parent : V) (hp : parent ∉ D) (x : Fin n) :
    (step I D parent hp).live x = true ↔
      I.live x = true ∧ ¬removed I.pins (D : Set V) x := by
  simp only [step,Bool.and_eq_true,Bool.not_eq_true']
  have hh := drop_correct I D x
  cases hd : drop I D x <;> simp_all

def sourceEquiv (parent : V) (hp : parent ∉ D) :
    (step I D parent hp).Vertex ≃
      {x : I.Vertex // ¬removed I.sourcePins (D : Set V) x} where
  toFun x := ⟨⟨x.val,((step_live I D parent hp x.val).mp x.property).1⟩,
    ((step_live I D parent hp x.val).mp x.property).2⟩
  invFun x := ⟨x.val.val,(step_live I D parent hp x.val.val).mpr
    ⟨x.val.property,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem stepPins_correct {G : SimpleGraph V} {parent : V}
    (hs : SiblingLeaves G (D : Set V) parent)
    (x : (step I D parent hs.parent_outside).Vertex) :
    (step I D parent hs.parent_outside).sourcePins x =
      restrictPins (prePins I.source I.sourcePins (D : Set V) parent)
        (prePins_outside hs) (sourceEquiv I D parent hs.parent_outside x) := by
  classical
  have hn : ¬removed I.pins (D : Set V) x.val :=
    ((step_live I D parent hs.parent_outside x.val).mp x.property).2
  by_cases hf : force I D x.val = true
  · have hh := (force_correct I D (sourceEquiv I D parent hs.parent_outside x).val).mp hf
    apply Option.ext
    intro v
    change _ = some v ↔ _ = some v
    rw [restrictPins_eq_some]
    rw [prePins,if_pos hh]
    simp [Input.sourcePins,step,stepPins,hf,Subtype.ext_iff]
  · have hh : ¬forced I.source I.sourcePins (D : Set V)
        (sourceEquiv I D parent hs.parent_outside x).val :=
      fun h => hf ((force_correct I D _).mpr h)
    apply Option.ext
    intro v
    change _ = some v ↔ _ = some v
    rw [restrictPins_eq_some]
    rw [prePins,if_neg hh]
    change _ = some v ↔ I.pins x.val = some v.val
    cases he : I.pins x.val with
    | none => simp [Input.sourcePins,step,stepPins,hf,he]
    | some z =>
      have hz : z ∉ D := fun hd => hn ⟨z,hd,he⟩
      simp [Input.sourcePins,step,stepPins,hf,he,hz,Subtype.ext_iff]

def reindexEquiv {X Y A : Type*} (S : SimpleGraph X) (T : SimpleGraph Y)
    (K : SimpleGraph A) (px : X → Option A) (py : Y → Option A)
    (e : X ≃ Y) (ha : ∀x y, S.Adj x y ↔ T.Adj (e x) (e y))
    (hp : ∀x, px x = py (e x)) :
    PinnedColoring T K py ≃ PinnedColoring S K px where
  toFun f := ⟨fun x => f.toFun (e x),fun h => f.map_adj ((ha _ _).mp h),
    fun x v hv => f.pin_eq _ v ((hp x).symm.trans hv)⟩
  invFun f := ⟨fun y => f.toFun (e.symm y),fun h =>
    f.map_adj ((ha _ _).mpr (by simpa using h)),fun y v hv =>
    f.pin_eq _ v ((hp (e.symm y)).trans (by simpa using hv))⟩
  left_inv f := by apply PinnedColoring.ext; funext x; simp
  right_inv f := by apply PinnedColoring.ext; funext x; simp

theorem step_count {G : SimpleGraph V} [Finite V] {p : ℕ} (hp : p.Prime)
    {parent : V} (hs : SiblingLeaves G (D : Set V) parent) (hd : D.card = p)
    (hc : consistent I D parent = true) :
    count I G ≡ count (step I D parent hs.parent_outside) (G.induce (D : Set V)ᶜ) [MOD p] := by
  have hcan := arbitrary_pins_delete hp hs (by simpa using hd)
    ((consistent_correct I D parent).mp hc)
  unfold count
  refine hcan.trans ?_
  have he := Nat.card_congr (reindexEquiv
    (step I D parent hs.parent_outside).source
    (I.source.induce {x | ¬removed I.sourcePins (D : Set V) x})
    (G.induce (D : Set V)ᶜ)
    (step I D parent hs.parent_outside).sourcePins
    (restrictPins (prePins I.source I.sourcePins (D : Set V) parent) (prePins_outside hs))
    (sourceEquiv I D parent hs.parent_outside) (fun _ _ => Iff.rfl)
    (stepPins_correct I D hs))
  exact he ▸ Nat.ModEq.refl _

theorem conflict_count {G : SimpleGraph V} [Finite V] {parent : V}
    (hs : SiblingLeaves G (D : Set V) parent)
    (hc : consistent I D parent = false) : count I G = 0 := by
  apply inconsistent_zero hs
  intro hh
  have ht := (consistent_correct I D parent).mpr hh
  rw [hc] at ht
  cases ht

/-- Materialize each source table once before another pruning instruction.
This prevents nested functional descriptions from repeatedly reevaluating earlier
flags. Arrays are query data; the graph laws are erased proofs. -/
def Input.cache (I : Input V n) : Input V n :=
  let rows := Array.ofFn fun x => Array.ofFn (I.adj x)
  let lives := Array.ofFn I.live
  let pins := Array.ofFn I.pins
  { adj := fun x y => (rows[x.val]'(by simp [rows]))[y.val]'(by simp [rows])
    symm := by intro x y; simpa [rows] using I.symm x y
    loop := by intro x; simpa [rows] using I.loop x
    live := fun x => lives[x.val]'(by simp [lives])
    pins := fun x => pins[x.val]'(by simp [pins]) }

@[simp] theorem Input.cache_eq (I : Input V n) : I.cache = I := by
  cases I
  simp [Input.cache]

/-- A fixed host-side deletion sequence with explicit finite colour batches.
All branching at query time is just the computed conflict bit. -/
inductive Program (p : ℕ) : {V : Type u} → SimpleGraph V → Type (u+1)
  | done {V} (G : SimpleGraph V) (ht : Terminal p G) : Program p G
  | erase {V} (G : SimpleGraph V) (D : Finset V) (parent : V)
      (hs : SiblingLeaves G (D : Set V) parent) (hd : D.card = p)
      (next : Program p (G.induce (D : Set V)ᶜ)) : Program p G

def Program.pruning {p : ℕ} : {V : Type u} → {G : SimpleGraph V} →
    Program p G → Pruning p G
  | _,_,.done G ht => .done G ht
  | _,_,.erase G D parent hs hd next =>
    .step G (D : Set _) parent hs (by simpa using hd) next.pruning

abbrev Program.Vertex {G : SimpleGraph V} (P : Program p G) := P.pruning.Vertex
def Program.graph {G : SimpleGraph V} (P : Program p G) := P.pruning.graph

def Program.run {p : ℕ} : {V : Type u} → [DecidableEq V] → {G : SimpleGraph V} →
    (P : Program p G) → Input V n → Option (Input P.Vertex n)
  | _,_,_,.done _ _,I => some I
  | _,_,_,.erase _ D parent hs _ next,I =>
    if consistent I D parent then next.run ((step I D parent hs.parent_outside).cache) else none

noncomputable def Program.answer {G : SimpleGraph V} (P : Program p G)
    (r : Option (Input P.Vertex n)) : ℕ :=
  match r with
  | none => 0
  | some J => count J P.graph

theorem Program.run_correct {G : SimpleGraph V} {p : ℕ} (hp : p.Prime)
    (P : Program p G) : ∀ [DecidableEq V] [Finite V] (I : Input V n),
    count I G ≡ P.answer (P.run I) [MOD p] := by
  induction P with
  | done G ht => intro _ _ I; exact Nat.ModEq.refl _
  | erase G D parent hs hd next ih =>
    intro _ _ I
    cases hc : consistent I D parent with
    | false =>
      have hz := conflict_count I D hs hc
      simpa [Program.run,Program.answer,hc,hz]
        using (Nat.ModEq.refl 0 : 0 ≡ 0 [MOD p])
    | true =>
      have hh := (step_count I D hp hs hd hc).trans (ih (step I D parent hs.parent_outside))
      simp only [Program.run,hc,Bool.true_eq,if_true,Input.cache_eq]
      cases hr : next.run (step I D parent hs.parent_outside) with
      | none => simpa [Program.answer,hr] using hh
      | some J => simpa [Program.answer,Program.graph,Program.pruning,Pruning.graph,hr] using hh

/-- Reverse reduction: only a fixed table of surviving colour codes changes. -/
def Program.lift {G : SimpleGraph V} (P : Program p G) (J : Input P.Vertex n) : Input V n where
  adj := J.adj
  symm := J.symm
  loop := J.loop
  live := J.live
  pins x := (J.pins x).map P.pruning.embed

theorem Program.lift_count {G : SimpleGraph V} [Finite V] {p : ℕ} (hp : p.Prime)
    (P : Program p G) (J : Input P.Vertex n) :
    count (P.lift J) G ≡ count J P.graph [MOD p] :=
  P.pruning.count_terminal_pins hp J.source J.sourcePins

/-- The machine never enlarges the numbered source domain. -/
theorem Program.source_capacity {G : SimpleGraph V} (P : Program p G)
    (I : Input V n) (J : Input P.Vertex n) (_h : P.run I = some J) :
    Fintype.card J.Vertex ≤ n := by
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)


/-- Scan original numbering in increasing order, retaining precisely the live vertices. -/
def Input.liveList (I : Input V n) : List (Fin n) :=
  (List.finRange n).filter I.live

def Input.compactEquiv (I : Input V n) : Fin I.liveList.length ≃ I.Vertex :=
  (List.Nodup.getEquiv I.liveList ((List.nodup_finRange n).filter _)).trans
  { toFun := fun x => ⟨x.val, by simpa [Input.liveList] using x.property⟩
    invFun := fun x => ⟨x.val, by simp [Input.liveList,x.property]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Ordinary numbered graph/pin output, with no dead domain flags.  Its order is
explicit: increasing original source number.  `List.Nodup.getEquiv` uses `get`
and `idxOf`, so both directions are executable finite scans. -/
def Input.compact (I : Input V n) : Input V I.liveList.length where
  adj x y := I.adj (I.compactEquiv x).val (I.compactEquiv y).val
  symm _ _ := I.symm _ _
  loop _ := I.loop _
  live _ := true
  pins x := I.pins (I.compactEquiv x).val

def Input.compactSourceEquiv (I : Input V n) : I.compact.Vertex ≃ I.Vertex where
  toFun x := I.compactEquiv x.val
  invFun x := ⟨I.compactEquiv.symm x,rfl⟩
  left_inv x := by apply Subtype.ext; exact I.compactEquiv.symm_apply_apply x.val
  right_inv x := I.compactEquiv.apply_symm_apply x

theorem Input.compact_count (I : Input V n) (G : SimpleGraph V) :
    count I.compact G = count I G := by
  exact (Nat.card_congr (reindexEquiv I.compact.source I.source G
    I.compact.sourcePins I.sourcePins I.compactSourceEquiv
    (fun _ _ => Iff.rfl) (fun _ => rfl))).symm

theorem Input.compact_size (I : Input V n) : I.liveList.length ≤ n := by
  simpa [Input.liveList] using (List.length_filter_le I.live (List.finRange n))

/-- Standard row/pin input: every numbered source vertex is initially present. -/
def Input.ofRows (adj : Fin n → Fin n → Bool)
    (hs : ∀ x y, adj x y = adj y x) (hl : ∀ x, adj x x = false)
    (pins : Fin n → Option V) : Input V n :=
  ⟨adj,hs,hl,fun _ => true,pins⟩

/-- Length of the fixed host-side list of pruning instructions. -/
def Program.depth {p : ℕ} : {V : Type u} → {G : SimpleGraph V} → Program p G → ℕ
  | _,_,.done _ _ => 0
  | _,_,.erase _ _ _ _ _ next => next.depth + 1

/-- Exhaustive scan envelope: conflict pairs, forcing at every consistency
vertex, and forcing at every output pin. Short circuit evaluation only removes
visits from these three complete scans. -/
def stepPairEnvelope (n : ℕ) : List (Fin n × Fin n) :=
  let pairs := (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x,y)
  pairs ++ pairs ++ pairs

theorem stepPairEnvelope_length (n : ℕ) : (stepPairEnvelope n).length = 3*n*n := by
  simp [stepPairEnvelope,List.length_flatMap]
  ring

/-- A deliberately loose primitive-operation budget. Fixed-host colour equality
and membership tables contribute a host-dependent constant. Compacting the final
live domain contributes a cubic term because linked-list `get` costs at most n.
The depth is fixed before a query arrives. -/
def Program.queryBudget {G : SimpleGraph V} (P : Program p G) (n : ℕ) : ℕ :=
  P.depth * (20*(n+1)^2) + 20*(n+1)^3

theorem Program.queryBudget_polynomial {G : SimpleGraph V} (P : Program p G) (n : ℕ) :
    P.queryBudget n = 20*n^3 + (20*P.depth+60)*n^2 +
      (40*P.depth+60)*n + (20*P.depth+20) := by
  unfold Program.queryBudget
  ring

def Program.vertexDecidableEq {p : ℕ} :
    {V : Type u} → [DecidableEq V] → {G : SimpleGraph V} →
      (P : Program p G) → DecidableEq P.Vertex
  | _,_,_,.done _ _ => inferInstance
  | _,_,_,.erase _ _ _ _ _ next => next.vertexDecidableEq

/-- Non-conflict output can be passed to an ordinary numbered graph oracle. -/
theorem Program.run_compact_correct {G : SimpleGraph V} [Finite V] {p : ℕ}
    (hp : p.Prime) (P : Program p G) (I : Input V n) (J : Input P.Vertex n)
    (hr : P.run I = some J) :
    count I G ≡ count J.compact P.graph [MOD p] := by
  letI := P.vertexDecidableEq
  rw [Input.compact_count]
  have hh := P.run_correct hp I
  simpa [hr,Program.answer] using hh


/-- Actual forward reduction entry point. None means the proved zero branch;
some is an ordinary all-live dense graph/pin table of at most n vertices. -/
def Program.output {G : SimpleGraph V} (P : Program p G) (I : Input V n) :
    Option (Σ m, Input P.Vertex m) :=
  letI := P.vertexDecidableEq
  (P.run I.cache).map fun J => ⟨J.liveList.length,J.compact.cache⟩

noncomputable def Program.outputAnswer {G : SimpleGraph V} (P : Program p G)
    (out : Option (Σ m, Input P.Vertex m)) : ℕ :=
  match out with
  | none => 0
  | some ⟨_,J⟩ => count J P.graph

theorem Program.output_correct {G : SimpleGraph V} [Finite V] {p : ℕ}
    (hp : p.Prime) (P : Program p G) (I : Input V n) :
    count I G ≡ P.outputAnswer (P.output I) [MOD p] := by
  letI := P.vertexDecidableEq
  have hh := P.run_correct hp I
  simp only [Program.output,Input.cache_eq]
  cases hr : P.run I with
  | none => simpa [Program.outputAnswer,Program.answer,hr] using hh
  | some J =>
    simpa [Program.outputAnswer,Program.answer,hr,Input.compact_count] using hh


def Input.allLiveEquiv (I : Input V n) (ha : ∀ x, I.live x = true) : I.Vertex ≃ Fin n where
  toFun x := x.val
  invFun x := ⟨x,ha x⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Input.all_live_count (I : Input V n) (ha : ∀ x, I.live x = true)
    (G : SimpleGraph V) : count I G = Nat.card (PinnedColoring I.graph G I.pins) := by
  exact (Nat.card_congr (reindexEquiv I.source I.graph G I.sourcePins I.pins
    (I.allLiveEquiv ha) (fun _ _ => Iff.rfl) (fun _ => rfl))).symm

theorem Program.output_standard {G : SimpleGraph V} (P : Program p G)
    (I : Input V n) {m : ℕ} (J : Input P.Vertex m) (hout : P.output I = some ⟨m,J⟩) :
    m ≤ n ∧ ∀ x, J.live x = true := by
  letI := P.vertexDecidableEq
  cases hr : P.run I with
  | none => simp [Program.output,hr] at hout
  | some K =>
    have he : (⟨K.liveList.length,K.compact⟩ : Σ m, Input P.Vertex m) = ⟨m,J⟩ := by
      simpa [Program.output,hr] using hout
    cases he
    exact ⟨K.compact_size,fun _ => rfl⟩

end HomPruneMachine
