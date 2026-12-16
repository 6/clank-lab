import FlowBatch

/- Move witnesses can live in an unwrapped box,
even for a source on the seam. Only edge tails need a common box. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
open Transfer (wrapUnique wrapStepCongr wrapWrap wrapMem)
open scoped Classical
variable {α : Type} {d q N : Nat}

theorem wrap_inj {x y : V d} (o : V d)
    (hx : ∀ i, (x i - o i).natAbs ≤ N) (hy : ∀ i, (y i - o i).natAbs ≤ N)
    (h : wrap N x = wrap N y) : x = y := by
  funext i
  let m : Int := ↑(2*N+1 : Nat)
  have he := congrArg (fun a : Int => (a - o i % m) % m) (wrapUnique h i)
  change ((x i + N) % m - o i % m) % m = ((y i + N) % m - o i % m) % m at he
  have hxi := hx i
  have hyi := hy i
  dsimp [m] at he
  rw [← Int.sub_emod, ← Int.sub_emod,
    Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

def projectEdge (N : Nat) (e : Edge d) : Edge d := (wrap N e.1, e.2)

theorem project_tip (N : Nat) (e : Edge d) :
    tip N (projectEdge N e) = wrap N (step e.1 e.2 1) :=
  wrapStepCongr (wrapWrap N e.1) e.2 1

def Batch.wrapped (N : Nat) (b : Batch α (Edge d)) : Batch α (Edge d) :=
  { b with edge := fun x => projectEdge N (b.edge x) }

def Batch.Lifted (N : Nat) (b : Batch α (Edge d)) (B : Rat) : Prop :=
  (∃ o : V d, ∀ x ∈ b.xs, ∀ i, ((b.edge x).1 i - o i).natAbs ≤ N) ∧
  (∀ x ∈ b.xs, -b.mass x ≤ b.signed x ∧ b.signed x ≤ b.mass x) ∧
  (∀ e, load b.xs b.edge b.mass e ≤ b.peak) ∧
  0 ≤ b.peak ∧ 0 < b.fee ∧ b.peak * total b.xs b.mass ≤ B * b.fee * b.fee

private theorem load_missing {ε : Type} [DecidableEq ε] (xs : List α)
    (edge : α → ε) (g : α → Rat) (e : ε) (h : ∀ x ∈ xs, e ≠ edge x) :
    load xs edge g e = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if e = edge x then g x else 0) + load xs edge g e = 0
    rw [ite_eq_right (h x (by simp)), ih (fun y hy => h y (by simp [hy])), Rat.zero_add]

theorem Batch.valid_wrapped {b : Batch α (Edge d)} {B : Rat} (h : b.Lifted N B) :
    (b.wrapped N).Valid (edges d N) B := by
  obtain ⟨⟨o,ho⟩,hm,hp,hz,hf,hc⟩ := h
  refine ⟨fun x _ => (mem_edges _).mpr (wrapMem N (b.edge x).1),hm,?_,hf,hc⟩
  intro e _
  by_cases hex : ∃ x ∈ b.xs, e = projectEdge N (b.edge x)
  · obtain ⟨x,hx,rfl⟩ := hex
    suffices load (b.wrapped N).xs (b.wrapped N).edge (b.wrapped N).mass
        (projectEdge N (b.edge x)) = load b.xs b.edge b.mass (b.edge x) by
      rw [this]
      exact hp _
    unfold load total
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    have he : projectEdge N (b.edge x) = projectEdge N (b.edge y) ↔ b.edge x = b.edge y :=
      ⟨fun he => Prod.ext (wrap_inj o (ho x hx) (ho y hy) (congrArg Prod.fst he))
        (show (projectEdge N (b.edge x)).2 = (projectEdge N (b.edge y)).2 from congrArg Prod.snd he), congrArg (projectEdge N)⟩
    simp only [wrapped, he]
  · simp only [wrapped]
    rw [load_missing _ _ _ _ (fun x hx he => hex ⟨x,hx,he⟩)]
    exact hz

def Batch.latticePay (b : Batch α (Edge d)) (p : V d → Rat) :=
  b.pay (grad Prod.fst (fun e => step e.1 e.2 1) p)

theorem Batch.pay_wrapped (N : Nat) (b : Batch α (Edge d)) (p : V d → Rat) :
    (b.wrapped N).pay (diff N p) = b.latticePay (fun x => p (wrap N x)) := by
  unfold latticePay pay total
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [wrapped, diff, grad, project_tip]
  rfl

theorem transport_of_lifts {bs rs : List (V d)} {j : Fin q}
    (ls : List (Batch α (Edge d)))
    (cost : total ls Batch.fee ≤ 1)
    (valid : ∀ b ∈ ls, b.Lifted N ↑(4*(bs.length * strength d)*strength d : Nat))
    (balance : ∀ s, (rs.length : Rat) *
      (total ls (fun b => b.latticePay (fun x => lamp j s (wrap N x))) + ↑(source N bs j s)) =
      ↑(bs.length * strength d * (2*d) * marksAt N rs j rs.length s : Nat)) :
    Transport N bs rs j := by
  apply transport_of_moves (ls.map (Batch.wrapped N))
  · simpa [total,List.map_map,Function.comp_def,Batch.wrapped] using cost
  · intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact Batch.valid_wrapped (valid b hb)
  · intro s
    simp only [total,List.map_map,Function.comp_def,Batch.pay_wrapped]
    exact balance s

#print axioms wrap_inj
#print axioms transport_of_lifts
end Potts.FlowTest
