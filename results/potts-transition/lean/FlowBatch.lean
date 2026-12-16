import FlowMove

/- An interface in terms of weighted moves alone. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
variable {α ε : Type} [DecidableEq ε]

structure Batch (α ε : Type) where
  xs : List α
  edge : α → ε
  signed : α → Rat
  mass : α → Rat
  peak : Rat
  fee : Rat

def Batch.layer (b : Batch α ε) : Layer ε := ⟨b.fee, load b.xs b.edge b.signed⟩

def Batch.pay (b : Batch α ε) (v : ε → Rat) :=
  total b.xs (fun x => b.signed x * v (b.edge x))

def Batch.Valid (b : Batch α ε) (es : List ε) (B : Rat) : Prop :=
  (∀ x ∈ b.xs, b.edge x ∈ es) ∧
  (∀ x ∈ b.xs, -b.mass x ≤ b.signed x ∧ b.signed x ≤ b.mass x) ∧
  (∀ e ∈ es, load b.xs b.edge b.mass e ≤ b.peak) ∧
  0 < b.fee ∧ b.peak * total b.xs b.mass ≤ B * b.fee * b.fee

theorem pair_batches (es : List ε) (he : es.Nodup) (ls : List (Batch α ε))
    (v : ε → Rat) (hs : ∀ b ∈ ls, ∀ x ∈ b.xs, b.edge x ∈ es) :
    dot es (current (ls.map Batch.layer)) v = total ls (fun b => b.pay v) := by
  induction ls with
  | nil =>
    clear he hs
    induction es <;> simp_all [dot,current,total,Rat.zero_mul,Rat.zero_add]
  | cons b ls ih =>
    have ht := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hb : dot es b.layer.current v = b.pay v :=
      pair_load es he _ _ _ _ (hs b (by simp))
    change _ = b.pay v + total ls _
    rw [← hb,← ht]
    unfold dot
    change total es _ = total es _ + total es _
    rw [add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    simp [current,total,Rat.add_mul]

open scoped Classical in
theorem transport_of_moves {d q N : Nat} {bs rs : List (V d)} {j : Fin q}
    (ls : List (Batch α (Edge d)))
    (cost : total ls Batch.fee ≤ 1)
    (valid : ∀ b ∈ ls, b.Valid (edges d N) ↑(4*(bs.length * strength d)*strength d : Nat))
    (balance : ∀ s, (rs.length : Rat) *
      (total ls (fun b => b.pay (diff N (lamp j s))) + ↑(source N bs j s)) =
      ↑(bs.length * strength d * (2*d) * marksAt N rs j rs.length s : Nat)) :
    Transport N bs rs j := by
  apply transport_of_layers (ls.map Batch.layer)
  · simpa [total,List.map_map,Function.comp_def,Batch.layer] using cost
  · intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hs,hm,hp,hf,hc⟩ := valid b hb
    exact ⟨hf,Rat.le_trans (load_bound _ (edges_nodup d N) _ _ _ _ _ hs hm hp) hc⟩
  · intro s
    rw [pair_batches _ (edges_nodup d N) _ _ (fun b hb => (valid b hb).1)]
    exact balance s

#print axioms transport_of_moves
end Potts.FlowTest
