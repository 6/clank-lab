import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Tour.Cube

/-! The working notion of Hamilton circuit agrees with Mathlib's. -/
namespace Alternating
set_option autoImplicit false
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem isHamiltonian_of_ham {G : SimpleGraph V} (v : V)
    (h : Ham (fun _ : V => True) G.Adj) : G.IsHamiltonian := by
  classical
  obtain ⟨R, t, fit⟩ := h
  let H : SimpleGraph V := ⟨R, ⟨fun _ _ r => t.sym r⟩, ⟨fun x r => t.ne r rfl⟩⟩
  have hle : H ≤ G := fun _ _ r => fit r
  have cyc : H.IsCycles := by
    intro x _
    obtain ⟨y, z, ne, D⟩ := t.two (x := x) trivial
    have : H.neighborSet x = {y, z} := by ext w; exact D w
    rw [this, Set.ncard_pair ne]
  have con : ∀ x, H.Reachable v x := by
    intro x
    have := t.conn (fun x => H.Reachable v x) (by
      intro a b r
      exact propext ⟨fun s => s.trans (Adj.reachable (G := H) r),
        fun s => s.trans (Adj.reachable (G := H) r).symm⟩) (x := v) (y := x) trivial trivial
    exact this.mp (Reachable.refl v)
  have ne : (H.neighborSet v).Nonempty := by
    obtain ⟨y, z, _, D⟩ := t.two (x := v) trivial
    exact ⟨y, (D y).mpr (.inl rfl)⟩
  obtain ⟨p, pc, pv⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) (v := v) rfl ne
  intro _
  refine ⟨v, p.mapLe hle, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨pc.mapLe hle, fun a => ?_⟩
  have ms : a ∈ p.support := by
    rw [← Walk.mem_verts_toSubgraph, pv]
    exact ConnectedComponent.sound (con a).symm
  have mt : a ∈ p.support.tail := by
    rw [← Walk.cons_tail_support, List.mem_cons] at ms
    rcases ms with rfl | ms
    · exact Walk.end_mem_tail_support pc.not_nil
    · exact ms
  rw [Walk.support_mapLe_eq_support]
  exact List.count_eq_one_of_mem pc.support_nodup mt

theorem ham_of_isHamiltonian {G : SimpleGraph V} (hc : Fintype.card V ≠ 1)
    (h : G.IsHamiltonian) : Ham (fun _ : V => True) G.Adj := by
  obtain ⟨a, p, hp⟩ := h hc
  have cyc := hp.isCycle
  have len := cyc.three_le_length
  have all : ∀ x, x ∈ p.support.tail := fun x =>
    List.count_pos_iff.mp (by
      rw [(Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mp hp).2 x]
      exact Nat.one_pos)
  have ch : p.support.IsChain G.Adj := p.isChain_adj_support
  rw [← Walk.cons_tail_support] at ch
  have ne : p.support.tail ≠ [] := by
    intro e; have := all a; simp [e] at this
  have la : p.support.tail.getLast? = some a := by
    rw [List.getLast?_eq_getLast_of_ne_nil ne, List.getLast_tail, Walk.getLast_support]
  refine ham_of_chain p.support.tail (by simp; omega) cyc.support_nodup
    (fun x => ⟨fun _ => all x, fun _ => trivial⟩) (fun _ _ h => h.symm) ch.tail ?_
  intro x hx b hb
  rw [la] at hx
  cases hx
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil ne
  rw [hl] at ch hb
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  exact (List.isChain_cons_cons.mp ch).1

end Alternating
