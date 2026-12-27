import Challenge
import Star.ICIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
The dictionary between colorings of the graph `star n` and lists of labels.
A list of labels records for each arm the label next to the center and the
label at the far end.
-/

namespace SubdividedStar

open Spider SimpleGraph

variable {n : ℕ}

theorem adj_center {v} : (star n).Adj none v ↔ ∃ i, v = some (i, false) := by
  simp only [star, fromRel_adj]
  constructor
  · rintro ⟨_, ⟨i, h | h⟩ | ⟨i, h | h⟩⟩ <;> simp_all
  · rintro ⟨i, rfl⟩
    exact ⟨by simp, Or.inl ⟨i, by simp⟩⟩

theorem adj_far {i : Fin n} {v} : (star n).Adj (some (i, true)) v ↔ v = some (i, false) := by
  simp only [star, fromRel_adj]
  constructor
  · rintro ⟨_, ⟨j, h | h⟩ | ⟨j, h | h⟩⟩ <;> simp_all
  · rintro rfl
    exact ⟨by simp, Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem adj_arm {p q : Fin n × Bool} (h : (star n).Adj (some p) (some q)) : p.1 = q.1 := by
  simp only [star, fromRel_adj] at h
  obtain ⟨_, ⟨j, h | h⟩ | ⟨j, h | h⟩⟩ := h <;> simp_all

/-- The labels of a coloring, arm by arm. -/
def arms (f : Option (Fin n × Bool) → ℕ) : List Arm :=
  List.ofFn fun i => (f (some (i, false)), f (some (i, true)))

theorem weight_ofFn (g : Fin n → Arm) : weight (List.ofFn g) = ∑ i, ((g i).1 + (g i).2) := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]; rfl

theorem total_eq (f : Option (Fin n × Bool) → ℕ) : ∑ v, f v = f none + weight (arms f) := by
  rw [arms, weight_ofFn, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm]

/-- Centered weights correspond to a choice, on each arm, of nothing, the inner vertex or
both vertices. -/
theorem centered_ofFn (g : Fin n → Arm) (t : ℕ) : CenteredWeight (List.ofFn g) t ↔
    ∃ x y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧
      t = ∑ i, ((if x i then (g i).1 else 0) + if y i then (g i).2 else 0) := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro h
      rw [List.ofFn_zero] at h
      cases h
      exact ⟨fun _ => true, fun _ => true, by simp, by simp⟩
    · rintro ⟨x, y, _, rfl⟩
      simpa using CenteredWeight.none
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · intro h
      cases h with
      | omitArm _ h =>
        obtain ⟨x, y, hxy, rfl⟩ := (ih _ _).mp h
        refine ⟨Fin.cons false x, Fin.cons false y, Fin.cases (by simp) (by simpa using hxy), ?_⟩
        simp [Fin.sum_univ_succ]
      | inner _ h =>
        obtain ⟨x, y, hxy, rfl⟩ := (ih _ _).mp h
        refine ⟨Fin.cons true x, Fin.cons false y, Fin.cases (by simp) (by simpa using hxy), ?_⟩
        simp [Fin.sum_univ_succ, add_comm]
      | both _ h =>
        obtain ⟨x, y, hxy, rfl⟩ := (ih _ _).mp h
        refine ⟨Fin.cons true x, Fin.cons true y, Fin.cases (by simp) (by simpa using hxy), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_true]
        omega
    · rintro ⟨x, y, hxy, rfl⟩
      have h := (ih (fun i => g i.succ) _).mpr
        ⟨fun i => x i.succ, fun i => y i.succ, fun i => hxy i.succ, rfl⟩
      rw [Fin.sum_univ_succ, Nat.add_comm (_ + _) (Finset.sum _ _)]
      have h0 := hxy 0
      cases hx : x 0 <;> cases hy : y 0
      · simpa using CenteredWeight.omitArm (g 0) h
      · simp [hx, hy] at h0
      · simpa using CenteredWeight.inner (g 0) h
      · simpa [add_assoc] using CenteredWeight.both (g 0) h

open Classical in
theorem sum_verts (f : Option (Fin n × Bool) → ℕ) (S : Set (Option (Fin n × Bool))) :
    ∑ v with v ∈ S, f v = (if none ∈ S then f none else 0) +
      ∑ i, ((if some (i, false) ∈ S then f (some (i, false)) else 0) +
        if some (i, true) ∈ S then f (some (i, true)) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm]

theorem exists_adj {V : Type} {G : SimpleGraph V} {H : G.Subgraph} (hH : H.Connected) {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) : ∃ w, H.Adj u w := by
  obtain ⟨p⟩ := hH.coe.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact absurd rfl huv
  | cons h _ => exact ⟨_, h⟩

/-- A connected subgraph avoiding the center lies on one arm. -/
theorem same_arm {H : (star n).Subgraph} (hH : H.Connected) (h0 : none ∉ H.verts)
    {p q : Fin n × Bool} (hp : some p ∈ H.verts) (hq : some q ∈ H.verts) : p.1 = q.1 := by
  obtain ⟨w⟩ := hH.coe.preconnected ⟨some p, hp⟩ ⟨some q, hq⟩
  have key : ∀ {u v : H.verts}, H.coe.Walk u v →
      ∀ p q, (u : Option (Fin n × Bool)) = some p → (v : Option (Fin n × Bool)) = some q →
        p.1 = q.1 := by
    intro u v w
    induction w with
    | nil => intro p q h h'; rw [h] at h'; cases h'; rfl
    | @cons u v _ h _ ih =>
      intro p q hu hv
      obtain ⟨v, hv'⟩ := v
      cases v with
      | none => exact absurd hv' h0
      | some r =>
        have a := H.adj_sub h
        simp only [hu] at a
        exact (adj_arm a).trans (ih r q rfl hv)
  exact key w p q rfl rfl

theorem connected_center {S : Set (Option (Fin n × Bool))} (h0 : none ∈ S)
    (h : ∀ i, some (i, true) ∈ S → some (i, false) ∈ S) :
    ((⊤ : (star n).Subgraph).induce S).Connected := by
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨none, h0⟩, ?_⟩⟩
  have near : ∀ i (hi : some (i, false) ∈ S),
      ((⊤ : (star n).Subgraph).induce S).coe.Adj ⟨none, h0⟩ ⟨some (i, false), hi⟩ := fun i hi =>
    ⟨h0, hi, adj_center.mpr ⟨i, rfl⟩⟩
  rintro ⟨_ | ⟨i, _ | _⟩, hv⟩
  · exact Reachable.refl _
  · exact (near i hv).reachable
  · have far : ((⊤ : (star n).Subgraph).induce S).coe.Adj ⟨some (i, false), h i hv⟩
        ⟨some (i, true), hv⟩ := ⟨h i hv, hv, (adj_far.mpr rfl).symm⟩
    exact (near i (h i hv)).reachable.trans far.reachable

open Classical in
/-- The weights of connected subgraphs of `star n` are those in the list form. -/
theorem weight_iff (f : Option (Fin n × Bool) → ℕ) (k : ℕ) :
    (∃ H : (star n).Subgraph, H.Connected ∧ ∑ v with v ∈ H.verts, f v = k) ↔
      ConnectedWeight (f none) (arms f) k := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    rw [sum_verts]
    by_cases h0 : none ∈ H.verts
    · rw [ite_eq_left h0]
      refine ConnectedWeight.center ((centered_ofFn _ _).mpr
        ⟨fun i => decide (some (i, false) ∈ H.verts), fun i => decide (some (i, true) ∈ H.verts),
          fun i hi => ?_, by simp⟩)
      obtain ⟨w, hw⟩ := exists_adj hH (of_decide_eq_true hi) h0 (by simp)
      have hw' := adj_far.mp (H.adj_sub hw)
      exact decide_eq_true (hw' ▸ H.edge_vert hw.symm)
    · obtain ⟨v, hv⟩ := hH.nonempty
      obtain _ | p := v
      · exact absurd hv h0
      rw [ite_eq_right h0, zero_add, Finset.sum_eq_single p.1]
      · have hm : (f (some (p.1, false)), f (some (p.1, true))) ∈ arms f :=
          List.mem_ofFn.mpr ⟨p.1, rfl⟩
        obtain ⟨i, b⟩ := p
        by_cases h1 : some (i, false) ∈ H.verts <;> by_cases h2 : some (i, true) ∈ H.verts
        · simpa [h1, h2] using ConnectedWeight.arm (ArmWeight.both _ hm)
        · simpa [h1, h2] using ConnectedWeight.arm (ArmWeight.inner _ hm)
        · simpa [h1, h2] using ConnectedWeight.arm (ArmWeight.outer _ hm)
        · cases b
          · exact absurd hv h1
          · exact absurd hv h2
      · intro i _ hi
        apply Eq.trans _ (Nat.add_zero 0)
        rw [ite_eq_right fun h => hi (same_arm hH h0 h hv), ite_eq_right fun h => hi (same_arm hH h0 h hv)]
      · simp
  · intro h
    cases h with
    | center h =>
      obtain ⟨x, y, hxy, rfl⟩ := (centered_ofFn _ _).mp h
      let S : Set (Option (Fin n × Bool)) :=
        {v | ∀ p, v = some p → (if p.2 then y p.1 else x p.1) = true}
      refine ⟨(⊤ : (star n).Subgraph).induce S, connected_center (by simp [S]) ?_, ?_⟩
      · intro i hi
        simpa [S] using hxy i (by simpa [S] using hi)
      · rw [sum_verts]
        simp [S]
    | arm h =>
      cases h with
      | inner p hp =>
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact ⟨(star n).singletonSubgraph (some (i, false)), Subgraph.singletonSubgraph_connected,
          by simp [Finset.sum_filter]⟩
      | outer p hp =>
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact ⟨(star n).singletonSubgraph (some (i, true)), Subgraph.singletonSubgraph_connected,
          by simp [Finset.sum_filter]⟩
      | both p hp =>
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        refine ⟨(star n).subgraphOfAdj (adj_far.mpr rfl).symm,
          Subgraph.subgraphOfAdj_connected (adj_far (i := i).mpr rfl).symm, ?_⟩
        have e : (Finset.univ.filter fun v => v ∈ ((star n).subgraphOfAdj
            (adj_far (i := i).mpr rfl).symm).verts) = {some (i, false), some (i, true)} := by
          ext v; simp
        rw [e, Finset.sum_pair (by simp)]

theorem isICColoring_iff (f : Option (Fin n × Bool) → ℕ) :
    IsICColoring (star n) f ↔ ICColoring (f none) (arms f) := by
  have pos : (∀ v, 0 < f v) ↔ 0 < f none ∧ ∀ p ∈ arms f, 0 < p.1 ∧ 0 < p.2 := by
    constructor
    · refine fun h => ⟨h _, fun p hp => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨h _, h _⟩
    · rintro ⟨h0, h⟩ (_ | ⟨i, _ | _⟩)
      · exact h0
      · exact (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).1
      · exact (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).2
  unfold IsICColoring ICColoring
  rw [pos, total_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun _ => forall_congr' fun _ => weight_iff f k

/-- Every list of `n` pairs of labels comes from a function on the vertices of `star n`. -/
theorem exists_arms (c : ℕ) (A : List Arm) (h : A.length = n) :
    ∃ f : Option (Fin n × Bool) → ℕ, f none = c ∧ arms f = A := by
  subst h
  refine ⟨fun v => v.elim c fun p => if p.2 then (A.get p.1).2 else (A.get p.1).1, rfl, ?_⟩
  simp [arms]

theorem hasICIndex_of_list {m : ℕ} (h : Spider.HasICIndex n m) : HasICIndex (star n) m := by
  obtain ⟨⟨c, A, hA, hc, hm⟩, hmax⟩ := h
  constructor
  · obtain ⟨f, rfl, rfl⟩ := exists_arms c A hA
    exact ⟨f, (isICColoring_iff f).mpr hc, by rw [total_eq, hm]⟩
  · rintro s ⟨f, hf, rfl⟩
    rw [total_eq]
    exact hmax _ _ (by simp [arms]) ((isICColoring_iff f).mp hf)

end SubdividedStar
