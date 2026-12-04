
import HomTree
import HomPruneTerminal

open SimpleGraph SimpleGraph.Walk

namespace HomForestGeometry

variable {V : Type*} {G : SimpleGraph V} {a b c z w : V}

/-- A neighbor off the forward branch at the second vertex of a longest
path is a leaf. -/
theorem off_forward_is_leaf (hG : G.IsAcyclic) (hbc : G.Adj b c)
    (q : G.Walk c a) (hq : (q.cons hbc).IsPath)
    (hmax : ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ (q.cons hbc).length + 1)
    (hbz : G.Adj b z) (hzc : z ≠ c) :
    ∀ y, G.Adj z y ↔ y = b := by
  intro y
  constructor
  · intro hzy
    by_contra hy
    have hp := HomTree.extend_left_isPath hG hbc q hq hbz.symm hzc
    have hp' := HomTree.extend_left_isPath hG hbz.symm (q.cons hbc) hp hzy.symm hy
    have hl := hmax _ _ _ hp'
    simp only [SimpleGraph.Walk.length_cons] at hl
    omega
  · intro hy
    subst y
    exact hbz.symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem degree_le_terminal (p : ℕ) (ht : HomPrune.Terminal p G)
    {b c : V} (hbc : G.Adj b c)
    (hleaf : ∀ z, G.Adj b z → z ≠ c → z ∈ HomPrune.leavesAt G b) :
    G.degree b ≤ p := by
  classical
  have hsub : (G.neighborFinset b).erase c ⊆ (HomPrune.leavesAt G b).toFinset := by
    intro z hz
    obtain ⟨hzc, hzb⟩ := Finset.mem_erase.mp hz
    exact Set.mem_toFinset.mpr (hleaf z (by simpa using hzb) hzc)
  have hle := Finset.card_le_card hsub
  have hlt := HomPrune.terminal_leaf_bound ht b
  have hcm : c ∈ G.neighborFinset b := by simpa using hbc
  rw [Finset.card_erase_of_mem hcm] at hle
  have hd : (G.neighborFinset b).card = G.degree b := rfl
  rw [hd] at hle
  have hlc : (HomPrune.leavesAt G b).toFinset.card =
      Nat.card (HomPrune.leavesAt G b) := by simp [Nat.card_eq_fintype_card]
  rw [hlc] at hle
  omega

theorem degree_mod_ne_one {p d : ℕ} (hd : 2 ≤ d) (hup : d ≤ p) :
    d % p ≠ 1 := by
  by_cases he : d = p
  · simp [he]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega


theorem degree_ge_two {b x y : V} (hx : G.Adj b x) (hy : G.Adj b y) (hne : x ≠ y) :
    2 ≤ G.degree b := by
  classical
  have hs : ({x, y} : Finset V) ⊆ G.neighborFinset b := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hx
    · simpa using hy
  have hc := Finset.card_le_card hs
  simpa [Finset.card_pair hne] using hc

/-- The two neighbors used at a diameter's second vertex are distinct. -/
theorem second_degree_bounds (p : ℕ) (hG : G.IsAcyclic) (ht : HomPrune.Terminal p G)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (q : G.Walk c d) (hq : ((q.cons hbc).cons hab).IsPath)
    (hmax : ∀ x y (r : G.Walk x y), r.IsPath →
      r.length ≤ ((q.cons hbc).cons hab).length) :
    2 ≤ G.degree b ∧ G.degree b ≤ p := by
  have hac : a ≠ c := by
    have hnot := (cons_isPath_iff hab (q.cons hbc)).mp hq |>.2
    intro h
    exact hnot (by simp [support_cons, h])
  constructor
  · exact degree_ge_two hab.symm hbc hac
  · exact degree_le_terminal p ht hbc (fun z hbz hzc =>
      off_forward_is_leaf hG hbc q hq.of_cons
        (by simpa only [length_cons] using hmax) hbz hzc)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Longest simple paths exist in a finite graph, without connectedness. -/
theorem longest_path (v : V) :
    ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧
      ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ q.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ q.length = n
  have hz : P 0 := ⟨v, v, .nil, .nil, rfl⟩
  obtain ⟨a,b,q,hq,heq⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hz
  refine ⟨a,b,q,hq,?_⟩
  intro x y r hr
  rw [heq]
  exact Nat.le_findGreatest (Nat.le_of_lt hr.length_lt) ⟨x,y,r,hr,rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A known length-three path forces a genuine nonstar diameter. -/
theorem longest_path_at_least_three {x y : V} (q₀ : G.Walk x y)
    (hq₀ : q₀.IsPath) (h₀ : 3 ≤ q₀.length) :
    ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ 3 ≤ q.length ∧
      ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ q.length := by
  obtain ⟨a,b,q,hq,hmax⟩ := longest_path (G := G) x
  exact ⟨a,b,q,hq, h₀.trans (hmax x y q₀ hq₀),hmax⟩

#print axioms off_forward_is_leaf
#print axioms degree_le_terminal
#print axioms degree_mod_ne_one
#print axioms second_degree_bounds
#print axioms longest_path
#print axioms longest_path_at_least_three

end HomForestGeometry
