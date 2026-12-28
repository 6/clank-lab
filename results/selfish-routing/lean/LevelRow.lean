import RowLoss

/-! Only the non-prefix levels enter the row. Requiring positive
levels at sites of zero probability would exclude the clipped laws. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset Function TripleLaw

variable {g : Grid} {D Z n : ℕ} {s : Params} {P : Fin g.m → Law ℕ}
  {e : ℕ → Fin g.m}

def Ready (s : Params) (D : ℕ) (x : Fin g.m → ℕ) :=
  ∀ i : Fin g.m, D ≤ i.val → 1 ≤ x i ∧ x i ≤ s.L

theorem Ready.update {x : Fin g.m → ℕ} (hx : s.Ready D x) (i : Fin g.m)
    {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ s.L) : s.Ready D (Function.update x i a) := by
  intro j hj
  by_cases he : j = i
  · subst j; simpa using And.intro ha ha'
  · rw [Function.update_of_ne he]
    exact hx j hj

theorem Ready.grid {x : Fin g.m → ℕ} (hx : s.Ready D x) (h : s.Levels g)
    {z : ℝ} (hz : z ∈ g.S) : g.has (s.row D z x) := by
  intro i
  unfold row
  split
  · exact hz
  next hi =>
    obtain ⟨hl,hu⟩ := hx i (le_of_not_gt hi)
    exact h _ hl hu

structure Table (s : Params) (P : Fin g.m → Law ℕ) (e : ℕ → Fin g.m) (D n Z : ℕ) :
    Prop where
  levels : s.Levels g
  prefix_grid : ∀ l ≤ Z, WalkBudget.z g.s l ∈ g.S
  span : (Z:ℝ)*g.s = 1/4
  step : (D:ℝ)*g.s = s.τ
  ready : ∀ x, (prod P).live x → s.Ready D x
  start : ∀ i < n, D ≤ (e i).val
  sorted : ∀ i j, i < j → j < n → e i < e j
  box : ∀ i < n, Box s (P (e i))

theorem Table.slice (d : Table s P e D n Z) {l : ℕ} (hl : l ≤ Z) :
    Slice s P e D n (WalkBudget.z g.s l) :=
  ⟨d.levels, fun x hx => (d.ready x hx).grid d.levels (d.prefix_grid l hl),
    d.start, d.sorted, d.box⟩

theorem Table.read (d : Table s P e D n Z) (x : Fin g.m → ℕ) (z : ℝ) (i : ℕ) (hi : i < n) :
    s.row D z x (e i) = s.p ((x ∘ e) i) := by
  simp only [row, ite_eq_right (not_lt_of_ge (d.start i hi)), comp_apply]

def Edits {m : ℕ} (D k : ℕ) (x y : Fin m → ℕ) :=
  ∃ F : Finset (Fin m), F.card ≤ k ∧ (∀ i ∈ F, D ≤ i.val) ∧ ∀ i ∉ F, x i = y i

theorem Edits.refl {m k : ℕ} (x : Fin m → ℕ) : Edits D k x x :=
  ⟨∅, by simp, by simp, fun _ _ => rfl⟩

theorem Edits.trans {m k l : ℕ} {x y z : Fin m → ℕ}
    (h : Edits D k x y) (h' : Edits D l y z) : Edits D (k+l) x z := by
  obtain ⟨F,hF,hf,hx⟩ := h
  obtain ⟨G,hG,hg,hy⟩ := h'
  refine ⟨F ∪ G, (card_union_le ..).trans (Nat.add_le_add hF hG), ?_, ?_⟩
  · exact fun i hi => (mem_union.mp hi).elim (hf i) (hg i)
  · intro i hi
    rw [mem_union, not_or] at hi
    exact (hx i hi.1).trans (hy i hi.2)

theorem Edits.one {m : ℕ} {x y : Fin m → ℕ} {i : Fin m} (hi : D ≤ i.val)
    (h : ∀ u, u ≠ i → x u = y u) : Edits D 1 x y := by
  exact ⟨{i}, by simp, by simpa, fun j hj => h j (by simpa using hj)⟩

theorem Edits.two {m : ℕ} {x y : Fin m → ℕ} {i j : Fin m} (hi : D ≤ i.val)
    (hj : D ≤ j.val) (h : ∀ u, u ≠ i → u ≠ j → x u = y u) : Edits D 2 x y := by
  refine ⟨{i,j}, (card_insert_le ..).trans (by simp), ?_, ?_⟩
  · simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl) <;> assumption
  · intro u hu
    simp only [mem_insert, mem_singleton, not_or] at hu
    exact h u hu.1 hu.2

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Table.slice
#print axioms Traffic.V2.LevelWeights.Params.Edits.trans

namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset Function TripleLaw
variable {g : Grid} {D Z n : ℕ} {s : Params} {P : Fin g.m → Law ℕ} {e : ℕ → Fin g.m}

def enlarge (P : Fin g.m → Law ℕ) (D k : ℕ) (small : (Fin g.m → ℕ) → Prop)
    (x : Fin g.m → ℕ) :=
  ∃ y, (prod P).live y ∧ small y ∧ Edits D k x y

theorem Table.slack (d : Table s P e D n Z) (small : (Fin g.m → ℕ) → Prop) :
    Slack P e n small (enlarge P D 3 small) := by
  intro x y _ hy hs i j k hij hjk hk ha
  have hj := hjk.trans hk
  refine ⟨y, hy, hs, {e i,e j,e k}, (card_insert_le ..).trans ?_, ?_, ?_⟩
  · have h := card_insert_le (e j) ({e k} : Finset (Fin g.m))
    rw [card_singleton] at h
    omega
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact d.start i (hij.trans hj)
    · exact d.start j hj
    · exact d.start k hk
  · intro u hu
    simp only [mem_insert, mem_singleton, not_or] at hu
    exact ha u hu.1 hu.2.1 hu.2.2

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Table.slack
