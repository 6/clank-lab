import Std

namespace TriangleGrid

/-- Commuting integer translations, including the coordinate translations. -/
structure Grid (A X : Type) where
  go : A → Int → X → X
  zero : ∀ a x, go a 0 x = x
  add : ∀ a i j x, go a i (go a j x) = go a (i+j) x
  comm : ∀ a b i j x, go a i (go b j x) = go b j (go a i x)

namespace Grid

variable {A X : Type} (G : Grid A X) (P : X → Prop)

def Intervals : Prop :=
  ∀ a x (i j k : Int), i ≤ j → j ≤ k →
    P (G.go a i x) → P (G.go a k x) → P (G.go a j x)

theorem ray (cv : G.Intervals P) (a : A) (x : X) (bad : ¬ P x) :
    ∃ d : Int, (d = 1 ∨ d = -1) ∧ ∀ k : Nat, ¬ P (G.go a (d * k) x) := by
  by_cases h : ∃ m : Nat, P (G.go a m x)
  · obtain ⟨m, hm⟩ := h
    refine ⟨-1, Or.inr rfl, ?_⟩
    intro k hk
    apply bad
    have t := cv a x (-1 * k) 0 m (by omega) (by omega) hk hm
    rwa [G.zero] at t
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro k hk
    rw [Int.one_mul] at hk
    exact h ⟨k, hk⟩

/-- A line has at most one entrance into the interval. -/
theorem entrance (cv : G.Intervals P) (a : A) (x : X) (i j : Int)
    (bi : ¬ P (G.go a i x)) (gi : P (G.go a (i+1) x))
    (bj : ¬ P (G.go a j x)) (gj : P (G.go a (j+1) x)) : i = j := by
  by_cases h : i < j
  · exact False.elim (bj (cv a x (i+1) j (j+1) (by omega) (by omega) gi gj))
  by_cases t : j < i
  · exact False.elim (bi (cv a x (j+1) i (i+1) (by omega) (by omega) gj gi))
  omega

def steps (a : A) (L : List (X → X)) (d : Int) : List (X → X) :=
  (List.range (L.length + 1)).flatMap fun (k : Nat) =>
    L.map fun w => w ∘ G.go a (d * k)

def tests : List A → List (X → X)
| [] => [id]
| a :: t => G.steps a (tests t) 1 ++ G.steps a (tests t) (-1)

theorem moves (ds : List A) (w : X → X) (hw : w ∈ G.tests ds)
    (b : A) (i : Int) (x : X) : w (G.go b i x) = G.go b i (w x) := by
  induction ds generalizing w x with
  | nil =>
    simp only [tests, List.mem_singleton] at hw
    rw [hw]
    rfl
  | cons a t ih =>
    rw [tests, List.mem_append] at hw
    rcases hw with h|h <;>
      obtain ⟨k, _, mem⟩ := List.mem_flatMap.mp h <;>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem <;>
      simp only [Function.comp_apply, G.comm a b, ih v hv]

theorem escape (cv : G.Intervals P) (ds : List A) (x : X) (bad : ¬ P x) :
    ∃ w ∈ G.tests ds, ¬ P (w x) ∧ ∀ a ∈ ds, ¬ P (G.go a 1 (w x)) := by
  classical
  induction ds generalizing x with
  | nil => exact ⟨id, by simp [tests], bad, by simp⟩
  | cons a t ih =>
    obtain ⟨d, hd, ray⟩ := G.ray P cv a x bad
    let L := G.tests t
    let R := List.range (L.length + 1)
    let y (k : Nat) := G.go a (d*k) x
    have pick (k : Nat) := ih (y k) (ray k)
    let f (k : Nat) := Classical.choose (pick k)
    have hf (k : Nat) : f k ∈ L ∧ ¬ P (f k (y k)) ∧
        ∀ b ∈ t, ¬ P (G.go b 1 (f k (y k))) := Classical.choose_spec (pick k)
    have mem (k : Nat) (hk : k ∈ R) : f k ∘ G.go a (d*k) ∈ G.tests (a::t) := by
      have m : f k ∘ G.go a (d*k) ∈ G.steps a L d :=
        List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨f k, (hf k).1, rfl⟩⟩
      rw [tests, List.mem_append]
      rcases hd with rfl|rfl
      · exact Or.inl m
      · exact Or.inr m
    by_cases some : ∃ k ∈ R, ¬ P (G.go a 1 (f k (y k)))
    · obtain ⟨k, hk, he⟩ := some
      refine ⟨_, mem k hk, (hf k).2.1, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|bt
      · exact he
      · exact (hf k).2.2 b bt
    have enter (k : Nat) (hk : k ∈ R) :
        ¬ P (G.go a (d*k) (f k x)) ∧ P (G.go a (d*k+1) (f k x)) := by
      have m : f k (y k) = G.go a (d*k) (f k x) :=
        G.moves t (f k) (hf k).1 a (d*k) x
      constructor
      · rw [← m]
        exact (hf k).2.1
      · have p : P (G.go a 1 (f k (y k))) :=
          Classical.byContradiction fun h => some ⟨k,hk,h⟩
        rwa [m, G.add, Int.add_comm] at p
    have unique : (R.map f).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (show R.Nodup from List.nodup_range)
      intro i j hi hj ne eq
      obtain ⟨bi,gi⟩ := enter i hi
      obtain ⟨bj,gj⟩ := enter j hj
      rw [eq] at bi gi
      have e := G.entrance P cv a (f j x) _ _ bi gi bj gj
      apply ne
      rcases hd with rfl|rfl <;> omega
    have too := unique.length_le_of_subset (l₂ := L) (by
      intro w hw
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
      exact (hf k).1)
    simp [R] at too
    omega

/-- A finite test depending only on the list of directions and the action. -/
theorem cover (cv : G.Intervals P) (ds : List A) (x : X)
    (hit : ∀ w ∈ G.tests ds, ∃ a ∈ ds, P (G.go a 1 (w x))) : P x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨w, hw, _, avoid⟩ := G.escape P cv ds x h
  obtain ⟨a, ha, good⟩ := hit w hw
  exact avoid a ha good

#print axioms cover
end Grid
end TriangleGrid
