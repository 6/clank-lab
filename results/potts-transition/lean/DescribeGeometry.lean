/- Finite Potts estimates. -/
import Paths
import Balls

namespace Potts
namespace Describe

variable {d q : Nat}

theorem distSymm (x y : V d) : dist x y = dist y x := by
  unfold dist
  congr 1
  apply List.map_congr_left
  intro i _
  have h : x i - y i = -(y i - x i) := by omega
  rw [h, Int.natAbs_neg]

def Separated (x y : V d) : Prop := 2 * d^2 + 20 < dist x y

theorem separatedSymm {a b : V d} (h : Separated a b) : Separated b a := by
  simpa only [Separated, distSymm b a] using h

theorem separatedBalls {a b x y : V d} (h : Separated a b)
    (hx : dist a x ≤ d^2) (hy : dist b y ≤ d^2) : 20 < dist x y := by
  have ht := geometry_dist_triangle a x b
  have hu := geometry_dist_triangle x y b
  rw [distSymm y b] at hu
  unfold Separated at h
  omega

theorem leavesRadius {a : V d} {k : Nat} {xs : List (V d)}
    (h : Leaves a k xs) : ∀ x ∈ xs, dist a x + d^2 ≤ R d k := by
  induction h with
  | leaf x =>
    intro y hy
    obtain rfl : y = x := List.mem_singleton.mp hy
    simp [geometry_dist_self, R]
  | @fork a b k l r hab _ _ hl hr =>
    intro x hx
    have hR : R d (k+1) = 8 * R d k := by unfold R; rw [Nat.pow_succ 8 k]; ac_rfl
    rw [hR]
    rcases List.mem_append.mp hx with hx | hx
    · have := hl x hx
      omega
    · have := hr x hx
      have := geometry_dist_triangle a b x
      omega

theorem leavesSeparated (hd : 11 ≤ d^2) {a : V d} {k : Nat} {xs : List (V d)}
    (h : Leaves a k xs) : xs.Pairwise Separated := by
  induction h with
  | leaf a => simp
  | @fork a b k l r hab hleft hright hl hr =>
    refine List.pairwise_append.mpr ⟨hl, hr, ?_⟩
    intro x hx y hy
    have hxl := leavesRadius hleft x hx
    have hyr := leavesRadius hright y hy
    have hxyt := geometry_dist_triangle a x b
    have hybt := geometry_dist_triangle x y b
    rw [distSymm y b] at hybt
    unfold Separated
    omega

theorem sepOfMem {xs : List (V d)} (h : xs.Pairwise Separated)
    {x y : V d} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : Separated x y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with hxa | hxa
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    rcases List.mem_cons.mp hy with hya | hya
    · subst y
      exact separatedSymm (ha x hxa)
    · exact ih hs hxa hya

abbrev Direction (d : Nat) := Fin d × Bool

def directions (d : Nat) : List (Direction d) :=
  (List.finRange d).flatMap fun i => [(i, true), (i, false)]

theorem directionsLength : (directions d).length = 2*d := by
  unfold directions
  rw [List.length_flatMap]
  simp [List.map_const', Nat.mul_comm]

theorem memDirections (e : Direction d) : e ∈ directions d := by
  rcases e with ⟨i, b⟩
  apply List.mem_flatMap.mpr
  cases b <;> exact ⟨i, List.mem_finRange i, by simp⟩

def directionStep (x : V d) (e : Direction d) : V d :=
  step x e.1 (if e.2 then 1 else -1)

def directionBond (x : V d) (e : Direction d) : V d × Fin d :=
  (if e.2 then x else directionStep x e, e.1)

theorem stepInverse (x : V d) (i : Fin d) (s : Int) :
    step (step x i s) i (-s) = x := by
  funext j
  by_cases h : i = j <;> simp [step, h] <;> omega

theorem bondEnds (x : V d) (e : Direction d) :
    let b := directionBond x e
    (b.1 = x ∧ step b.1 b.2 1 = directionStep x e) ∨
    (b.1 = directionStep x e ∧ step b.1 b.2 1 = x) := by
  rcases e with ⟨i, b⟩
  cases b
  · exact .inr ⟨rfl, stepInverse x i (-1)⟩
  · exact .inl ⟨rfl, rfl⟩

theorem adjDirection {f : State d q} {x y : V d} (h : AdjOpen f x y) :
    ∃ e : Direction d, y = directionStep x e ∧ (f (directionBond x e).1).2 e.1 = true := by
  rcases h with ⟨i, rfl, hb⟩ | ⟨i, rfl, hb⟩
  · exact ⟨(i, true), rfl, hb⟩
  · exact ⟨(i, false), rfl, hb⟩

theorem directionDist (a x : V d) (e : Direction d) :
    dist a (directionStep x e) ≤ dist a x + 1 := by
  rcases e with ⟨i, b⟩
  cases b
  · exact geometry_dist_step a x i (-1)
  · exact geometry_dist_step a x i 1

private theorem flatMapLength {α β : Type} {xs : List α} {g : α → List β} {m : Nat}
    (h : ∀ x ∈ xs, (g x).length ≤ m) : (xs.flatMap g).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem skipChoices (hd : 0 < d) (x : V d) :
    ∃ pairs : List (V d × V d), pairs.length ≤ (2*d)^43 ∧
      ∀ c v, dist c x ≤ 20 → dist c v ≤ 21 → (c, v) ∈ pairs := by
  obtain ⟨centres, hcentresLen, hcentres⟩ := ballList hd x 20
  let exits (c : V d) := Classical.choose (ballList hd c 21)
  have hexits (c : V d) :=
    Classical.choose_spec (ballList hd c 21)
  refine ⟨centres.flatMap (fun c => (exits c).map fun v => (c, v)), ?_, ?_⟩
  · have h := flatMapLength (xs := centres)
      (g := fun c => (exits c).map fun v => (c, v)) (m := (2*d)^22)
      (fun c _ => by simpa only [List.length_map] using (hexits c).1)
    rw [show (43 : Nat) = 21+22 by decide, Nat.pow_add]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hcentresLen)
  · intro c v hc hv
    exact List.mem_flatMap.mpr
      ⟨c, hcentres c (distSymm c x ▸ hc), List.mem_map.mpr ⟨v, (hexits c).2 v hv, rfl⟩⟩

theorem walkStart {f : State d q} {x y : V d} {ws : List (V d)}
    (h : Walk f x ws y) : x ∈ ws ++ [y] := by
  cases ws with
  | nil =>
    have hxy : x = y := h
    simp [hxy]
  | cons z zs =>
    obtain ⟨rfl, _, _, _⟩ := h
    simp

def Coherent (f : State d q) : Prop := ∀ x y, Path f x y → (f x).1 = (f y).1

theorem walkColor {f : State d q} {x y : V d} {ws : List (V d)}
    (h : Walk f x ws y) (hf : Coherent f) (hc : (f x).1.val = 0) :
    ∀ v ∈ ws ++ [y], (f v).1.val = 0 := by
  induction ws generalizing x with
  | nil =>
    have hxy : x = y := h
    simpa [hxy] using hc
  | cons z zs ih =>
    obtain ⟨rfl, w, hw, ht⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · simpa [hv] using hc
    · have hp : Path f z w := by
        rcases hw with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
        · exact .forward i .start hi
        · exact .back i .start hi
      exact ih ht (by rw [← hf z w hp]; exact hc) v hv

/-- If the endpoint is outside the ball, keep the suffix after its last visit. -/
theorem lastExit {f : State d q} {c x y : V d} {ws : List (V d)}
    (hw : Walk f x ws y) (hy : 20 < dist c y)
    (hnear : ∃ v ∈ ws ++ [y], dist c v ≤ 20) :
    ∃ v ts, Walk f v ts y ∧ (ts ++ [y]).Sublist (ws ++ [y]) ∧
      dist c v ≤ 21 ∧ ∀ u ∈ ts ++ [y], 20 < dist c u := by
  classical
  induction ws generalizing x with
  | nil =>
    obtain ⟨v, hv, hn⟩ := hnear
    have he : v = y := List.mem_singleton.mp hv
    subst v
    omega
  | cons z zs ih =>
    obtain ⟨rfl, w, hw, ht⟩ := hw
    by_cases hrest : ∃ v ∈ zs ++ [y], dist c v ≤ 20
    · obtain ⟨v, ts, hts, hsub, hcv, hfar⟩ := ih ht hrest
      exact ⟨v, ts, hts, hsub.cons _, hcv, hfar⟩
    · have hz : dist c z ≤ 20 := by
        obtain ⟨v, hv, hn⟩ := hnear
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hn
        · exact (hrest ⟨_, hv, hn⟩).elim
      obtain ⟨e, rfl, _⟩ := adjDirection hw
      have hcw := directionDist c z e
      exact ⟨_, zs, ht, (List.Sublist.refl _).cons _, by omega,
        fun u hu => Nat.lt_of_not_ge (fun h => hrest ⟨u, hu, h⟩)⟩

end Describe
end Potts
