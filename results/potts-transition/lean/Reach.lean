import Walk
import Union

namespace Potts

def OpenCost (d q : Nat) (t : Odds) (N r : Nat) : Prop :=
  ∀ (x : V d) (ws : List (V d)) (y : V d), ws.length = r →
    (ws ++ [y]).Nodup → (∀ z ∈ ws ++ [y], dist (zero d) z ≤ r) →
    (t.u+t.v)^r * mass d q t N (fun f => Walk f x ws y) ≤
      t.u^r * mass d q t N (fun _ => True)

private theorem walkPrefix {d q : Nat} {f : State d q} {x y : V d}
    {ws : List (V d)} (h : Walk f x ws y) (n : Nat) (hn : n ≤ ws.length) :
    ∃ ps z tail, ps.length = n ∧ Walk f x ps z ∧
      ws ++ [y] = (ps ++ [z]) ++ tail := by
  induction n generalizing x ws with
  | zero =>
    cases ws with
    | nil =>
      simp only [Walk] at h
      subst y
      exact ⟨[], x, [], rfl, by simp [Walk], rfl⟩
    | cons w ws =>
      simp only [Walk] at h
      obtain ⟨rfl, _, _, _⟩ := h
      exact ⟨[], w, ws ++ [y], rfl, by simp [Walk], rfl⟩
  | succ n ih =>
    cases ws with
    | nil => simp at hn
    | cons w ws =>
      simp only [Walk] at h
      obtain ⟨rfl, v, hv, hwalk⟩ := h
      obtain ⟨ps, z, tail, hlen, hp, heq⟩ := ih hwalk (Nat.le_of_succ_le_succ hn)
      exact ⟨w :: ps, z, tail, by simp [hlen], ⟨rfl, v, hv, hp⟩,
        congrArg (List.cons w) heq⟩

private def neighbors {d : Nat} (x : V d) : List (V d) :=
  ((List.finRange d).map fun i => step x i 1) ++
  ((List.finRange d).map fun i => step x i (-1))

private theorem neighborsLength {d : Nat} (x : V d) :
    (neighbors x).length = 2*d := by
  simp [neighbors, Nat.two_mul]

private theorem memNeighbors {d q : Nat} {f : State d q} {x y : V d}
    (h : AdjOpen f x y) : y ∈ neighbors x := by
  rcases h with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private def walks {d : Nat} : Nat → V d → List (List (V d) × V d)
  | 0, x => [([], x)]
  | n + 1, x => (neighbors x).flatMap fun w =>
      (walks n w).map fun (ps, y) => (x :: ps, y)

private theorem walksLength {d : Nat} (n : Nat) (x : V d) :
    (walks n x).length = (2*d)^n := by
  induction n generalizing x with
  | zero => simp [walks]
  | succ n ih =>
    simp only [walks, List.length_flatMap, List.length_map, ih]
    change ((neighbors x).map (Function.const _ ((2*d)^n))).sum = _
    rw [List.map_const, List.sum_replicate_nat, neighborsLength, Nat.pow_succ,
      Nat.mul_comm (2*d) ((2*d)^n)]

private theorem memWalks {d q : Nat} {f : State d q} {x y : V d}
    {ws : List (V d)} (h : Walk f x ws y) : (ws, y) ∈ walks ws.length x := by
  induction ws generalizing x with
  | nil =>
    simp only [Walk] at h
    simp [walks, h]
  | cons w ws ih =>
    simp only [Walk] at h
    obtain ⟨rfl, v, hv, hwalk⟩ := h
    exact List.mem_flatMap.mpr ⟨v, memNeighbors hv, List.mem_map.mpr ⟨(ws, y), ih hwalk, rfl⟩⟩

theorem reachBound {d q N r : Nat} {t : Odds} (hc : OpenCost d q t N r) :
    (t.u+t.v)^r * mass d q t N (Cross (zero d) r) ≤
      (2*d*t.u)^r * mass d q t N (fun _ => True) := by
  classical
  let valid (p : List (V d) × V d) : Prop :=
    p.1.length = r ∧ (p.1 ++ [p.2]).Nodup ∧
      ∀ z ∈ p.1 ++ [p.2], dist (zero d) z ≤ r
  let event (p : List (V d) × V d) (f : State d q) : Prop :=
    valid p ∧ Walk f (zero d) p.1 p.2
  calc
    _ ≤ (walks r (zero d)).length * (t.u^r * mass d q t N (fun _ => True)) := by
      refine unionBound _ _ event _ _ ?_ ?_
      · intro f _ _ hcross
        obtain ⟨ws, y, hwalk, hnodup, _, hdist, hlen⟩ := simpleWalk hcross
        obtain ⟨ps, z, tail, hpLen, hp, heq⟩ := walkPrefix hwalk r hlen
        rw [heq] at hnodup hdist
        refine ⟨(ps, z), hpLen ▸ memWalks hp, ⟨hpLen, ?_, ?_⟩, hp⟩
        · exact (List.nodup_append.mp hnodup).1
        · intro a ha
          exact hdist a (List.mem_append_left tail ha)
      · intro p _
        by_cases hvalid : valid p
        · have hmass : mass d q t N (event p) ≤
              mass d q t N (fun f => Walk f (zero d) p.1 p.2) :=
            eventBound (fun _ _ _ h => h.2)
          exact Nat.le_trans (Nat.mul_le_mul_left _ hmass)
            (hc _ _ _ hvalid.1 hvalid.2.1 hvalid.2.2)
        · simp [mass, event, hvalid]
          change _ * ((worlds d q N).map (Function.const _ 0)).sum ≤ _
          simp [List.map_const, List.sum_replicate_nat]
    _ = _ := by rw [walksLength, Nat.mul_pow (2*d) t.u, Nat.mul_assoc]

end Potts
