import Congestion.Game
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace Congestion.Cyclic

abbrev Cluster (d : ℕ) := Fin (d + 1)

def sees {d : ℕ} (c k : Cluster d) : Prop := c = 0 ∨ k = 0 ∨ c = k

noncomputable def visible {d : ℕ} (x : Cluster d → ℕ) (c : Cluster d) : ℝ := by
  classical
  exact ∑ k, if sees c k then (x k : ℝ) else 0

noncomputable def load {d : ℕ} (o : Objective) (x : Cluster d → ℕ)
    (c : Cluster d) : ℝ :=
  match o with
  | .presumed => visible x c
  | .perceived => ∑ k, (x k : ℝ)

/-- Slopes are assigned to each copy of a row. Every row has the same number
of copies, so the common replication factor cancels in all comparisons. -/
structure Rows (d : ℕ) (T : Type*) where
  equilibrium : T → Cluster d → ℕ
  comparator : T → Cluster d → ℕ
  slope : T → ℝ
  slope_nonneg : ∀ t, 0 ≤ slope t

namespace Rows

variable {d : ℕ} {T : Type*} [Fintype T] (R : Rows d T)

noncomputable def playerCost (o : Objective) (x : T → Cluster d → ℕ)
    (c : Cluster d) : ℝ :=
  ∑ t, (x t c : ℝ) * (R.slope t * load o (x t) c)

noncomputable def switchCost (c : Cluster d) : ℝ :=
  ∑ t, (R.comparator t c : ℝ) * (R.slope t * (visible (R.equilibrium t) c + 1))

noncomputable def cost (o : Objective) (x : T → Cluster d → ℕ) : ℝ :=
  ∑ c, R.playerCost o x c

private abbrev Offset (n : ℕ) := ZMod (n + 1)

private noncomputable def playerIndex (d n : ℕ) :
    (Cluster d × Offset n) ≃ Fin ((d + 1) * (n + 1)) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_prod, ZMod.card]))

private noncomputable def resourceIndex (T : Type*) [Fintype T] (n : ℕ) :
    (T × Offset n) ≃ Fin (Fintype.card T * (n + 1)) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_prod, ZMod.card]))

private noncomputable def cluster (n : ℕ) (i : Fin ((d + 1) * (n + 1))) : Cluster d :=
  ((playerIndex d n).symm i).1

private noncomputable def position (n : ℕ) (i : Fin ((d + 1) * (n + 1))) : Offset n :=
  ((playerIndex d n).symm i).2

private noncomputable def row (n : ℕ) (r : Fin (Fintype.card T * (n + 1))) : T :=
  ((resourceIndex T n).symm r).1

private noncomputable def shift (n : ℕ) (r : Fin (Fintype.card T * (n + 1))) : Offset n :=
  ((resourceIndex T n).symm r).2

/-- The consecutive cyclic offsets with representatives in `[a,a+k)`. -/
private def interval {n : ℕ} (a k : ℕ) (h : a + k ≤ n + 1) : Finset (Offset n) :=
  Finset.univ.map
    ⟨fun i : Fin k => (⟨a + i.val, by omega⟩ : Fin (n + 1)), by
      intro i j hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      change a + i.val = a + j.val at hv
      omega⟩

@[simp] private theorem card_interval {n a k : ℕ} (h : a + k ≤ n + 1) :
    (interval a k h).card = k := by simp [interval]

private theorem intervals_disjoint {n a b : ℕ} (ha : 0 + a ≤ n + 1)
    (hb : a + b ≤ n + 1) : Disjoint (interval 0 a ha) (interval a b hb) := by
  refine Finset.disjoint_left.2 ?_
  intro x hx hy
  obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hx
  obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hy
  have hij := hi.trans hj.symm
  change (⟨0 + i.val, _⟩ : Fin (n + 1)) = ⟨a + j.val, _⟩ at hij
  have hv := congrArg Fin.val hij
  simp only at hv
  omega

private def eqOffsets {n : ℕ}
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1) :
    T → Cluster d → Finset (Offset n) :=
  fun t c => interval 0 (R.equilibrium t c) (by have := cap t c; omega)

private def altOffsets {n : ℕ}
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1) :
    T → Cluster d → Finset (Offset n) :=
  fun t c => interval (R.equilibrium t c) (R.comparator t c) (cap t c)

private noncomputable def strategy {n : ℕ} (S : T → Cluster d → Finset (Offset n))
    (i : Fin ((d + 1) * (n + 1))) : Finset (Fin (Fintype.card T * (n + 1))) :=
  Finset.univ.filter fun r =>
    position n i - shift n r ∈ S (row n r) (cluster n i)

@[simp] private theorem mem_strategy {n : ℕ} (S : T → Cluster d → Finset (Offset n))
    (i : Fin ((d + 1) * (n + 1))) (r : Fin (Fintype.card T * (n + 1))) :
    r ∈ strategy S i ↔ position n i - shift n r ∈ S (row n r) (cluster n i) := by
  simp [strategy]

/-- Simultaneously translating a player and a resource by the same offset
preserves incidence in the cyclic profile. -/
private theorem mem_strategy_translate {n : ℕ}
    (S : T → Cluster d → Finset (Offset n)) (c : Cluster d)
    (t : T) (p z δ : Offset n) :
    resourceIndex T n (t, z + δ) ∈ strategy S (playerIndex d n (c, p + δ)) ↔
      resourceIndex T n (t, z) ∈ strategy S (playerIndex d n (c, p)) := by
  simp [position, cluster, shift, row, add_sub_add_right_eq_sub]

private noncomputable abbrev game {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1) : Game d where
  players := (d + 1) * (n + 1)
  resources := Fintype.card T * (n + 1)
  atLeastTwo := by nlinarith
  cluster := cluster n
  menu i := {strategy (R.eqOffsets cap) i, strategy (R.altOffsets cap) i}
  menu_nonempty i := ⟨_, Finset.mem_insert_self _ _⟩
  weight _ := 1
  weight_pos _ := one_pos
  slope r := R.slope (row n r)
  slope_nonneg r := R.slope_nonneg (row n r)
  intercept _ := 0
  intercept_nonneg _ := le_rfl

private def subShift {n : ℕ} (a : Offset n) : Offset n ≃ Offset n where
  toFun x := x - a
  invFun x := x + a
  left_inv x := sub_add_cancel x a
  right_inv x := add_sub_cancel_right x a

private def subPosition {n : ℕ} (a : Offset n) : Offset n ≃ Offset n where
  toFun x := a - x
  invFun x := a - x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x

private theorem sum_strategy {n : ℕ} (S : T → Cluster d → Finset (Offset n))
    (i : Fin ((d + 1) * (n + 1))) (f : T → ℝ) :
    (∑ r ∈ strategy S i, f (row n r)) =
      ∑ t, ((S t (cluster n i)).card : ℝ) * f t := by
  classical
  rw [strategy, Finset.sum_filter, ← (resourceIndex T n).sum_comp, Fintype.sum_prod_type]
  simp only [row, shift, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro t _
  let e := subPosition (position n i)
  change (∑ z, if e z ∈ S t (cluster n i) then f t else 0) = _
  rw [e.sum_comp (fun z => if z ∈ S t (cluster n i) then f t else 0), ← Finset.sum_filter]
  simp [nsmul_eq_mul]

private theorem usage_sum {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (S : T → Cluster d → Finset (Offset n))
    (r : Fin (Fintype.card T * (n + 1))) (P : Cluster d → Prop) [DecidablePred P] :
    (∑ i, if P (cluster n i) then (R.game hd cap).usage (strategy S) r i else 0) =
      ∑ c, if P c then ((S (row n r) c).card : ℝ) else 0 := by
  classical
  rw [← (playerIndex d n).sum_comp, Fintype.sum_prod_type]
  simp only [Game.usage, mem_strategy, cluster, position, Equiv.symm_apply_apply, game]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : P c
  · simp only [hc, ite_true]
    let e := subShift (shift n r)
    change (∑ z, if e z ∈ S (row n r) c then (1 : ℝ) else 0) = _
    rw [e.sum_comp (fun z => if z ∈ S (row n r) c then (1 : ℝ) else 0), ← Finset.sum_filter]
    simp
  · simp [hc]

private theorem visible_strategy {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (S : T → Cluster d → Finset (Offset n)) (i : Fin ((d + 1) * (n + 1)))
    (r : Fin (Fintype.card T * (n + 1))) :
    (R.game hd cap).visibleLoad (strategy S) i r =
      visible (fun c => (S (row n r) c).card) (cluster n i) := by
  classical
  unfold Game.visibleLoad visible
  exact R.usage_sum hd cap S r (sees (cluster n i))

private theorem full_strategy {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (S : T → Cluster d → Finset (Offset n)) (r : Fin (Fintype.card T * (n + 1))) :
    (R.game hd cap).fullLoad (strategy S) r = ∑ c, ((S (row n r) c).card : ℝ) := by
  simpa [Game.fullLoad] using R.usage_sum hd cap S r (fun _ => True)

private theorem private_strategy {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (S : T → Cluster d → Finset (Offset n)) (i : Fin ((d + 1) * (n + 1)))
    (o : Objective) :
    (R.game hd cap).privateCost o (strategy S) i =
      R.playerCost o (fun t c => (S t c).card) (cluster n i) := by
  have hl (r : Fin (Fintype.card T * (n + 1))) :
      (R.game hd cap).resourceLatency o (strategy S) i r =
        R.slope (row n r) *
          load o (fun c => (S (row n r) c).card) (cluster n i) := by
    cases o
    · change R.slope (row n r) * (R.game hd cap).visibleLoad (strategy S) i r + 0 = _
      rw [R.visible_strategy hd cap, add_zero]
      rfl
    · change R.slope (row n r) * (R.game hd cap).fullLoad (strategy S) r + 0 = _
      rw [R.full_strategy hd cap, add_zero]
      rfl
  simp only [Game.privateCost, hl, playerCost]
  exact sum_strategy S i (fun t => R.slope t * load o (fun c => (S t c).card) (cluster n i))

private theorem social_strategy {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (S : T → Cluster d → Finset (Offset n)) (o : Objective) :
    (R.game hd cap).socialCost o (strategy S) =
      (n + 1 : ℝ) * R.cost o (fun t c => (S t c).card) := by
  change (∑ i, 1 * (R.game hd cap).privateCost o (strategy S) i) = _
  simp only [one_mul, R.private_strategy hd cap]
  rw [← (playerIndex d n).sum_comp, Fintype.sum_prod_type, cost, Finset.mul_sum]
  simp [cluster, nsmul_eq_mul, ZMod.card, Nat.cast_add]

private theorem visible_after_entry {G : Game d} (hu : G.UnitWeights)
    (s : G.Profile) (i : Fin G.players) (a : Finset (Fin G.resources))
    (r : Fin G.resources) (hr : r ∈ a) (hs : r ∉ s i) :
    G.visibleLoad (G.deviation s i a) i r = G.visibleLoad s i r + 1 := by
  classical
  unfold Game.visibleLoad
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      if G.Sees i j then G.usage (G.deviation s i a) r j else 0) =
      ∑ j ∈ Finset.univ.erase i, if G.Sees i j then G.usage s r j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Game.usage, Game.deviation, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  have hself : G.Sees i i := Or.inr (Or.inr rfl)
  rw [hrest]
  simp [hself, Game.usage, Game.deviation, hu i, hr, hs]

private theorem nash_of_rows {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (hn : ∀ c, R.playerCost .presumed R.equilibrium c ≤ R.switchCost c) :
    (R.game hd cap).Nash (strategy (R.eqOffsets cap)) := by
  classical
  refine ⟨fun i => Finset.mem_insert_self _ _, ?_⟩
  intro i a ha
  change a ∈ {strategy (R.eqOffsets cap) i, strategy (R.altOffsets cap) i} at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · have h (s : (R.game hd cap).Profile) :
        (R.game hd cap).deviation s i (s i) = s := by
      simp [Game.deviation]
    rw [h]
  obtain rfl := Finset.mem_singleton.mp ha
  rw [R.private_strategy hd cap]
  have hdev (r : Fin (Fintype.card T * (n + 1)))
      (hr : r ∈ strategy (R.altOffsets cap) i) :
      (R.game hd cap).resourceLatency .presumed
          ((R.game hd cap).deviation (strategy (R.eqOffsets cap)) i
            (strategy (R.altOffsets cap) i)) i r =
        R.slope (row n r) * (visible (R.equilibrium (row n r)) (cluster n i) + 1) := by
    have hs : r ∉ strategy (R.eqOffsets cap) i := by
      intro hs
      exact (Finset.disjoint_left.mp (intervals_disjoint _ (cap (row n r) (cluster n i))))
        ((mem_strategy _ _ _).1 hs) ((mem_strategy _ _ _).1 hr)
    change (R.game hd cap).latency r ((R.game hd cap).visibleLoad _ i r) = _
    rw [visible_after_entry (fun _ => rfl) _ _ _ _ hr hs, R.visible_strategy hd cap]
    simp [Game.latency, eqOffsets]
  have hright :
      (R.game hd cap).privateCost .presumed
          ((R.game hd cap).deviation (strategy (R.eqOffsets cap)) i
            (strategy (R.altOffsets cap) i)) i = R.switchCost (cluster n i) := by
    unfold Game.privateCost
    rw [show (R.game hd cap).deviation (strategy (R.eqOffsets cap)) i
            (strategy (R.altOffsets cap) i) i = strategy (R.altOffsets cap) i by
      simp [Game.deviation]]
    rw [Finset.sum_congr rfl hdev,
      sum_strategy (R.altOffsets cap) i
        (fun t => R.slope t * (visible (R.equilibrium t) (cluster n i) + 1))]
    simp [switchCost, altOffsets]
  rw [hright]
  simpa [eqOffsets] using hn (cluster n i)

private theorem social_pos_of_mem {G : Game d} (s : G.Profile) (o : Objective)
    (i : Fin G.players) (r : Fin G.resources) (hr : r ∈ s i)
    (hs : 0 < G.slope r) : 0 < G.socialCost o s := by
  classical
  have hu (j : Fin G.players) (x : Fin G.resources) : 0 ≤ G.usage s x j := by
    unfold Game.usage
    split
    · exact (G.weight_pos j).le
    · exact le_rfl
  let L (j : Fin G.players) (x : Fin G.resources) : ℝ :=
    match o with
    | .presumed => G.visibleLoad s j x
    | .perceived => G.fullLoad s x
  have hL (j : Fin G.players) (x : Fin G.resources) : 0 ≤ L j x := by
    cases o
    · apply Finset.sum_nonneg
      intro k _
      split
      · exact hu k x
      · exact le_rfl
    · exact Finset.sum_nonneg fun k _ => hu k x
  have hself : G.Sees i i := Or.inr (Or.inr rfl)
  have hLi : G.weight i ≤ L i r := by
    have huse : G.usage s r i = G.weight i := by simp [Game.usage, hr]
    cases o
    · calc
        G.weight i = (if G.Sees i i then G.usage s r i else 0) := by simp [hself, huse]
        _ ≤ L i r := by
          change _ ≤ ∑ k, if G.Sees i k then G.usage s r k else 0
          apply Finset.single_le_sum (f := fun k => if G.Sees i k then G.usage s r k else 0)
            _ (Finset.mem_univ i)
          intro k _
          split
          · exact hu k r
          · exact le_rfl
    · rw [← huse]
      exact Finset.single_le_sum (fun k _ => hu k r) (Finset.mem_univ i)
  have hlat (j : Fin G.players) (x : Fin G.resources) :
      0 ≤ G.resourceLatency o s j x :=
    add_nonneg (mul_nonneg (G.slope_nonneg x) (hL j x)) (G.intercept_nonneg x)
  have hlat_i : 0 < G.resourceLatency o s i r :=
    add_pos_of_pos_of_nonneg (mul_pos hs ((G.weight_pos i).trans_le hLi))
      (G.intercept_nonneg r)
  have hpriv : 0 < G.privateCost o s i :=
    hlat_i.trans_le (Finset.single_le_sum (fun x _ => hlat i x) hr)
  exact (mul_pos (G.weight_pos i) hpriv).trans_le
    (Finset.single_le_sum (fun j _ =>
      mul_nonneg (G.weight_pos j).le (Finset.sum_nonneg fun x _ => hlat j x))
      (Finset.mem_univ i))

private theorem has_positive_resource {n : ℕ}
    (S : T → Cluster d → Finset (Offset n)) (i : Fin ((d + 1) * (n + 1))) {t : T}
    (h : 0 < (S t (cluster n i)).card) :
    ∃ r ∈ strategy S i, row n r = t := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h
  refine ⟨resourceIndex T n (t, position n i - z), ?_, by simp [row]⟩
  simpa [row, shift, sub_sub_cancel] using hz

private theorem positive_of_rows {n : ℕ} (hd : 1 ≤ d)
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1) (o : Objective)
    (hp : ∃ c t u, 0 < R.slope t ∧ 0 < R.equilibrium t c ∧
      0 < R.slope u ∧ 0 < R.comparator u c) :
    (R.game hd cap).PositiveCosts o := by
  classical
  obtain ⟨c, t, u, ht, he, hu, ha⟩ := hp
  intro s hs
  let i := playerIndex d n (c, 0)
  have hc : cluster n i = c := by simp [i, cluster]
  have hmenu := hs i
  change s i ∈ ({strategy (R.eqOffsets cap) i, strategy (R.altOffsets cap) i} :
    Finset (Finset (Fin (Fintype.card T * (n + 1))))) at hmenu
  rcases Finset.mem_insert.mp hmenu with h | h
  · obtain ⟨r, hr, hrow⟩ := has_positive_resource (R.eqOffsets cap) i
      (t := t) (by simpa [eqOffsets, hc] using he)
    exact social_pos_of_mem s o i r (h.symm ▸ hr) (by simpa [game, hrow] using ht)
  obtain ⟨r, hr, hrow⟩ := has_positive_resource (R.altOffsets cap) i
      (t := u) (by simpa [altOffsets, hc] using ha)
  exact social_pos_of_mem s o i r ((Finset.mem_singleton.mp h).symm ▸ hr)
    (by simpa [game, hrow] using hu)

/-- Realize a table with `n+1` unit players in every cluster. The two
incidences of each row fit into disjoint intervals of the cycle. -/
theorem witness_of_capacity (hd : 1 ≤ d) {n : ℕ}
    (cap : ∀ t c, R.equilibrium t c + R.comparator t c ≤ n + 1)
    (o : Objective) (b : ℝ)
    (hn : ∀ c, R.playerCost .presumed R.equilibrium c ≤ R.switchCost c)
    (hp : ∃ c t u, 0 < R.slope t ∧ 0 < R.equilibrium t c ∧
      0 < R.slope u ∧ 0 < R.comparator u c)
    (hb : b * R.cost o R.comparator ≤ R.cost o R.equilibrium) :
    Witness d .unit o b := by
  let s := strategy (R.eqOffsets cap)
  let q := strategy (R.altOffsets cap)
  have hq : (R.game hd cap).Legal q := fun i => Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpos := R.positive_of_rows hd cap o hp
  refine ⟨R.game hd cap, s, q, fun _ => rfl, R.nash_of_rows hd cap hn, hq, hpos, ?_⟩
  apply (le_div_iff₀ (hpos q hq)).2
  have hs : (R.game hd cap).socialCost o s = (n + 1 : ℝ) * R.cost o R.equilibrium := by
    simpa [s, eqOffsets] using R.social_strategy hd cap (R.eqOffsets cap) o
  have ha : (R.game hd cap).socialCost o q = (n + 1 : ℝ) * R.cost o R.comparator := by
    simpa [q, altOffsets] using R.social_strategy hd cap (R.altOffsets cap) o
  rw [hs, ha, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- A finite table always fits on a sufficiently large common cycle. -/
theorem witness (hd : 1 ≤ d) (o : Objective) (b : ℝ)
    (hn : ∀ c, R.playerCost .presumed R.equilibrium c ≤ R.switchCost c)
    (hp : ∃ c t u, 0 < R.slope t ∧ 0 < R.equilibrium t c ∧
      0 < R.slope u ∧ 0 < R.comparator u c)
    (hb : b * R.cost o R.comparator ≤ R.cost o R.equilibrium) :
    Witness d .unit o b := by
  let n := ∑ t, ∑ c, (R.equilibrium t c + R.comparator t c)
  apply R.witness_of_capacity hd (n := n) _ o b hn hp hb
  intro t c
  exact (Finset.single_le_sum (f := fun k => R.equilibrium t k + R.comparator t k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
    ((Finset.single_le_sum (f := fun u => ∑ k, (R.equilibrium u k + R.comparator u k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans (Nat.le_succ n))

end Rows

@[simp] theorem visible_center {d : ℕ} (x : Cluster d → ℕ) :
    visible x 0 = ∑ k, (x k : ℝ) := by
  classical
  simp [visible, sees]

theorem visible_leaf {d : ℕ} (x : Cluster d → ℕ) {c : Cluster d} (hc : c ≠ 0) :
    visible x c = (x 0 : ℝ) + x c := by
  classical
  calc
    visible x c = ∑ k, ((if k = 0 then (x 0 : ℝ) else 0) +
        (if k = c then (x c : ℝ) else 0)) := by
      unfold visible
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = 0
      · subst k
        simp [sees, Ne.symm hc]
      · by_cases he : k = c
        · subst k
          simp [sees, hc]
        · simp [sees, hc, hk, he, Ne.symm he]
    _ = _ := by simp [Finset.sum_add_distrib]

private def centerOnly {d : ℕ} (k : ℕ) (c : Cluster d) : ℕ :=
  if c = 0 then k else 0

private def allLeaves {d : ℕ} (k : ℕ) (c : Cluster d) : ℕ :=
  if c = 0 then 0 else k

@[simp] private theorem allLeaves_zero {d : ℕ} (k : ℕ) :
    allLeaves (d := d) k 0 = 0 := by simp [allLeaves]

@[simp] private theorem sum_centerOnly {d : ℕ} (k : ℕ) :
    (∑ c : Cluster d, (centerOnly k c : ℝ)) = k := by
  classical
  simp [centerOnly]

@[simp] private theorem sum_allLeaves {d : ℕ} (k : ℕ) :
    (∑ c : Cluster d, (allLeaves k c : ℝ)) = (d : ℝ) * k := by
  classical
  rw [Fin.sum_univ_succ]
  simp [allLeaves, nsmul_eq_mul]

private theorem sum_clusters {d : ℕ} (f : Cluster d → ℝ) (a : ℝ)
    (h : ∀ c ≠ 0, f c = a) :
    ∑ c, f c = f 0 + (d : ℝ) * a := by
  rw [Fin.sum_univ_succ]
  simp [h, nsmul_eq_mul]

/-- The presumed-cost construction with leaf-to-center rows and center-to-leaf
rows. A leaf-to-center row has one comparator user in the center; a
center-to-leaf row has one comparator user in each leaf. -/
theorem presumed_cross_witness {d : ℕ} (hd : 1 ≤ d)
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k : X → ℕ) (l : Y → ℕ) (x : X → ℝ) (y : Y → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (b : ℝ)
    (hc : (∑ j, (l j : ℝ) * (y j * l j)) ≤ ∑ i, x i * ((d : ℝ) * k i + 1))
    (hl : (∑ i, (k i : ℝ) * (x i * k i)) ≤ ∑ j, y j * ((l j : ℝ) + 1))
    (hp : ∃ i j, 0 < x i ∧ 0 < y j ∧ 0 < l j)
    (hb : b * ((∑ i, x i) + (d : ℝ) * ∑ j, y j) ≤
      (∑ j, (l j : ℝ) * (y j * l j)) + (d : ℝ) * ∑ i, (k i : ℝ) * (x i * k i)) :
    Witness d .unit .presumed b := by
  classical
  let R : Rows d (X ⊕ Y) :=
    { equilibrium := Sum.elim (fun i => allLeaves (k i)) (fun j => centerOnly (l j))
      comparator := Sum.elim (fun _ => centerOnly 1) (fun _ => allLeaves 1)
      slope := Sum.elim x y
      slope_nonneg := fun t => Sum.rec hx hy t }
  have hec : R.playerCost .presumed R.equilibrium 0 = ∑ j, (l j : ℝ) * (y j * l j) := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, allLeaves]
  have hel (c : Cluster d) (h : c ≠ 0) :
      R.playerCost .presumed R.equilibrium c = ∑ i, (k i : ℝ) * (x i * k i) := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, visible_leaf _ h, centerOnly, allLeaves, h]
  have hqc : R.playerCost .presumed R.comparator 0 = ∑ i, x i := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, allLeaves]
  have hql (c : Cluster d) (h : c ≠ 0) :
      R.playerCost .presumed R.comparator c = ∑ j, y j := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, visible_leaf _ h, centerOnly, allLeaves, h]
  have hsc : R.switchCost 0 = ∑ i, x i * ((d : ℝ) * k i + 1) := by
    simp [R, Rows.switchCost, Fintype.sum_sum_type, centerOnly]
  have hsl (c : Cluster d) (h : c ≠ 0) :
      R.switchCost c = ∑ j, y j * ((l j : ℝ) + 1) := by
    simp [R, Rows.switchCost, Fintype.sum_sum_type, visible_leaf _ h, centerOnly, allLeaves, h]
  apply R.witness hd .presumed b
  · intro c
    by_cases h : c = 0
    · subst c
      rwa [hec, hsc]
    · rwa [hel c h, hsl c h]
  · obtain ⟨i, j, hi, hj, hjl⟩ := hp
    exact ⟨0, Sum.inr j, Sum.inl i, hj, by simpa [R, centerOnly] using hjl,
      hi, by simp [R, centerOnly]⟩
  · unfold Rows.cost
    rw [sum_clusters _ _ hql, sum_clusters _ _ hel, hqc, hec]
    exact hb

theorem unit_presumed_witness {d : ℕ} (hd : 2 ≤ d) :
    Witness d .unit .presumed (unitPres d) := by
  by_cases h₂ : d = 2
  · subst d
    refine presumed_cross_witness (d := 2) (by omega)
      (![1, 2] : Fin 2 → ℕ) (fun _ : Unit => 3) (![16, 3] : Fin 2 → ℝ)
      (fun _ => 7) ?_ ?_ (unitPres 2) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num
    · intro j
      norm_num
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · exact ⟨0, (), by norm_num, by norm_num, by omega⟩
    · norm_num [Fin.sum_univ_two, unitPres]
  by_cases h₃ : d = 3
  · subst d
    refine presumed_cross_witness (d := 3) (by omega)
      (![1, 2] : Fin 2 → ℕ) (fun _ : Unit => 4) (![29, 4] : Fin 2 → ℝ)
      (fun _ => 9) ?_ ?_ (unitPres 3) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num
    · intro j
      norm_num
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · exact ⟨0, (), by norm_num, by norm_num, by omega⟩
    · norm_num [Fin.sum_univ_two, unitPres]
  let z : ℝ := (d : ℝ) ^ 2 + 5 * d + 5
  have hz : 0 < z := by dsimp [z]; positivity
  refine presumed_cross_witness (d := d) (by omega)
    (fun _ : Unit => 1) (![d + 1, d + 2] : Fin 2 → ℕ)
    (fun _ => z) (![1, (d : ℝ) + 1] : Fin 2 → ℝ) ?_ ?_ (unitPres d) ?_ ?_ ?_ ?_
  · intro i
    exact hz.le
  · intro j
    fin_cases j
    · norm_num
    · simpa using (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
  · norm_num [Fin.sum_univ_two, z]
    ring_nf
    rfl
  · norm_num [Fin.sum_univ_two, z]
    ring_nf
    rfl
  · exact ⟨(), 0, hz, by norm_num, by simp⟩
  · norm_num [Fin.sum_univ_two, unitPres, h₂, h₃, z]
    have hden : 0 < (2 * (d : ℝ) + 5) * ((d : ℝ) + 1) := by positivity
    rw [show (d : ℝ) ^ 2 + 5 * d + 5 + (d : ℝ) * (1 + ((d : ℝ) + 1)) =
      (2 * (d : ℝ) + 5) * ((d : ℝ) + 1) by ring]
    rw [div_mul_cancel₀ _ hden.ne']
    ring_nf
    rfl

private def oneLeaf {d : ℕ} (j : Fin d) (c : Cluster d) : ℕ :=
  if j.succ = c then 1 else 0

@[simp] private theorem oneLeaf_zero {d : ℕ} (j : Fin d) : oneLeaf j 0 = 0 := by
  simp [oneLeaf]

@[simp] private theorem sum_oneLeaf {d : ℕ} (j : Fin d) :
    (∑ c, (oneLeaf j c : ℝ)) = 1 := by
  classical
  simp [oneLeaf]

/-- A perceived-cost lower bound from one row used by all leaves and one
center row for every possible singleton comparator leaf. -/
theorem perceived_cross_witness {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m) (b : ℝ)
    (hb : b * ((m : ℝ) ^ 2 + (d : ℝ) * (1 / ((m : ℝ) + 1))) ≤ (d : ℝ) ^ 2) :
    Witness d .unit .perceived b := by
  classical
  let σ : ℝ := 1 / ((m : ℝ) + 1)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ_mul : σ * ((m : ℝ) + 1) = 1 := by
    dsimp [σ]
    exact div_mul_cancel₀ _ (by positivity)
  let R : Rows d (Unit ⊕ Fin d) :=
    { equilibrium := Sum.elim (fun _ => allLeaves 1) (fun _ => centerOnly m)
      comparator := Sum.elim (fun _ => centerOnly m) oneLeaf
      slope := Sum.elim (fun _ => 1) (fun _ => σ)
      slope_nonneg := fun t => Sum.rec (fun _ => zero_le_one) (fun _ => hσ.le) t }
  have hne_c : R.playerCost .presumed R.equilibrium 0 = (d : ℝ) * ((m : ℝ) * (σ * m)) := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, nsmul_eq_mul]
  have hne_l (c : Cluster d) (h : c ≠ 0) : R.playerCost .presumed R.equilibrium c = 1 := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, visible_leaf _ h, centerOnly, allLeaves, h]
  have hsw_c : R.switchCost 0 = (m : ℝ) * ((d : ℝ) + 1) := by
    simp [R, Rows.switchCost, Fintype.sum_sum_type, centerOnly]
  have hsw_l (j : Fin d) : R.switchCost j.succ = 1 := by
    simp [R, Rows.switchCost, Fintype.sum_sum_type, visible_leaf _ j.succ_ne_zero, centerOnly,
      oneLeaf, Fin.succ_inj, hσ_mul]
  have he_c : R.playerCost .perceived R.equilibrium 0 = (d : ℝ) * ((m : ℝ) * (σ * m)) := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, nsmul_eq_mul]
  have he_l (c : Cluster d) (h : c ≠ 0) : R.playerCost .perceived R.equilibrium c = d := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, allLeaves, h, Fin.sum_univ_succ,
      nsmul_eq_mul]
  have hq_c : R.playerCost .perceived R.comparator 0 = (m : ℝ)^2 := by
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, pow_two]
  have hq_l (c : Cluster d) (h : c ≠ 0) : R.playerCost .perceived R.comparator c = σ := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
    simp [R, Rows.playerCost, Fintype.sum_sum_type, load, centerOnly, oneLeaf, Fin.succ_inj]
  refine R.witness hd .perceived b ?_ ?_ ?_
  · intro c
    by_cases h : c = 0
    · subst c
      rw [hne_c, hsw_c]
      have hσ_le : σ * (m : ℝ) ≤ 1 := by
        rw [← hσ_mul]
        gcongr
        linarith
      calc
        (d : ℝ) * ((m : ℝ) * (σ * m)) ≤ (d : ℝ) * ((m : ℝ) * 1) := by gcongr
        _ ≤ (m : ℝ) * ((d : ℝ) + 1) := by nlinarith
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      rw [hne_l _ j.succ_ne_zero, hsw_l]
  · have : NeZero d := ⟨by omega⟩
    refine ⟨0, Sum.inr 0, Sum.inl (), hσ, ?_, one_pos, ?_⟩ <;>
      simpa [R, centerOnly] using hm
  · unfold Rows.cost
    rw [sum_clusters _ _ hq_l, sum_clusters _ _ he_l, hq_c, he_c]
    apply hb.trans
    rw [pow_two]
    exact le_add_of_nonneg_left (by positivity)

theorem unit_perceived_witness {d : ℕ} (hd : 2 ≤ d) :
    Witness d .unit .perceived (percLower d) := by
  let t := scale d
  let m := ⌊t⌋₊
  have ht : 1 ≤ t := (scale_spec hd).1
  have hcube : 2 * t ^ 3 = (d : ℝ) := (scale_spec hd).2
  have hmt : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hm : 0 < m := (Nat.one_le_floor_iff t).2 ht
  refine perceived_cross_witness (by omega) hm (percLower d) ?_
  have hsq : (m : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hmt _
  have hterm : (d : ℝ) * (1 / ((m : ℝ) + 1)) ≤ 2 * t ^ 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2
    rw [← hcube, show 2 * t ^ 3 = (2 * t ^ 2) * t by ring]
    exact mul_le_mul_of_nonneg_left htm.le (by positivity)
  calc
    percLower d * ((m : ℝ) ^ 2 + (d : ℝ) * (1 / ((m : ℝ) + 1))) ≤
        percLower d * (3 * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by unfold percLower; positivity)
    _ = (d : ℝ) ^ 2 := by
      change (4 * t ^ 4 / 3) * (3 * t ^ 2) = _
      rw [← hcube]
      ring

end Congestion.Cyclic
