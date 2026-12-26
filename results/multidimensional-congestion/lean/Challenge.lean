import Congestion

/-!
The statements of the paper, written with Mathlib's definitions.
-/

namespace Challenge
open scoped BigOperators Topology
open Filter

/-- A `d`-dimensional weighted affine congestion game. Cluster `0` is the group that sees every
player, and the clusters `1, …, d` see themselves and cluster `0`. The cost of resource `r` at
load `x` is `slope r * x + intercept r`. A player's strategies are sets of resources. -/
structure Game (d : ℕ) where
  players : ℕ
  resources : ℕ
  atLeastTwo : 2 ≤ players
  cluster : Fin players → Fin (d + 1)
  strategies : Fin players → Finset (Finset (Fin resources))
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  weight : Fin players → ℝ
  weight_pos : ∀ i, 0 < weight i
  slope : Fin resources → ℝ
  slope_nonneg : ∀ r, 0 ≤ slope r
  intercept : Fin resources → ℝ
  intercept_nonneg : ∀ r, 0 ≤ intercept r

namespace Game
variable {d : ℕ} (G : Game d)

/-- One set of resources for each player. -/
abbrev Profile := Fin G.players → Finset (Fin G.resources)

/-- Every player uses one of the allowed strategies. -/
def Legal (s : G.Profile) : Prop := ∀ i, s i ∈ G.strategies i

/-- Player `i` knows of player `j`. -/
def Sees (i j : Fin G.players) : Prop :=
  G.cluster i = 0 ∨ G.cluster j = 0 ∨ G.cluster i = G.cluster j

/-- The weight that player `i` puts on resource `r`. -/
noncomputable def usage (s : G.Profile) (r : Fin G.resources) (i : Fin G.players) : ℝ :=
  if r ∈ s i then G.weight i else 0

/-- The load on `r` that player `i` sees. -/
noncomputable def visibleLoad (s : G.Profile) (i : Fin G.players) (r : Fin G.resources) : ℝ := by
  classical
  exact ∑ j, if G.Sees i j then G.usage s r j else 0

/-- The load on `r`. -/
noncomputable def fullLoad (s : G.Profile) (r : Fin G.resources) : ℝ := ∑ j, G.usage s r j

/-- The cost player `i` expects, at the loads the player sees. -/
noncomputable def presumedCost (s : G.Profile) (i : Fin G.players) : ℝ :=
  ∑ r ∈ s i, (G.slope r * G.visibleLoad s i r + G.intercept r)

/-- The cost player `i` pays, at the true loads. -/
noncomputable def perceivedCost (s : G.Profile) (i : Fin G.players) : ℝ :=
  ∑ r ∈ s i, (G.slope r * G.fullLoad s r + G.intercept r)

/-- The weighted sum of the presumed costs. -/
noncomputable def pres (s : G.Profile) : ℝ := ∑ i, G.weight i * G.presumedCost s i

/-- The weighted sum of the perceived costs. -/
noncomputable def perc (s : G.Profile) : ℝ := ∑ i, G.weight i * G.perceivedCost s i

/-- A pure Nash equilibrium: no player can lower their presumed cost by changing strategy. -/
def Nash (s : G.Profile) : Prop :=
  G.Legal s ∧ ∀ i, ∀ a ∈ G.strategies i, G.presumedCost s i ≤ G.presumedCost (Function.update s i a) i

/-- All players have weight one. -/
def Unweighted : Prop := ∀ i, G.weight i = 1

end Game

/-- The ratios of the social cost `C` between a pure Nash equilibrium and an optimal profile of
positive cost, over all games in the class `P`. The price of anarchy of the class is the least
upper bound of this set. -/
def ratios {d : ℕ} (P : Game d → Prop) (C : (G : Game d) → G.Profile → ℝ) : Set ℝ :=
  {x | ∃ (G : Game d) (s q : G.Profile), P G ∧ G.Nash s ∧
    (G.Legal q ∧ ∀ y, G.Legal y → C G q ≤ C G y) ∧ 0 < C G q ∧ x = C G s / C G q}

/-- The class of all games. -/
def weighted {d : ℕ} (_ : Game d) : Prop := True

/-- The price in Theorem 1(a). -/
noncomputable def unweightedPrice (d : ℕ) : ℝ :=
  if d = 2 then 119 / 33 else if d = 3 then 93 / 20 else
    (2 * d + 1) * (d ^ 2 + 5 * d + 5) / ((2 * d + 5) * (d + 1))

/-- The price in Theorem 1(b). -/
noncomputable def weightedPrice (d : ℕ) : ℝ := (d + 2 + √(d ^ 2 + 4 * d)) / 2

/-- The lower bound in Theorem 1(c). -/
noncomputable def lower (d : ℕ) : ℝ := 4 / 3 * (d / 2 : ℝ) ^ (4 / 3 : ℝ)

/-! The definitions agree with those used in the proof. -/

private def toLib {d : ℕ} (G : Game d) : Congestion.Game d :=
  ⟨G.players, G.resources, G.atLeastTwo, G.cluster, G.strategies, G.strategies_nonempty, G.weight,
    G.weight_pos, G.slope, G.slope_nonneg, G.intercept, G.intercept_nonneg⟩

private def ofLib {d : ℕ} (G : Congestion.Game d) : Game d :=
  ⟨G.players, G.resources, G.atLeastTwo, G.cluster, G.menu, G.menu_nonempty, G.weight,
    G.weight_pos, G.slope, G.slope_nonneg, G.intercept, G.intercept_nonneg⟩

private theorem ratios_pres (d : ℕ) :
    ratios (d := d) Game.Unweighted Game.pres = Congestion.Ratios d .unit .presumed ∧
      ratios (d := d) weighted Game.pres = Congestion.Ratios d .weighted .presumed := by
  constructor <;> ext x <;> constructor
  all_goals first
    | exact fun ⟨G, s, q, h⟩ => ⟨toLib G, s, q, h⟩
    | exact fun ⟨G, s, q, h⟩ => ⟨ofLib G, s, q, h⟩

private theorem ratios_perc (d : ℕ) :
    ratios (d := d) Game.Unweighted Game.perc = Congestion.Ratios d .unit .perceived ∧
      ratios (d := d) weighted Game.perc = Congestion.Ratios d .weighted .perceived := by
  constructor <;> ext x <;> constructor
  all_goals first
    | exact fun ⟨G, s, q, h⟩ => ⟨toLib G, s, q, h⟩
    | exact fun ⟨G, s, q, h⟩ => ⟨ofLib G, s, q, h⟩

private theorem weightedPrice_eq (d : ℕ) : weightedPrice d = Congestion.weightedPres d := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h₁ := Real.sq_sqrt hd
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ d + 4 by positivity)
  have h : √((d : ℝ) ^ 2 + 4 * d) = √d * √(d + 4) := by
    rw [← Real.sqrt_mul hd]
    ring_nf
  unfold weightedPrice Congestion.weightedPres Congestion.radius
  rw [h]
  linear_combination (-1 / 4 : ℝ) * h₁ - (1 / 4 : ℝ) * h₂

private theorem lower_eq (d : ℕ) : lower d = Congestion.percLower d := by
  unfold lower Congestion.percLower Congestion.scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- Theorem 1(a). The maximum is attained. -/
theorem pres_unweighted {d : ℕ} (hd : 2 ≤ d) :
    IsGreatest (ratios (d := d) Game.Unweighted Game.pres) (unweightedPrice d) := by
  rw [(ratios_pres d).1]
  exact ⟨(Congestion.main hd).2.1, (Congestion.main hd).1.1⟩

/-- Theorem 1(b). -/
theorem pres_weighted {d : ℕ} (hd : 2 ≤ d) :
    IsLUB (ratios (d := d) weighted Game.pres) (weightedPrice d) := by
  rw [(ratios_pres d).2, weightedPrice_eq]
  exact (Congestion.main hd).2.2.1

/-- Corollary 2. Both prices lie between `d + 1` and `d + 2`. -/
theorem linear_growth {d : ℕ} (hd : 2 ≤ d) :
    d + 1 < unweightedPrice d ∧ unweightedPrice d < weightedPrice d ∧ weightedPrice d < d + 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have key {p : ℝ} (h : (2 * p - d - 2) ^ 2 < (d : ℝ) ^ 2 + 4 * d) : p < weightedPrice d := by
    have := Real.lt_sqrt_of_sq_lt h
    unfold weightedPrice
    linarith
  have hw : weightedPrice d < d + 2 := by
    have : √((d : ℝ) ^ 2 + 4 * d) < d + 2 :=
      (Real.sqrt_lt' (by positivity)).2 (by linarith [sq_nonneg (d : ℝ)])
    unfold weightedPrice
    linarith
  refine ⟨?_, key ?_, hw⟩ <;> unfold unweightedPrice <;> split_ifs with h₂ h₃
  · subst h₂; norm_num
  · subst h₃; norm_num
  · rw [lt_div_iff₀ (by positivity)]
    have : 0 < 2 * (d : ℝ) ^ 2 + 3 * d := by positivity
    linear_combination this
  · subst h₂; norm_num
  · subst h₃; norm_num
  · have hD : (0 : ℝ) < (2 * d + 5) * (d + 1) := by positivity
    rw [show 2 * ((2 * (d : ℝ) + 1) * (d ^ 2 + 5 * d + 5) / ((2 * d + 5) * (d + 1))) - d - 2 =
      (2 * ((2 * (d : ℝ) + 1) * (d ^ 2 + 5 * d + 5)) - (d + 2) * ((2 * d + 5) * (d + 1))) /
        ((2 * d + 5) * (d + 1)) by field_simp; ring, div_pow, div_lt_iff₀ (by positivity)]
    have : 0 < 16 * (d : ℝ) ^ 4 + 104 * d ^ 3 + 184 * d ^ 2 + 100 * d := by positivity
    linear_combination this

/-- Theorem 1(c). The bounds hold for the unweighted and for the weighted price. -/
theorem perc_bounds {d : ℕ} (hd : 2 ≤ d) {P : Game d → Prop}
    (hP : P = Game.Unweighted ∨ P = weighted) :
    ∃ p, IsLUB (ratios P Game.perc) p ∧ lower d ≤ p ∧ p ≤ lower d + 3 * d := by
  have key (regime : Congestion.Regime) : ∃ p, IsLUB (Congestion.Ratios d regime .perceived) p ∧
      lower d ≤ p ∧ p ≤ lower d + 3 * d := by
    have h := (Congestion.main hd).2.2.2.2.2.2 regime
    have hu := (Congestion.main hd).2.2.2.2.2.1
    have hpos : 0 < Congestion.percLower d := by
      have := (Congestion.scale_spec hd).1
      unfold Congestion.percLower
      positivity
    have hne : (Congestion.Ratios d regime .perceived).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at h
      linarith [h.1]
    have hbdd : BddAbove (Congestion.Ratios d regime .perceived) :=
      ⟨_, Congestion.mem_upperBounds_ratios fun G s q _ hs hq => hu G s q trivial hs hq⟩
    rw [lower_eq]
    exact ⟨_, isLUB_csSup hne hbdd, h.1, h.2⟩
  rcases hP with rfl | rfl
  · rw [(ratios_perc d).1]
    exact key .unit
  · rw [(ratios_perc d).2]
    exact key .weighted

/-- Corollary 3. By `perc_bounds` the supremum is the price for every `d ≥ 2`. -/
theorem perc_limit :
    Tendsto (fun d : ℕ => sSup (ratios (d := d) Game.Unweighted Game.perc) / (d : ℝ) ^ (4 / 3 : ℝ))
        atTop (𝓝 (2 ^ (2 / 3 : ℝ) / 3)) ∧
      Tendsto (fun d : ℕ => sSup (ratios (d := d) weighted Game.perc) / (d : ℝ) ^ (4 / 3 : ℝ))
        atTop (𝓝 (2 ^ (2 / 3 : ℝ) / 3)) := by
  simp only [(ratios_perc _).1, (ratios_perc _).2]
  exact ⟨Congestion.perceived_equivalent .unit, Congestion.perceived_equivalent .weighted⟩

/-- Observation 4. The upper bounds hold against every profile. -/
theorem upper_bounds {d : ℕ} (hd : 2 ≤ d) (G : Game d) {s q : G.Profile} (hs : G.Nash s)
    (hq : G.Legal q) :
    (G.Unweighted → G.pres s ≤ unweightedPrice d * G.pres q) ∧
      G.pres s ≤ weightedPrice d * G.pres q ∧ G.perc s ≤ (lower d + 3 * d) * G.perc q := by
  obtain ⟨-, -, -, h₁, h₂, h₃, -⟩ := Congestion.main hd
  rw [weightedPrice_eq, lower_eq]
  exact ⟨fun h => h₁ (toLib G) s q h hs hq, h₂ (toLib G) s q trivial hs hq,
    h₃ (toLib G) s q trivial hs hq⟩

/-! Small tests of the definitions. -/

/-- Two players in the clusters `c 0` and `c 1`, and one resource of cost `x`. -/
private noncomputable abbrev pair (c : Fin 2 → Fin 3) : Game 2 where
  players := 2
  resources := 1
  atLeastTwo := le_rfl
  cluster := c
  strategies _ := {{0}}
  strategies_nonempty _ := ⟨_, Finset.mem_singleton_self _⟩
  weight _ := 1
  weight_pos _ := one_pos
  slope _ := 1
  slope_nonneg _ := zero_le_one
  intercept _ := 0
  intercept_nonneg _ := le_rfl

/-- Both players use the resource. -/
private abbrev both (c : Fin 2 → Fin 3) : (pair c).Profile := fun _ => ({0} : Finset (Fin 1))

/-- Players in different leaf clusters do not see each other: each expects cost 1 and pays 2. -/
example : (pair ![1, 2]).pres (both _) = 2 ∧ (pair ![1, 2]).perc (both _) = 4 := by
  constructor <;>
    simp only [Game.pres, Game.perc, Game.presumedCost, Game.perceivedCost, Game.visibleLoad,
      Game.fullLoad, Game.usage, Game.Sees, Fin.sum_univ_two, Finset.sum_singleton] <;>
    norm_num

/-- With one player in cluster `0`, both see the full load. -/
example : (pair ![0, 2]).pres (both _) = 4 := by
  simp only [Game.pres, Game.presumedCost, Game.visibleLoad, Game.usage, Game.Sees,
    Fin.sum_univ_two, Finset.sum_singleton]
  norm_num

example : unweightedPrice 2 = 119 / 33 ∧ unweightedPrice 3 = 93 / 20 ∧ unweightedPrice 4 = 369 / 65 := by
  norm_num [unweightedPrice]

end Challenge

/-- info: 'Challenge.pres_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.pres_unweighted
/-- info: 'Challenge.pres_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.pres_weighted
/-- info: 'Challenge.linear_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.linear_growth
/-- info: 'Challenge.perc_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.perc_bounds
/-- info: 'Challenge.perc_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.perc_limit
/-- info: 'Challenge.upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.upper_bounds
