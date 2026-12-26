import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators

namespace Congestion

/-- A finite atomic game. Cluster zero sees every player. -/
structure Game (d : ℕ) where
  players : ℕ
  resources : ℕ
  atLeastTwo : 2 ≤ players
  cluster : Fin players → Fin (d + 1)
  menu : Fin players → Finset (Finset (Fin resources))
  menu_nonempty : ∀ i, (menu i).Nonempty
  weight : Fin players → ℝ
  weight_pos : ∀ i, 0 < weight i
  slope : Fin resources → ℝ
  slope_nonneg : ∀ r, 0 ≤ slope r
  intercept : Fin resources → ℝ
  intercept_nonneg : ∀ r, 0 ≤ intercept r

inductive Objective where
  | presumed | perceived

inductive Regime where
  | unit | weighted

namespace Game

variable {d : ℕ} (G : Game d)

abbrev Profile := Fin G.players → Finset (Fin G.resources)

def Legal (s : G.Profile) : Prop := ∀ i, s i ∈ G.menu i

def UnitWeights : Prop := ∀ i, G.weight i = 1

def InRegime : Regime → Prop
  | .unit => G.UnitWeights
  | .weighted => True

def Sees (i j : Fin G.players) : Prop :=
  G.cluster i = 0 ∨ G.cluster j = 0 ∨ G.cluster i = G.cluster j

noncomputable def usage (s : G.Profile) (r : Fin G.resources) (i : Fin G.players) : ℝ :=
  if r ∈ s i then G.weight i else 0

noncomputable def visibleLoad (s : G.Profile) (i : Fin G.players) (r : Fin G.resources) : ℝ := by
  classical
  exact ∑ j, if G.Sees i j then G.usage s r j else 0

noncomputable def fullLoad (s : G.Profile) (r : Fin G.resources) : ℝ :=
  ∑ j, G.usage s r j

def latency (r : Fin G.resources) (load : ℝ) : ℝ := G.slope r * load + G.intercept r

noncomputable def resourceLatency (o : Objective) (s : G.Profile)
    (i : Fin G.players) (r : Fin G.resources) : ℝ :=
  G.latency r (match o with
    | .presumed => G.visibleLoad s i r
    | .perceived => G.fullLoad s r)

noncomputable def privateCost (o : Objective) (s : G.Profile) (i : Fin G.players) : ℝ :=
  ∑ r ∈ s i, G.resourceLatency o s i r

noncomputable def resourceCost (o : Objective) (s : G.Profile) (r : Fin G.resources) : ℝ :=
  ∑ i, G.usage s r i * G.resourceLatency o s i r

noncomputable def socialCost (o : Objective) (s : G.Profile) : ℝ :=
  ∑ i, G.weight i * G.privateCost o s i

noncomputable def deviation (s : G.Profile) (i : Fin G.players) (a : Finset (Fin G.resources)) :
    G.Profile := Function.update s i a

def Nash (s : G.Profile) : Prop :=
  G.Legal s ∧ ∀ i a, a ∈ G.menu i →
    G.privateCost .presumed s i ≤ G.privateCost .presumed (G.deviation s i a) i

def Minimum (o : Objective) (q : G.Profile) : Prop :=
  G.Legal q ∧ ∀ x, G.Legal x → G.socialCost o q ≤ G.socialCost o x

def PositiveCosts (o : Objective) : Prop := ∀ s, G.Legal s → 0 < G.socialCost o s

noncomputable def multiplier (u v : ℝ) (i : Fin G.players) : ℝ :=
  if G.cluster i = 0 then u else v

/-- The relaxed cost of a unilateral entry charges the entrant's weight even on
    a resource already in her strategy. -/
noncomputable def resourceNash (s q : G.Profile) (u v : ℝ) (r : Fin G.resources) : ℝ :=
  ∑ i, G.multiplier u v i *
    (G.usage s r i * G.resourceLatency .presumed s i r -
      G.usage q r i * G.latency r (G.visibleLoad s i r + G.weight i))

private theorem usage_nonneg (s : G.Profile) (r : Fin G.resources) (i : Fin G.players) :
    0 ≤ G.usage s r i := by
  unfold usage
  split
  · exact (G.weight_pos i).le
  · exact le_rfl

private theorem visibleLoad_deviation_le (s : G.Profile) (i : Fin G.players)
    (a : Finset (Fin G.resources)) (r : Fin G.resources) :
    G.visibleLoad (G.deviation s i a) i r ≤ G.visibleLoad s i r + G.weight i := by
  classical
  unfold visibleLoad
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv_rhs =>
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      if G.Sees i j then G.usage (G.deviation s i a) r j else 0) =
      ∑ j ∈ Finset.univ.erase i, if G.Sees i j then G.usage s r j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [usage, deviation, Function.update_of_ne hji]
  have hself : G.Sees i i := Or.inr (Or.inr rfl)
  have hw := G.weight_pos i
  have husage := G.usage_nonneg s r i
  simp only [hrest, ite_eq_left hself]
  have : G.usage (G.deviation s i a) r i ≤ G.weight i := by
    unfold usage
    split
    · exact le_rfl
    · exact hw.le
  linarith

theorem socialCost_eq_resources (o : Objective) (s : G.Profile) :
    G.socialCost o s = ∑ r, G.resourceCost o s r := by
  classical
  unfold socialCost privateCost resourceCost
  simp only [Finset.mul_sum]
  trans ∑ i, ∑ r, G.usage s r i * G.resourceLatency o s i r
  · apply Finset.sum_congr rfl
    intro i _
    simp [usage]
  · exact Finset.sum_comm

private theorem deviation_cost_le (s : G.Profile) (i : Fin G.players)
    (a : Finset (Fin G.resources)) :
    G.privateCost .presumed (G.deviation s i a) i ≤
      ∑ r ∈ a, G.latency r (G.visibleLoad s i r + G.weight i) := by
  classical
  simp only [privateCost, deviation, Function.update_self, resourceLatency]
  apply Finset.sum_le_sum
  intro r _
  exact add_le_add
    (mul_le_mul_of_nonneg_left (G.visibleLoad_deviation_le s i a r) (G.slope_nonneg r)) le_rfl

theorem sum_resourceNash_nonpos (s q : G.Profile) (hs : G.Nash s) (hq : G.Legal q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∑ r, G.resourceNash s q u v r ≤ 0 := by
  classical
  unfold resourceNash
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro i _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact ite_nonneg hu hv
  · apply sub_nonpos.mpr
    have h₁ : (∑ r, G.usage s r i * G.resourceLatency .presumed s i r) =
        G.weight i * G.privateCost .presumed s i := by
      simp [usage, privateCost, Finset.mul_sum]
    have h₂ : (∑ r, G.usage q r i * G.latency r (G.visibleLoad s i r + G.weight i)) =
        G.weight i * ∑ r ∈ q i, G.latency r (G.visibleLoad s i r + G.weight i) := by
      simp [usage, Finset.mul_sum]
    rw [h₁, h₂]
    exact mul_le_mul_of_nonneg_left
      ((hs.2 i (q i) (hq i)).trans (G.deviation_cost_le s i (q i))) (G.weight_pos i).le

theorem exists_minimum (o : Objective) (q : G.Profile) (hq : G.Legal q) :
    ∃ x, G.Minimum o x := by
  classical
  have hne : (Finset.univ.filter G.Legal).Nonempty := ⟨q, by simp [hq]⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (Finset.univ.filter G.Legal) (G.socialCost o) hne
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun y hy => hmin y (by simp [hy])⟩

end Game

/-- The class-wide price is taken over games and actual optimum profiles with
    positive cost. Taking all pure equilibria gives the same supremum as taking
    the worst one in each game, because the profiles are finite. -/
def Ratios (d : ℕ) (regime : Regime) (o : Objective) : Set ℝ :=
  {x | ∃ (G : Game d) (s q : G.Profile), G.InRegime regime ∧
    G.Nash s ∧ G.Minimum o q ∧ 0 < G.socialCost o q ∧
    x = G.socialCost o s / G.socialCost o q}

def Upper (d : ℕ) (regime : Regime) (o : Objective) (bound : ℝ) : Prop :=
  ∀ (G : Game d) (s q : G.Profile), G.InRegime regime → G.Nash s → G.Legal q →
    G.socialCost o s ≤ bound * G.socialCost o q

/-- A comparison with a legal profile suffices for a lower bound, provided the
    game has positive social cost on every legal profile. -/
def Witness (d : ℕ) (regime : Regime) (o : Objective) (bound : ℝ) : Prop :=
  ∃ (G : Game d) (s q : G.Profile), G.InRegime regime ∧ G.Nash s ∧
    G.Legal q ∧ G.PositiveCosts o ∧ bound ≤ G.socialCost o s / G.socialCost o q

def ResourceBound (d : ℕ) (regime : Regime) (o : Objective) (bound : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    ∀ (G : Game d) (s q : G.Profile) (r : Fin G.resources), G.InRegime regime →
      G.resourceCost o s r ≤ bound * G.resourceCost o q r + G.resourceNash s q u v r

theorem upper_of_resourceBound {d regime o bound}
    (h : ResourceBound d regime o bound) : Upper d regime o bound := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  intro G s q hG hs hq
  rw [G.socialCost_eq_resources, G.socialCost_eq_resources]
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => h G s q r hG)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hn := G.sum_resourceNash_nonpos s q hs hq hu hv
  linarith

theorem mem_upperBounds_ratios {d regime o bound} (h : Upper d regime o bound) :
    bound ∈ upperBounds (Ratios d regime o) := by
  rintro _ ⟨G, s, q, hG, hs, hq, hpos, rfl⟩
  exact (div_le_iff₀ hpos).2 (h G s q hG hs hq.1)

theorem exists_ratio_ge {d regime o bound} (h : Witness d regime o bound) (hb : 0 ≤ bound) :
    ∃ x ∈ Ratios d regime o, bound ≤ x := by
  obtain ⟨G, s, q, hG, hs, hq, hpos, hbound⟩ := h
  obtain ⟨x, hx⟩ := G.exists_minimum o q hq
  refine ⟨_, ⟨G, s, x, hG, hs, hx, hpos x hx.1, rfl⟩, ?_⟩
  apply (le_div_iff₀ (hpos x hx.1)).2
  exact (mul_le_mul_of_nonneg_left (hx.2 q hq) hb).trans ((le_div_iff₀ (hpos q hq)).1 hbound)

theorem Witness.weighted {d o b} (h : Witness d .unit o b) : Witness d .weighted o b := by
  obtain ⟨G, s, q, _, hs, hq, hp, hb⟩ := h
  exact ⟨G, s, q, trivial, hs, hq, hp, hb⟩

noncomputable def unitPres (d : ℕ) : ℝ :=
  if d = 2 then 119 / 33 else if d = 3 then 93 / 20 else
    (2 * (d : ℝ) + 1) * ((d : ℝ)^2 + 5 * d + 5) / ((2 * (d : ℝ) + 5) * (d + 1))

noncomputable def radius (d : ℕ) : ℝ :=
  (Real.sqrt d + Real.sqrt ((d : ℝ) + 4)) / 2

noncomputable def weightedPres (d : ℕ) : ℝ := radius d ^ 2

noncomputable def scale (d : ℕ) : ℝ := ((d : ℝ) / 2) ^ (1 / 3 : ℝ)

noncomputable def percLower (d : ℕ) : ℝ := 4 * scale d ^ 4 / 3

noncomputable def percUpper (d : ℕ) : ℝ := percLower d + 3 * d

/-- The six concrete obligations proved independently of the class-wide supremum. -/
structure Inputs (d : ℕ) : Prop where
  unit_pres_resource : ResourceBound d .unit .presumed (unitPres d)
  unit_pres_game : Witness d .unit .presumed (unitPres d)
  weighted_pres_resource : ResourceBound d .weighted .presumed (weightedPres d)
  weighted_pres_games : ∀ b, 0 ≤ b → b < weightedPres d → Witness d .weighted .presumed b
  perc_resource : ResourceBound d .weighted .perceived (percUpper d)
  perc_game : Witness d .unit .perceived (percLower d)

def Claim (d : ℕ) : Prop :=
  IsLUB (Ratios d .unit .presumed) (unitPres d) ∧
  unitPres d ∈ Ratios d .unit .presumed ∧
  IsLUB (Ratios d .weighted .presumed) (weightedPres d) ∧
  Upper d .unit .presumed (unitPres d) ∧
  Upper d .weighted .presumed (weightedPres d) ∧
  Upper d .weighted .perceived (percUpper d) ∧
  ∀ regime, percLower d ≤ sSup (Ratios d regime .perceived) ∧
    sSup (Ratios d regime .perceived) ≤ percUpper d

theorem radius_pos (d : ℕ) : 0 < radius d := by
  unfold radius
  positivity

theorem radius_sq (d : ℕ) : radius d ^ 2 = 1 + Real.sqrt d * radius d := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : 0 ≤ (d : ℝ) + 4 := by positivity
  have h₁ := Real.sq_sqrt hd
  have h₂ := Real.sq_sqrt h4
  unfold radius
  nlinarith

theorem weightedPres_spec {d : ℕ} (hd : 2 ≤ d) :
    1 < weightedPres d ∧ (weightedPres d - 1) ^ 2 = (d : ℝ) * weightedPres d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs := Real.sqrt_pos.2 hd'
  have hr := radius_pos d
  have heq : weightedPres d - 1 = Real.sqrt d * radius d := by
    unfold weightedPres
    linarith [radius_sq d]
  constructor
  · have hp := mul_pos hs hr
    linarith
  · rw [heq, mul_pow, Real.sq_sqrt hd'.le]
    rfl

theorem scale_spec {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ scale d ∧ 2 * scale d ^ 3 = (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 1 ≤ (d : ℝ) / 2 := by linarith
  have h₀ : 0 ≤ (d : ℝ) / 2 := by positivity
  constructor
  · unfold scale
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) h₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
  · unfold scale
    rw [← Real.rpow_natCast, ← Real.rpow_mul h₀]
    norm_num; ring

private theorem unitPres_nonneg (d : ℕ) : 0 ≤ unitPres d := by
  unfold unitPres
  split
  · norm_num
  · split
    · norm_num
    · positivity

private theorem percLower_nonneg (d : ℕ) : 0 ≤ percLower d := by
  unfold percLower
  positivity

theorem main_of_inputs {d : ℕ} (hd : 2 ≤ d) (inputs : Inputs d) : Claim d := by
  have hu := upper_of_resourceBound inputs.unit_pres_resource
  have hw := upper_of_resourceBound inputs.weighted_pres_resource
  have hp := upper_of_resourceBound inputs.perc_resource
  have huu := mem_upperBounds_ratios hu
  obtain ⟨x, hx, hle⟩ := exists_ratio_ge inputs.unit_pres_game (unitPres_nonneg d)
  have hattain : unitPres d ∈ Ratios d .unit .presumed :=
    le_antisymm (huu hx) hle ▸ hx
  refine ⟨⟨huu, fun b hb => hb hattain⟩, hattain, ⟨mem_upperBounds_ratios hw, ?_⟩,
    hu, hw, hp, ?_⟩
  · intro b hb
    by_contra! hbw
    let c := (max b 0 + weightedPres d) / 2
    have hwpos : 0 < weightedPres d := zero_lt_one.trans (weightedPres_spec hd).1
    have hm : max b 0 < weightedPres d := max_lt hbw hwpos
    have hc0 : 0 ≤ c := by dsimp [c]; linarith [le_max_right b (0 : ℝ)]
    have hcw : c < weightedPres d := by dsimp [c]; linarith
    have hbc : b < c := by dsimp [c]; linarith [le_max_left b (0 : ℝ)]
    obtain ⟨x, hx, hcx⟩ := exists_ratio_ge (inputs.weighted_pres_games c hc0 hcw) hc0
    exact (not_lt_of_ge ((hcx.trans (hb hx)))) hbc
  · intro regime
    have hwitness : Witness d regime .perceived (percLower d) := by
      cases regime
      · exact inputs.perc_game
      · exact inputs.perc_game.weighted
    have hupper : Upper d regime .perceived (percUpper d) :=
      fun G s q _ hs hq => hp G s q trivial hs hq
    have hub := mem_upperBounds_ratios hupper
    obtain ⟨x, hx, hle⟩ := exists_ratio_ge hwitness (percLower_nonneg d)
    exact ⟨hle.trans (le_csSup ⟨_, hub⟩ hx), csSup_le ⟨x, hx⟩ hub⟩

end Congestion
