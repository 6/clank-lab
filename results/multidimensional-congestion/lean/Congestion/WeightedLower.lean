import Congestion.Game

open scoped BigOperators

namespace Congestion
namespace WeightedChain

private theorem singleton_cost {d : ℕ} (G : Game d) (s : G.Profile)
    (i : Fin G.players) (a : Fin G.resources) (ha : s i = {a}) :
    G.privateCost .presumed s i = G.latency a (G.visibleLoad s i a) := by
  simp [Game.privateCost, Game.resourceLatency, ha]

private theorem visibleLoad_unique {d : ℕ} (G : Game d) (s : G.Profile)
    (i : Fin G.players) (a : Fin G.resources) (hi : a ∈ s i)
    (h : ∀ j, G.Sees i j → a ∈ s j → j = i) :
    G.visibleLoad s i a = G.weight i := by
  classical
  unfold Game.visibleLoad
  rw [Finset.sum_eq_single i]
  · simp [Game.usage, Game.Sees, hi]
  · intro j _ hji
    by_cases hs : G.Sees i j
    · have hj : a ∉ s j := fun hj => hji (h j hs hj)
      simp [Game.usage, hs, hj]
    · simp [hs]
  · simp

private theorem visibleLoad_enter {d : ℕ} (G : Game d) (s : G.Profile)
    (i : Fin G.players) (a : Fin G.resources) (hi : a ∉ s i) :
    G.visibleLoad (G.deviation s i {a}) i a = G.visibleLoad s i a + G.weight i := by
  classical
  unfold Game.visibleLoad
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      if G.Sees i j then G.usage (G.deviation s i {a}) a j else 0) =
      ∑ j ∈ Finset.univ.erase i, if G.Sees i j then G.usage s a j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Game.deviation, Game.usage, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hself : G.Sees i i := Or.inr (Or.inr rfl)
  rw [hrest]
  simp only [hself, ↓reduceIte, Game.deviation, Game.usage, Function.update_self,
    Finset.mem_singleton_self, hi, add_zero]

private theorem positive_singletons {d : ℕ} (G : Game d)
    (hplayers : Nonempty (Fin G.players)) (hslope : ∀ a, 0 < G.slope a)
    (hmenu : ∀ s, G.Legal s → ∀ i, ∃ a, s i = {a}) : G.PositiveCosts .presumed := by
  classical
  intro s hs
  unfold Game.socialCost
  apply Finset.sum_pos
  · intro i _
    obtain ⟨a, ha⟩ := hmenu s hs i
    have hload : G.weight i ≤ G.visibleLoad s i a := by
      unfold Game.visibleLoad
      have hself : G.Sees i i := Or.inr (Or.inr rfl)
      have hterm : (if G.Sees i i then G.usage s a i else 0) = G.weight i := by
        simp [hself, Game.usage, ha]
      rw [← hterm]
      apply Finset.single_le_sum (f := fun j => if G.Sees i j then G.usage s a j else 0) _ (Finset.mem_univ i)
      intro j _
      by_cases hj : G.Sees i j
      · by_cases hmem : a ∈ s j <;> simp [hj, Game.usage, hmem, (G.weight_pos j).le]
      · simp [hj]
    rw [singleton_cost G s i a ha]
    apply mul_pos (G.weight_pos i)
    unfold Game.latency
    exact add_pos_of_pos_of_nonneg (mul_pos (hslope a) ((G.weight_pos i).trans_le hload))
      (G.intercept_nonneg a)
  · exact Finset.univ_nonempty

private abbrev Coordinates (n d : ℕ) := Fin (n + 1) × Fin (d + 1)

private abbrev Players (n d : ℕ) := Fintype.card (Coordinates n d)

private noncomputable def coordinates (n d : ℕ) : Fin (Players n d) ≃ Coordinates n d :=
  (Fintype.equivFin _).symm

/-- Each block has a center stage followed by a stage with one player per leaf. -/
private def stage {n d : ℕ} (p : Coordinates n d) : ℕ :=
  2 * p.1.val + if p.2 = 0 then 0 else 1

private theorem stage_lt {n d : ℕ} (p : Coordinates n d) : stage p < 2 * (n + 1) := by
  have := p.1.isLt
  unfold stage
  split <;> omega

private theorem stage_eq {n d : ℕ} (p q : Coordinates n d) :
    stage p = stage q ↔ p.1 = q.1 ∧ (p.2 = 0 ↔ q.2 = 0) := by
  unfold stage
  simp only [Fin.ext_iff]
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;> simp [hp, hq] <;> omega

private theorem sees_before {n d : ℕ} {p q : Coordinates n d}
    (h : stage q + 1 = stage p) : p.2 = 0 ∨ q.2 = 0 := by
  unfold stage at h
  by_cases hp : p.2 = 0
  · exact Or.inl hp
  · right
    by_contra hq
    simp [hp, hq] at h
    omega

private noncomputable def factor (d : ℕ) (c : Fin (d + 1)) : ℝ :=
  if c = 0 then 1 else (Real.sqrt d)⁻¹

private noncomputable def w {n d : ℕ} (p : Coordinates n d) : ℝ :=
  factor d p.2 / radius d ^ stage p

private theorem sqrt_pos {d : ℕ} (hd : 0 < d) : 0 < Real.sqrt (d : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 hd)

private theorem factor_pos {d : ℕ} (hd : 0 < d) (c : Fin (d + 1)) :
    0 < factor d c := by
  unfold factor
  split
  · norm_num
  · exact inv_pos.mpr (sqrt_pos hd)

private theorem w_pos {n d : ℕ} (hd : 0 < d) (p : Coordinates n d) :
    0 < w p := div_pos (factor_pos hd p.2) (pow_pos (radius_pos d) _)

/-- Resource zero is the first center's alternative. Stage `t` uses resource `t + 1`. -/
private abbrev Resources (n : ℕ) := 2 * (n + 1) + 1

private def home {n d : ℕ} (p : Coordinates n d) : Fin (Resources n) :=
  ⟨stage p + 1, by have := stage_lt p; unfold Resources; omega⟩

private def before {n d : ℕ} (p : Coordinates n d) : Fin (Resources n) :=
  ⟨stage p, by have := stage_lt p; unfold Resources; omega⟩

private noncomputable abbrev game (n d : ℕ) (hd : 0 < d) : Game d where
  players := Players n d
  resources := Resources n
  atLeastTwo := by
    change 2 ≤ Fintype.card (Coordinates n d)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_trans (by omega : 2 ≤ 1 * (d + 1)) (Nat.mul_le_mul_right _ (by omega))
  cluster i := (coordinates n d i).2
  menu i := {{home (coordinates n d i)}, {before (coordinates n d i)}}
  menu_nonempty i := ⟨_, Finset.mem_insert_self _ _⟩
  weight i := w (coordinates n d i)
  weight_pos i := w_pos hd _
  slope a := (radius d ^ (a.val - 1)) ^ 2
  slope_nonneg _ := sq_nonneg _
  intercept _ := 0
  intercept_nonneg _ := le_rfl

variable {n d : ℕ} (hd : 0 < d)

private noncomputable def equilibrium : (game n d hd).Profile :=
  fun i => {home (coordinates n d i)}

private noncomputable def comparator : (game n d hd).Profile :=
  fun i => {before (coordinates n d i)}

private theorem chain_unique (i j : Fin (Players n d))
    (hs : (game n d hd).Sees i j)
    (ht : stage (coordinates n d i) = stage (coordinates n d j)) : j = i := by
  obtain ⟨hk, hc⟩ := (stage_eq _ _).1 ht
  change (coordinates n d i).2 = 0 ∨ (coordinates n d j).2 = 0 ∨
    (coordinates n d i).2 = (coordinates n d j).2 at hs
  have hc' : (coordinates n d i).2 = (coordinates n d j).2 := by
    rcases hs with hi | hj | h
    · exact hi.trans (hc.mp hi).symm
    · exact (hc.mpr hj).trans hj.symm
    · exact h
  exact (coordinates n d).injective (Prod.ext hk hc').symm

private theorem eq_load (i : Fin (Players n d)) :
    (game n d hd).visibleLoad (equilibrium hd) i (home (coordinates n d i)) =
      w (coordinates n d i) := by
  apply visibleLoad_unique
  · exact Finset.mem_singleton_self _
  · intro j hs hj
    change home (coordinates n d i) ∈ ({home (coordinates n d j)} :
      Finset (Fin (Resources n))) at hj
    rw [Finset.mem_singleton, Fin.ext_iff] at hj
    exact chain_unique hd i j hs (by simpa only [home, Nat.add_right_cancel_iff] using hj)

private theorem comp_load (i : Fin (Players n d)) :
    (game n d hd).visibleLoad (comparator hd) i (before (coordinates n d i)) =
      w (coordinates n d i) := by
  apply visibleLoad_unique
  · exact Finset.mem_singleton_self _
  · intro j hs hj
    change before (coordinates n d i) ∈ ({before (coordinates n d j)} :
      Finset (Fin (Resources n))) at hj
    rw [Finset.mem_singleton, Fin.ext_iff] at hj
    exact chain_unique hd i j hs hj

private theorem previous_load (i : Fin (Players n d)) :
    (game n d hd).visibleLoad (equilibrium hd) i (before (coordinates n d i)) =
      ∑ p : Coordinates n d, if stage p + 1 = stage (coordinates n d i) then w p else 0 := by
  classical
  unfold Game.visibleLoad
  trans ∑ j : Fin (Players n d),
      if stage (coordinates n d j) + 1 = stage (coordinates n d i) then
        w (coordinates n d j) else 0
  · apply Finset.sum_congr rfl
    intro j _
    have hm : before (coordinates n d i) ∈ equilibrium hd j ↔
        stage (coordinates n d j) + 1 = stage (coordinates n d i) := by
      change before _ ∈ ({home _} : Finset (Fin (Resources n))) ↔ _
      rw [Finset.mem_singleton, Fin.ext_iff]
      exact eq_comm
    by_cases h : stage (coordinates n d j) + 1 = stage (coordinates n d i)
    · have hs : (game n d hd).Sees i j := by
        rcases sees_before h with hi | hj
        · exact Or.inl hi
        · exact Or.inr (Or.inl hj)
      simp only [hs, h, Game.usage, hm.mpr h, ↓reduceIte]
    · simp only [h, Game.usage, mt hm.mp h, ↓reduceIte, ite_self]
  · exact (coordinates n d).sum_comp
      (fun p => if stage p + 1 = stage (coordinates n d i) then w p else 0)

private noncomputable def totalFactor (d : ℕ) (c : Fin (d + 1)) : ℝ :=
  if c = 0 then 1 else Real.sqrt d

include hd in
private theorem cohort_weight (p : Coordinates n d) :
    (∑ q : Coordinates n d, if stage q = stage p then w q else 0) =
      totalFactor d p.2 / radius d ^ stage p := by
  classical
  rw [Fintype.sum_prod_type]
  have houter (k : Fin (n + 1)) :
      (∑ c : Fin (d + 1), if stage (k, c) = stage p then w (k, c) else 0) =
      if k = p.1 then
        ∑ c : Fin (d + 1),
          if (c = 0 ↔ p.2 = 0) then factor d c / radius d ^ stage p else 0
      else 0 := by
    by_cases hk : k = p.1
    · simp only [ite_eq_left hk]
      apply Finset.sum_congr rfl
      intro c _
      have he := stage_eq (k, c) p
      change stage (k, c) = stage p ↔ k = p.1 ∧ (c = 0 ↔ p.2 = 0) at he
      by_cases hc : c = 0 ↔ p.2 = 0
      · simp [hc, w, he.mpr ⟨hk, hc⟩]
      · simp [hc, he]
    · simp [stage_eq, hk]
  simp_rw [houter]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  by_cases hp : p.2 = 0
  · simp [hp, factor, totalFactor]
  · rw [Fin.sum_univ_succ]
    simp only [hp, iff_false, not_true_eq_false, ↓reduceIte, Fin.succ_ne_zero,
      factor, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, zero_add, totalFactor]
    have hs := (sqrt_pos hd).ne'
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
    field_simp [(pow_pos (radius_pos d) (stage p)).ne']
    nlinarith

private theorem load_before_formula (i : Fin (Players n d)) :
    let p := coordinates n d i
    (game n d hd).visibleLoad (equilibrium hd) i (before p) =
      if stage p = 0 then 0 else
        factor d p.2 * Real.sqrt d / radius d ^ (stage p - 1) := by
  dsimp only
  rw [previous_load]
  let p := coordinates n d i
  change (∑ q : Coordinates n d, if stage q + 1 = stage p then w q else 0) =
    if stage p = 0 then 0 else factor d p.2 * Real.sqrt d / radius d ^ (stage p - 1)
  by_cases ht : stage p = 0
  · simp [ht]
  · have hr : ∃ q : Coordinates n d, stage q + 1 = stage p ∧
        totalFactor d q.2 = factor d p.2 * Real.sqrt d := by
      by_cases hc : p.2 = 0
      · have hk : 0 < p.1.val := by
          have hn : 2 * p.1.val + 0 ≠ 0 := by simpa only [stage, hc, ↓reduceIte] using ht
          omega
        let k : Fin (n + 1) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
        let c : Fin (d + 1) := ⟨1, by omega⟩
        have hc' : c ≠ 0 := by simp [c, Fin.ext_iff]
        refine ⟨(k, c), ?_, ?_⟩
        · simp only [stage, hc, hc', ↓reduceIte, k]
          omega
        · simp [totalFactor, factor, hc, hc']
      · refine ⟨(p.1, 0), by simp [stage, hc], ?_⟩
        simp [totalFactor, factor, hc, (sqrt_pos hd).ne']
    obtain ⟨q, hq, hf⟩ := hr
    have hrewrite (j : Coordinates n d) :
        stage j + 1 = stage p ↔ stage j = stage q := by omega
    simp_rw [hrewrite]
    rw [cohort_weight hd q, hf, ite_eq_right ht]
    rw [show stage q = stage p - 1 by omega]

private theorem eq_player_cost (i : Fin (Players n d)) :
    let p := coordinates n d i
    (game n d hd).privateCost .presumed (equilibrium hd) i =
      (radius d ^ stage p) ^ 2 * w p := by
  dsimp only
  rw [singleton_cost _ _ _ _ rfl, eq_load]
  simp [Game.latency, home]

private theorem comp_player_cost (i : Fin (Players n d)) :
    let p := coordinates n d i
    (game n d hd).privateCost .presumed (comparator hd) i =
      (radius d ^ (stage p - 1)) ^ 2 * w p := by
  dsimp only
  rw [singleton_cost _ _ _ _ rfl, comp_load]
  simp [Game.latency, before]

/-- The previous cohort is fully visible to an entrant. The radius identity gives a tie. -/
private theorem backward_cost (i : Fin (Players n d)) :
    let p := coordinates n d i
    (game n d hd).privateCost .presumed
      ((game n d hd).deviation (equilibrium hd) i {before p}) i =
      (game n d hd).privateCost .presumed (equilibrium hd) i := by
  classical
  dsimp only
  let p := coordinates n d i
  have hnew : before p ∉ (equilibrium hd) i := by
    change before p ∉ ({home p} : Finset (Fin (Resources n)))
    simp [before, home, Fin.ext_iff]
  have ha : ((game n d hd).deviation (equilibrium hd) i {before p}) i = {before p} :=
    Function.update_self i _ _
  rw [singleton_cost _ _ _ _ ha, visibleLoad_enter _ _ _ _ hnew, eq_player_cost,
    load_before_formula]
  change (radius d ^ (stage p - 1)) ^ 2 *
      ((if stage p = 0 then 0 else factor d p.2 * Real.sqrt d /
        radius d ^ (stage p - 1)) + w p) + 0 =
    (radius d ^ stage p) ^ 2 * w p
  by_cases hz : stage p = 0
  · simp [hz]
  · rw [ite_eq_right hz, add_zero]
    have hp : radius d ^ stage p = radius d ^ (stage p - 1) * radius d := by
      conv_lhs => rw [show stage p = (stage p - 1) + 1 by omega]
      rw [pow_succ]
    unfold w
    rw [hp]
    have hpow := (pow_pos (radius_pos d) (stage p - 1)).ne'
    have hr := (radius_pos d).ne'
    field_simp
    linear_combination
      -factor d p.2 * (radius_sq d)

private theorem eq_nash : (game n d hd).Nash (equilibrium hd) := by
  classical
  constructor
  · intro i
    exact Finset.mem_insert_self _ _
  · intro i a ha
    change a ∈ ({ {home (coordinates n d i)}, {before (coordinates n d i)}} :
      Finset (Finset (Fin (Resources n)))) at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have hdev : (game n d hd).deviation (equilibrium hd) i
          {home (coordinates n d i)} = equilibrium hd := Function.update_eq_self i _
      rw [hdev]
    · obtain rfl := Finset.mem_singleton.mp ha
      exact (backward_cost hd i).ge

private theorem comp_legal : (game n d hd).Legal (comparator hd) := by
  intro i
  change {before (coordinates n d i)} ∈
    ({ {home (coordinates n d i)}, {before (coordinates n d i)}} :
      Finset (Finset (Fin (Resources n))))
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem game_positive : (game n d hd).PositiveCosts .presumed := by
  apply positive_singletons
  · exact ⟨(coordinates n d).symm (0, 0)⟩
  · intro a
    exact sq_pos_of_pos (pow_pos (radius_pos d) _)
  · intro s hs i
    have hi := hs i
    change s i ∈ ({ {home (coordinates n d i)}, {before (coordinates n d i)}} :
      Finset (Finset (Fin (Resources n)))) at hi
    rcases Finset.mem_insert.mp hi with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, Finset.mem_singleton.mp h⟩

private theorem eq_weighted_cost (i : Fin (Players n d)) :
    (game n d hd).weight i * (game n d hd).privateCost .presumed (equilibrium hd) i =
      factor d (coordinates n d i).2 ^ 2 := by
  rw [eq_player_cost]
  let p := coordinates n d i
  change w p * ((radius d ^ stage p) ^ 2 * w p) = factor d p.2 ^ 2
  unfold w
  have hpow := (pow_pos (radius_pos d) (stage p)).ne'
  field_simp

include hd in
private theorem sum_factor : (∑ c : Fin (d + 1), factor d c ^ 2) = 2 := by
  rw [Fin.sum_univ_succ]
  norm_num [factor, Fin.succ_ne_zero, Finset.sum_const, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ)), (Nat.cast_pos.2 hd : (0 : ℝ) < d).ne']

private theorem equilibrium_cost :
    (game n d hd).socialCost .presumed (equilibrium hd) = 2 * (n + 1 : ℝ) := by
  unfold Game.socialCost
  calc
    _ = ∑ i : Fin (Players n d), factor d (coordinates n d i).2 ^ 2 :=
      Finset.sum_congr rfl (fun i _ => eq_weighted_cost hd i)
    _ = _ := by
      rw [(coordinates n d).sum_comp (fun p => factor d p.2 ^ 2), Fintype.sum_prod_type]
      simp [sum_factor hd, Finset.sum_const, nsmul_eq_mul]
      ring

private theorem comp_weighted_cost (i : Fin (Players n d))
    (ht : 0 < stage (coordinates n d i)) :
    (game n d hd).weight i * (game n d hd).privateCost .presumed (comparator hd) i =
      factor d (coordinates n d i).2 ^ 2 / weightedPres d := by
  rw [comp_player_cost]
  let p := coordinates n d i
  change w p * ((radius d ^ (stage p - 1)) ^ 2 * w p) = factor d p.2 ^ 2 / weightedPres d
  have hp : radius d ^ stage p = radius d ^ (stage p - 1) * radius d := by
    have he : stage p = (stage p - 1) + 1 := by change 0 < stage p at ht; omega
    conv_lhs => rw [he]
    rw [pow_succ]
  unfold w weightedPres
  rw [hp]
  have hpow := (pow_pos (radius_pos d) (stage p - 1)).ne'
  have hr := (radius_pos d).ne'
  field_simp

/-- Each stage pays at most its equilibrium cost divided by the squared radius,
with an extra allowance of one for the first center. -/
private theorem comparator_cost_le :
    (game n d hd).socialCost .presumed (comparator hd) ≤
      (game n d hd).socialCost .presumed (equilibrium hd) / weightedPres d + 1 := by
  classical
  let first := (coordinates n d).symm (0, 0)
  have hfirst : coordinates n d first = (0, 0) := (coordinates n d).apply_symm_apply _
  have hstage : stage (coordinates n d first) = 0 := by simp [hfirst, stage]
  unfold Game.socialCost
  calc
    _ ≤ ∑ i : Fin (Players n d),
        (((game n d hd).weight i * (game n d hd).privateCost .presumed (equilibrium hd) i) /
          weightedPres d + (if i = first then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = first
      · subst i
        rw [comp_player_cost, eq_weighted_cost]
        change w (coordinates n d first) *
            ((radius d ^ (stage (coordinates n d first) - 1)) ^ 2 * w (coordinates n d first)) ≤ _
        have hboundary : (1 : ℝ) ≤ (weightedPres d)⁻¹ + 1 :=
          le_add_of_nonneg_left (inv_nonneg.mpr (sq_nonneg (radius d)))
        simpa [w, hfirst, factor, stage] using hboundary
      · have ht : 0 < stage (coordinates n d i) := by
          by_contra h
          have he : stage (coordinates n d i) = stage (coordinates n d first) := by omega
          obtain ⟨hk, hc⟩ := (stage_eq _ _).1 he
          have hc' : (coordinates n d i).2 = (coordinates n d first).2 := by
            rw [hfirst]
            exact hc.mpr (by simp [hfirst])
          exact hi ((coordinates n d).injective (Prod.ext hk hc'))
        rw [comp_weighted_cost hd i ht, eq_weighted_cost, ite_eq_right hi, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp

private theorem radius_square_pos (d : ℕ) : 0 < weightedPres d := by
  exact sq_pos_of_pos (radius_pos d)

private theorem witness_of_positive_dimension {d : ℕ} (hd : 0 < d) (b : ℝ)
    (hb : b < weightedPres d) : Witness d .weighted .presumed b := by
  have hW := radius_square_pos d
  have hgap : 0 < 1 - b / weightedPres d := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hW).mpr (by simpa using hb)
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (1 - b / weightedPres d))
  have hpos := game_positive (n := n) hd
  have hlegal := comp_legal (n := n) hd
  refine ⟨game n d hd, equilibrium hd, comparator hd, trivial, eq_nash hd, hlegal, hpos, ?_⟩
  apply (le_div_iff₀ (hpos _ hlegal)).mpr
  by_cases hb0 : 0 ≤ b
  · have hn' := (div_lt_iff₀ hgap).mp hn
    have hcost : (n : ℝ) ≤ (game n d hd).socialCost .presumed (equilibrium hd) := by
      rw [equilibrium_cost]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hlarge := hn'.le.trans (mul_le_mul_of_nonneg_right hcost hgap.le)
    let S := (game n d hd).socialCost .presumed (equilibrium hd)
    calc
      _ ≤ b * (S / weightedPres d + 1) :=
        mul_le_mul_of_nonneg_left (comparator_cost_le hd) hb0
      _ = S - (S * (1 - b / weightedPres d) - b) := by ring
      _ ≤ S := sub_le_self _ (sub_nonneg.mpr hlarge)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb0) (hpos _ hlegal).le).trans
      (hpos _ (eq_nash hd).1).le

private abbrev zeroGame : Game 0 where
  players := 2
  resources := 1
  atLeastTwo := le_rfl
  cluster _ := 0
  menu _ := {{0}}
  menu_nonempty _ := Finset.singleton_nonempty _
  weight _ := 1
  weight_pos _ := one_pos
  slope _ := 1
  slope_nonneg _ := zero_le_one
  intercept _ := 0
  intercept_nonneg _ := le_rfl

private theorem witness_zero (b : ℝ) (hb : b < weightedPres 0) :
    Witness 0 .weighted .presumed b := by
  classical
  let s : zeroGame.Profile := fun _ => {0}
  have hs : zeroGame.Legal s := fun _ => Finset.mem_singleton_self _
  have hpos : zeroGame.PositiveCosts .presumed := by
    apply positive_singletons zeroGame ⟨0⟩ (fun _ => one_pos)
    intro q hq i
    have hi : q i ∈ ({ {0}} : Finset (Finset (Fin 1))) := hq i
    exact ⟨0, Finset.mem_singleton.mp hi⟩
  refine ⟨zeroGame, s, s, trivial, ⟨hs, ?_⟩, hs, hpos, ?_⟩
  · intro i a ha
    have ha' : a ∈ ({ {0}} : Finset (Finset (Fin 1))) := ha
    have he : a = s i := Finset.mem_singleton.mp ha'
    rw [he]
    exact le_of_eq (congrArg (fun q => zeroGame.privateCost .presumed q i)
      (Function.update_eq_self i s).symm)
  · rw [div_self (hpos s hs).ne']
    have hW : weightedPres 0 = 1 := by norm_num [weightedPres, radius]
    exact (hb.trans_eq hW).le

end WeightedChain

/-- Finite alternating chains approach the weighted presumed-cost bound. -/
theorem weighted_pres_lower (d : ℕ) :
    ∀ b < weightedPres d, Witness d .weighted .presumed b := by
  intro b hb
  cases d with
  | zero => exact WeightedChain.witness_zero b hb
  | succ d => exact WeightedChain.witness_of_positive_dimension (Nat.succ_pos d) b hb

end Congestion
