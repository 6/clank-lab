import StarLink
import StarBias

/-!
# Theorem C, given the regular partition

`star_false`: with the constants in the order of section 1 a run can't end in a dangerous star. `breaker_wins`: Breaker
wins if `q² ≥ β n`, `β > 2`, `n` large, given `RegularPartition`.
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg)
open StarTwins (nbr mem_nbr pairs pairs_pos)
open PlainGame (Legal after Obeys)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

/-- **(L4) in a run of the rule,** from the bound of Lemma 2 and Theorem 1 for the two tests (`pay`). -/
theorem few_bad {V S : Type} [Fintype V] [Fintype S] {p : Params V S} {St : ℕ → State V S} {u v : ℕ → V} {m N : ℕ}
    {b' ν η E c₀ γ ζ b lam T ε n : ℝ} (h : Run p N St u v) (sh : Share p) (hn : n = Fintype.card V)
    (many : ∀ t < N, c₀ * p.q ≤ cl p.q St u v t) (deg_le : ∀ t ≤ N, ∀ x, deg (St t).toPos x ≤ p.q)
    (name : ChanceTest.Name V m b') (hE : E = ε * n ^ 2)
    (pay : ∀ star, (1 - η) * ∑ t ∈ range N, (cl p.q St u v t : ℝ) * ChanceTest.used p.q ν (fun t => (St t).toPos)
      (edge u v) t (name, star) (ChanceTest.pair (edge u v) t) - E ≤ ∑ t ∈ range N, ∑ f ∈ claims St u v t,
        ChanceTest.used p.q ν (fun t => (St t).toPos) (edge u v) (t + 1) (name, star) f)
    (hb' : 0 < b') (ν0 : 0 < ν) (hη : η ≤ 1 / 2) (ε0 : 0 ≤ ε) (hc : 0 < c₀) (hγ : 0 < γ) (hb : 0 < b)
    (hT : T = ζ * c₀ * γ * b) (T0 : 0 < T) (q0 : 0 < p.q) (n0 : 0 < n) (hl : 0 < lam)
    (hW : lam * n ≤ (name.1.1.card : ℝ)) (low : b * n ≤ (p.q : ℝ) ^ 2) (high : (p.q : ℝ) ^ 2 ≤ 4 * n)
    (he : ε ≤ T * lam / 12) (qL : 6 * ChanceTest.slope b' 4 ν / (lam * T) ≤ p.q) (tn : (N : ℝ) * p.q ≤ n ^ 2)
    (two : ∀ star, ((ChanceTest.offAll p.q ν (fun t => (St t).toPos) (edge u v) N (name, star)).card : ℝ) ≤
      T / 12 * name.1.1.card * n) :
    ((name.1.1.filter fun w => γ * p.q < ((badJoins St u v N (part name.1.2 name.1.1) p.q ν w).card : ℝ)).card : ℝ) ≤
      ζ * name.1.1.card := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have pl := plays h sh
  have k := ChanceTest.joins_both (c := cl p.q St u v) (D := claims St u v) (E := E) (c₀ := c₀) (η := η)
    (b₂ := 4) pl hb' ν0 q0 (by rw [← hn]; exact high) name hη (by rw [hE]; positivity) hc.le
    (fun t _ => Nat.sub_le _ _) many (fun t ht => claims_lost h ht) pay
  rw [hE] at k
  have o : ∀ star, ((ChanceTest.off p.q ν (fun t => (St t).toPos) (edge u v) N (name, star)).card : ℝ) ≤
      T / 12 * name.1.1.card * n := fun star =>
    (Nat.cast_le.2 (card_le_card (ChanceTest.off_sub _))).trans (two star)
  have m1 := ChanceTest.bad_both (q := p.q) (ν := ν) (P := fun t => (St t).toPos) (e := edge u v) (N := N) name
    (γ * p.q)
  refine le_trans (Nat.cast_le.2 (card_le_card fun w hw => ?_))
    (ChanceTest.arith4 hc hγ hb hT T0 q0' n0 (Nat.cast_nonneg _) (Nat.cast_nonneg N) hl hW low he qL tn k (o false)
      (o true) m1)
  obtain ⟨w1, w2⟩ := mem_filter.1 hw
  exact mem_filter.2 ⟨w1, w2.le.trans (Nat.cast_le.2 (card_le_card (bad_sub h sh name q0 deg_le w1)))⟩

/-- The classes that count are at most `m`, and they are `Classes`. -/
lemma main_card {V : Type} [Fintype V] {m : ℕ} (cut : V → Fin (m + 1)) (W : Finset V) :
    Fintype.card (Main cut W) ≤ m := by
  have h1 : Fintype.card (Main cut W) ≤ (univ.erase (0 : Fin (m + 1))).card := by
    rw [← card_univ, ← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine card_le_card fun k hk => ?_
    obtain ⟨k', -, rfl⟩ := mem_map.1 hk
    exact mem_erase.2 ⟨k'.2.1, mem_univ _⟩
  simpa using h1

lemma main_classes {V : Type} [Fintype V] {m : ℕ} {cut : V → Fin (m + 1)} {W F : Finset V}
    (h : ∀ k ≠ 0, ChanceTest.cls cut k ⊆ W ∨ (Disjoint W (ChanceTest.cls cut k) ∧
      (ChanceTest.cls cut k ⊆ F ∨ Disjoint (ChanceTest.cls cut k) F))) :
    Classes (part cut W) (fun k => decide (Disjoint (part cut W k) F)) W F := by
  refine ⟨fun k => k.2.2.1, fun k l ne => ?_, fun k => k.2.2.2, fun k hk => ?_, fun k hk => of_decide_eq_true hk⟩
  · refine disjoint_left.2 fun y h1 h2 => ne (Subtype.ext ?_)
    rw [← mem_cls.1 h1, ← mem_cls.1 h2]
  · have hk := of_decide_eq_false hk
    rcases h k.1 k.2.1 with a | ⟨-, a | a⟩
    · obtain ⟨y, hy⟩ := k.2.2.1
      exact absurd (a hy) (disjoint_right.1 k.2.2.2 hy)
    · exact a
    · exact absurd a hk

/-- Outside the classes lie only `W` and `V₀`. -/
lemma outside_card {V : Type} [Fintype V] {m : ℕ} {cut : V → Fin (m + 1)} {W F : Finset V}
    (h : ∀ k ≠ 0, ChanceTest.cls cut k ⊆ W ∨ (Disjoint W (ChanceTest.cls cut k) ∧
      (ChanceTest.cls cut k ⊆ F ∨ Disjoint (ChanceTest.cls cut k) F))) :
    (outside (part cut W)).card ≤ W.card + (ChanceTest.cls cut 0).card := by
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  have hy := (mem_filter.1 hy).2
  by_cases h0 : cut y = 0
  · exact mem_union_right _ (mem_cls.2 h0)
  · refine mem_union_left _ ?_
    have hy' : y ∈ ChanceTest.cls cut (cut y) := mem_cls.2 rfl
    rcases h (cut y) h0 with a | ⟨a, -⟩
    · exact a hy'
    · exact absurd hy' (hy ⟨cut y, h0, ⟨y, hy'⟩, a⟩)

/-- The arithmetic of the exceptions. -/
lemma few_enough {m k ε n c₀ κ₁ κ₂ q lam W : ℝ} (hk : k ≤ m) (ε0 : 0 ≤ ε) (n0 : 0 < n)
    (hc : 0 < c₀) (h1 : 0 < κ₁) (h2 : 0 < κ₂) (q0 : 0 < q) (low : 2 * n ≤ q ^ 2)
    (he : ε * (m / κ₂ + 4 / (c₀ * κ₁)) ≤ lam / 2) (hl : 0 < lam) (hW : lam * n ≤ W) :
    exceptions k (ε * n ^ 2) c₀ κ₁ κ₂ (1 / 8 * W) (1 / 8 * W) q < W := by
  unfold exceptions
  have e1 : ε * n ^ 2 / q ^ 2 ≤ ε * n := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left low (show 0 ≤ ε * n by positivity)
    have : 0 ≤ ε * n * n := by positivity
    linarith
  have e2 : k * (ε * n ^ 2 / (κ₂ * q ^ 2)) + 4 * (ε * n ^ 2) / (c₀ * κ₁ * q ^ 2) =
      (k / κ₂ + 4 / (c₀ * κ₁)) * (ε * n ^ 2 / q ^ 2) := by field_simp
  have e3 : (k / κ₂ + 4 / (c₀ * κ₁)) * (ε * n ^ 2 / q ^ 2) ≤ (m / κ₂ + 4 / (c₀ * κ₁)) * (ε * n ^ 2 / q ^ 2) := by
    gcongr
  have m0 : 0 ≤ m / κ₂ + 4 / (c₀ * κ₁) ∨ m / κ₂ + 4 / (c₀ * κ₁) < 0 := le_or_gt _ _
  have e4 : (m / κ₂ + 4 / (c₀ * κ₁)) * (ε * n ^ 2 / q ^ 2) ≤ lam / 2 * n := by
    rcases m0 with m0 | m0
    · have a := mul_le_mul_of_nonneg_left e1 m0
      have b := mul_le_mul_of_nonneg_right he n0.le
      linarith
    · have : (m / κ₂ + 4 / (c₀ * κ₁)) * (ε * n ^ 2 / q ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg m0.le (by positivity)
      have : 0 < lam / 2 * n := by positivity
      linarith
  have : 0 < lam * n := by positivity
  rw [e2]
  linarith

/-- **A run can't end in a dangerous star,** with all constants but `λ`, `ε` and the cut written out: `θ' = τ/4`,
`c₀ = ν = γ = σ = τ/16`, `η = τ²/64`. `two` is Lemma 2, `symm` steps 1 to 3 of (L5), `pay` Theorem 1 for the chance
tests. -/
theorem star_false {V S : Type} [Fintype V] [Fintype S] {p : Params V S} {St : ℕ → State V S} {u v : ℕ → V}
    {m N : ℕ} {b' b lam τ ε a n : ℝ} (h : Run p N St u v) (sh : Share p) (hn : n = Fintype.card V)
    (τ0 : 0 < τ) (hτ : 200 * τ ≤ a) (a1 : a ≤ 1) (ha : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * n)
    (Fm : Frame p.q (τ ^ 2 / 64) (ε + τ ^ 2 / 64) (ε * n ^ 2) (τ / 16) a N St u v)
    (name : ChanceTest.Name V m b') {x : V}
    (star : ∀ w ∈ name.1.1, (1 - τ / 4) * p.q ≤ numThreats (St N).toPos x w)
    (cut : ∀ k ≠ 0, ChanceTest.cls name.1.2 k ⊆ name.1.1 ∨ (Disjoint name.1.1 (ChanceTest.cls name.1.2 k) ∧
      (ChanceTest.cls name.1.2 k ⊆ nbr (St N).free x ∨ Disjoint (ChanceTest.cls name.1.2 k) (nbr (St N).free x))))
    (rest : ((ChanceTest.cls name.1.2 0).card : ℝ) ≤ lam * n)
    (pay : ∀ star, (1 - τ ^ 2 / 64) * ∑ t ∈ range N, (cl p.q St u v t : ℝ) * ChanceTest.used p.q (τ / 16)
      (fun t => (St t).toPos) (edge u v) t (name, star) (ChanceTest.pair (edge u v) t) - ε * n ^ 2 ≤
        ∑ t ∈ range N, ∑ f ∈ claims St u v t,
          ChanceTest.used p.q (τ / 16) (fun t => (St t).toPos) (edge u v) (t + 1) (name, star) f)
    (hb' : 0 < b') (hb : 0 < b) (ε0 : 0 ≤ ε) (εη : ε ≤ τ ^ 2 / 64) (q0 : 0 < p.q) (n0 : 0 < n) (hl : 0 < lam)
    (hl' : lam ≤ τ ^ 2 / 768) (hW : lam * n ≤ (name.1.1.card : ℝ)) (hW' : (name.1.1.card : ℝ) ≤ 2 * lam * n)
    (low : b * n ≤ (p.q : ℝ) ^ 2) (high : (p.q : ℝ) ^ 2 ≤ 4 * n)
    (he : ε ≤ 1 / 8 * (τ / 16) * (τ / 16) * b * lam / 12)
    (he' : ε * (m / (τ / (16 * (m + 1))) + 4 / (τ / 16 * (τ / 16))) ≤ lam / 2)
    (qL : 6 * ChanceTest.slope b' 4 (τ / 16) / (lam * (1 / 8 * (τ / 16) * (τ / 16) * b)) ≤ p.q)
    (tn : (N : ℝ) * p.q ≤ n ^ 2) (mesh : (p.q : ℝ) ≤ τ * (b' * n))
    (two : ∀ star, ((ChanceTest.offAll p.q (τ / 16) (fun t => (St t).toPos) (edge u v) N (name, star)).card : ℝ) ≤
      1 / 8 * (τ / 16) * (τ / 16) * b / 12 * name.1.1.card * n)
    (symm : ((name.1.1.filter fun w => ¬ ∀ (l : ℕ) (z : Fin l → V) (t : Fin l → ℕ),
      ChanceTest.Leaves (fun t => (St t).toPos) (edge u v) N name.1.2 w z t →
        ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
          max 0 (ChanceTest.opn (fun t => (St t).toPos) name.1.2 (t i) (z i) (name.1.2 (z j)) -
            ChanceTest.opn (fun t => (St t).toPos) name.1.2 (t j) (z j) (name.1.2 (z i))) ≤
              τ / 16 * (p.q : ℝ) ^ 2).card : ℝ) ≤ 1 / 8 * name.1.1.card) : False := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have τ1 : τ ≤ 1 / 200 := by linarith
  have low2 : 2 * n ≤ (p.q : ℝ) ^ 2 := by
    have := mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (p.q : ℝ)); linarith
  have tt : τ ^ 2 ≤ τ / 200 := by nlinarith
  have few := few_bad (ζ := 1 / 8) (γ := τ / 16) h sh hn Fm.many Fm.deg_le name rfl pay hb' (by positivity)
    (by linarith) ε0 (by positivity) (by positivity) hb rfl (by positivity) q0 n0 hl hW low high he qL tn two
  have few' : ((name.1.1.filter fun w => τ / 16 * (p.q : ℝ) ^ 2 < asym St u v N (part name.1.2 name.1.1) w).card : ℝ) ≤
      1 / 8 * name.1.1.card := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun w hw => ?_)) symm
    obtain ⟨w1, w2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨w1, fun all => absurd (asym_le name.1.2 name.1.1 w all) (not_le.2 w2)⟩
  have mc : (Fintype.card (Main name.1.2 name.1.1) : ℝ) ≤ m := by exact_mod_cast main_card name.1.2 name.1.1
  have mk : (Fintype.card (Main name.1.2 name.1.1) : ℝ) * (τ / (16 * (m + 1))) ≤ τ / 16 := by
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    calc _ ≤ ((m : ℝ) + 1) * (τ / (16 * (m + 1))) := by gcongr; linarith
      _ = _ := by field_simp
  have Z1 : ((outside (part name.1.2 name.1.1)).card : ℝ) / (p.q : ℝ) ^ 2 ≤ 3 / 2 * lam := by
    rw [div_le_iff₀ (by positivity)]
    have e1 := (Nat.cast_le (α := ℝ)).2 (outside_card cut)
    push_cast at e1
    have e2 := mul_le_mul_of_nonneg_left low2 hl.le
    linarith
  have Z2 : 2 * (((outside (part name.1.2 name.1.1)).card : ℝ) / (p.q : ℝ) ^ 2) / (τ / 16) ≤ τ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set Z := ((outside (part name.1.2 name.1.1)).card : ℝ) / (p.q : ℝ) ^ 2
  refine no_star (W := name.1.1) (B := part name.1.2 name.1.1) (β := τ / 16) (σ := τ / 16) (ν := τ / 16) (κ₁ := τ / 16)
    (κ₂ := τ / (16 * (m + 1))) (r₀ := τ / 4) (θ' := τ / 4) (τ := τ) h Fm q0 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by linarith) (by positivity) (by linarith) (by linarith)
    (by rw [← hn]; exact ha) τ0.le hτ star (main_classes cut) few few' ?_ rfl ?_ ?_ (by linarith) (by linarith)
    fun k => ?_
  · exact few_enough mc ε0 n0 (by positivity) (by positivity) (by positivity) q0' low2 he' hl hW
  · change τ / 4 + τ / 4 + (2 * Z / (τ / 16) + τ / 16) ≤ τ
    linarith
  · change τ ^ 2 / 64 + _ * (τ / (16 * (m + 1))) + (2 * (τ / 16) + (2 * Z / (τ / 16) + τ / 16) + τ / 16 + τ / 16 +
      Z + τ / 16) ≤ τ
    linarith
  · refine mesh.trans (mul_le_mul_of_nonneg_left ?_ τ0.le)
    rw [hn]
    exact (name.2 k.1 k.2.1).resolve_left k.2.2.1.ne_empty

/-- The graphs that the cut must serve: Maker's levels up to `N`, and the free graphs at the grid times. -/
noncomputable def graphs {V : Type} [Fintype V] (P : ℕ → Pos V) (e : ℕ → V × V) (q N g K₁ : ℕ) (ν : ℝ) (i : ℕ) :
    V → Finset V :=
  if i < K₁ then ChanceTest.lev ν q e N i else ChanceTest.fr (P (min ((i - K₁) * g) N)).free

lemma sparse_error {V : Type} [Fintype V] {G : V → Finset V} {d x x' : ℝ} (sp : Chance.Sparse G d x) (d0 : 0 ≤ d)
    (h : x ≤ x') : Chance.Sparse G d x' := fun S C => (sp S C).trans (mul_le_mul_of_nonneg_left (by linarith) d0)

/-- The graphs that the cut must serve have no dense spots, if Maker's graph has none. -/
lemma graphs_sparse {V : Type} [Fintype V] (P : ℕ → Pos V) (e : ℕ → V × V) (q N g K₁ : ℕ) (ν : ℝ) {d x : ℝ}
    (d0 : 0 < d) (x0 : 0 ≤ x) (sp : Chance.Sparse (ChanceTest.nbrs (ChanceTest.hist e N)) d x) (i : ℕ) :
    0 < (if i < K₁ then d else 1) ∧ Chance.Sparse (graphs P e q N g K₁ ν i) (if i < K₁ then d else 1) x := by
  unfold graphs
  split_ifs
  · exact ⟨d0, ChanceTest.sparse_sub (fun z => ChanceTest.first_sub _ _ z) sp⟩
  · refine ⟨one_pos, fun S C => ?_⟩
    unfold Chance.edges
    push_cast
    refine (sum_le_sum fun z _ => (Nat.cast_le.2 (card_le_card inter_subset_right) : _ ≤ (C.card : ℝ))).trans ?_
    rw [sum_const, nsmul_eq_mul, one_mul]
    linarith

set_option maxHeartbeats 1000000 in
-- one long list of constants
/-- **Theorem C, for `q² ≈ b n`,** given the regular partition. -/
theorem wins_window (reg : RegularPartition) {b : ℝ} (hb : 2 < b) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n →
    b * n ≤ (q : ℝ) ^ 2 → (q : ℝ) ^ 2 ≤ 4 * n → BreakerWins n q := by
  have b0 : 0 < b := by linarith
  -- the constants, in the order of section 1
  set a₀ := 1 - 2 / b with ha₀
  have a00 : 0 < a₀ := by rw [ha₀, sub_pos, div_lt_one b0]; exact hb
  have a01 : a₀ ≤ 1 := by rw [ha₀]; linarith [show 0 < 2 / b by positivity]
  set τ := a₀ / 200 with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 / 200 := by rw [hτ]; linarith
  have tt : τ ^ 2 ≤ τ / 200 := by nlinarith
  obtain ⟨l, l0, link⟩ := game_link (b₂ := 4) (θ' := τ / 4) (η := τ ^ 2 / 64) (c₀ := τ / 16) b0 (by positivity)
    (by linarith) (by positivity) (by linarith) (by positivity) (by linarith)
  set lam := min l (τ ^ 2 / 768) with hlam
  have hl : 0 < lam := lt_min l0 (by positivity)
  have hl' : lam ≤ τ ^ 2 / 768 := min_le_right _ _
  have hl1 : lam ≤ 1 := by linarith
  have D0 : 0 < 2 / (τ / 16) := by positivity
  have D4 : 4 ≤ 2 / (τ / 16) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨ν₁, R, δ₁, ν₁0, δ₁0, δ₁1, H₁⟩ := ChanceTest.leaves_symmetric.{0} (D := 2 / (τ / 16)) (b₀ := b) (b₂ := 4)
    (L := 1) (lam := lam) (κ := τ / 16) (ζ := 1 / 8) D0 b0 (by norm_num) one_pos hl (by positivity) (by norm_num)
  set T := 1 / 8 * (τ / 16) * (τ / 16) * b with hT
  have T0 : 0 < T := by positivity
  obtain ⟨δ₂, δ₂0, δ₂1, H₂⟩ := ChanceTest.lemma_two.{0} (D := 2 / (τ / 16)) (b₀ := b) (lam := lam) (ν := τ / 16)
    (ε₂ := T / 12) D0 b0 hl hl1 (by positivity) (by linarith) (by positivity)
  set δ := min lam (min δ₁ δ₂) with hδ
  have δ0 : 0 < δ := lt_min hl (lt_min δ₁0 δ₂0)
  have δl : δ ≤ lam := min_le_left _ _
  have δ1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have δ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  set K₁ := ⌊4 / (τ / 16)⌋₊ + 1 with hK₁
  obtain ⟨m, b', ε₃, b'0, ε₃0, n₁, H₃⟩ := reg (K₁ + (R + 1)) δ δ0
  obtain ⟨ε₁, ε₁0, n₂, H₁⟩ := H₁ m
  obtain ⟨ε₂, ε₂0, n₃, H₂⟩ := H₂ m b' b'0
  set y := (m : ℝ) / (τ / (16 * (m + 1))) + 4 / (τ / 16 * (τ / 16)) with hy
  have y0 : 0 < y := by positivity
  set ε := min (min ε₁ (min ε₂ (ε₃ / 2))) (min (τ ^ 2 / 64) (min (T * lam / 12) (lam / 2 / y))) with hε
  have ε0 : 0 < ε := lt_min (lt_min ε₁0 (lt_min ε₂0 (by positivity))) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have e1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : ε ≤ ε₃ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e3 : ε ≤ τ ^ 2 / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ T * lam / 12 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ε * y ≤ lam / 2 :=
    (le_div_iff₀ y0).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have L0 : 0 ≤ ChanceTest.slope b' 4 (τ / 16) := by unfold ChanceTest.slope; positivity
  obtain ⟨n₄, link⟩ := link ε0 (Real.log_pos (show (1 : ℝ) < 4 * m + 4 by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith)) L0
  obtain ⟨n₅, H₅⟩ := ChanceTest.q_large b0 (max (6 * ChanceTest.slope b' 4 (τ / 16) / (lam * T)) (2 / a₀))
  refine ⟨max (max (max n₁ n₂) (max n₃ n₄)) (max (max n₅ 4) (max ⌈1 / lam⌉₊ ⌈4 / (τ * b') ^ 2⌉₊)), ?_⟩
  intro n q hn low high
  have n1 : n₁ ≤ n := le_trans (by simp) hn
  have n2 : n₂ ≤ n := le_trans (by simp) hn
  have n3 : n₃ ≤ n := le_trans (by simp) hn
  have n4 : n₄ ≤ n := le_trans (by simp) hn
  have n5 : n₅ ≤ n := le_trans (by simp) hn
  have n6 : 4 ≤ n := le_trans (by simp) hn
  have n7 : 1 / lam ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (by simp) hn))
  have n8 : 4 / (τ * b') ^ 2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (by simp) hn))
  have cn : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have qb := H₅ n q n5 low
  have qL := (le_max_left _ _).trans qb
  have qa := (le_max_right _ _).trans qb
  have q0' : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) qa
  have q0 : 0 < q := by exact_mod_cast q0'
  have low2 : 2 * (n : ℝ) ≤ (q : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right hb.le n0.le).trans low
  set a := 1 - 2 * (n : ℝ) / (q : ℝ) ^ 2 with ha'
  have aa : a₀ ≤ a := by
    rw [ha₀, ha']
    have : 2 * (n : ℝ) / (q : ℝ) ^ 2 ≤ 2 / b := by
      rw [div_le_div_iff₀ (by positivity) b0]; linarith
    linarith
  have a1 : a ≤ 1 := by rw [ha']; linarith [show 0 < 2 * (n : ℝ) / (q : ℝ) ^ 2 by positivity]
  have ha : a * (q : ℝ) ^ 2 = (q : ℝ) ^ 2 - 2 * n := by rw [ha']; field_simp
  set p := theRule m b' (τ / 16) (τ ^ 2 / 64) ε (Real.log (4 * m + 4)) (ChanceTest.slope b' 4 (τ / 16)) n q with hp
  obtain ⟨ob, win⟩ := link n q n4 low high _ _ (chance_family (m := m) (by omega) b'0 (by positivity) q0 high) p rfl
  refine ⟨rule p, ob, fun h legal => ?_⟩
  by_contra tri
  obtain ⟨h', -, star, St, u, v, Fo, many, Co⟩ := win h legal tri
  have sh : Share p := ⟨by change 0 ≤ τ ^ 2 / 64 / 2; positivity, by change τ ^ 2 / 64 / 2 ≤ 1; linarith⟩
  have run := Fo.run
  have pos := Fo.pos sh le_rfl
  rw [Nat.sub_self, List.drop_zero] at pos
  rw [← pos] at star
  set N := h'.length with hN
  obtain ⟨x, hx⟩ := star
  -- `λ n` of the dangerous partners
  have ln1 : 1 ≤ lam * n := by rw [div_le_iff₀ hl] at n7; linarith
  obtain ⟨W, hWs, hWc⟩ := exists_subset_card_eq (Nat.ceil_le.2
    ((mul_le_mul_of_nonneg_right (min_le_left l (τ ^ 2 / 768)) n0.le).trans hx))
  have W1 : lam * n ≤ (W.card : ℝ) := by rw [hWc]; exact Nat.le_ceil _
  have W2 : (W.card : ℝ) ≤ 2 * lam * n := by
    rw [hWc]; have := Nat.ceil_lt_add_one (show 0 ≤ lam * n by positivity); linarith
  have Wne : W.Nonempty := card_pos.1 (by exact_mod_cast (show (0 : ℝ) < W.card by linarith))
  have step1 : a₀ / 2 ≤ a - 2 * ε - 4 * (τ ^ 2 / 64) := by linarith
  have Fm := frame (p := p) (q := q) rfl run Co many (by positivity) q0 (by positivity) (by linarith) ha rfl
    (by linarith) (by linarith) (by
      set r := a - 2 * ε - 4 * (τ ^ 2 / 64)
      have r1 : r ≤ 1 := by change a - 2 * ε - 4 * (τ ^ 2 / 64) ≤ 1; linarith [sq_nonneg τ]
      have r2 : r ≤ √r := by
        have h1 : 0 ≤ r := by linarith
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      have r3 : a₀ / 2 * q ≤ √r * q := mul_le_mul_of_nonneg_right (step1.trans r2) q0'.le
      rw [div_le_iff₀ a00] at qa
      linarith)
  -- the number of turns
  have turns : N * (q + 1) < n ^ 2 := by
    obtain ⟨w, hw⟩ := Wne
    have h1 := pairs_pos (mem_filter.1 (hWs hw)).2.1
    have h2 := run.pairs_eq sh le_rfl
    have h3 := Run.pairs_top (V := Fin n)
    rw [Fintype.card_fin] at h3
    change pairs (St N).free = _ - N * (q + 1) at h2
    change 0 < pairs (St N).free at h1
    omega
  have tn : (N : ℝ) * q ≤ (n : ℝ) ^ 2 := by
    have : N * q ≤ n ^ 2 := le_trans (Nat.mul_le_mul_left _ (by omega)) turns.le
    exact_mod_cast this
  have N3 : (N : ℝ) ≤ 1 * (q : ℝ) ^ 3 := by
    have h1 : (n : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2) ^ 2 := by gcongr; linarith
    have h2 : (N : ℝ) * q ≤ 1 * (q : ℝ) ^ 3 * q := by linarith
    exact le_of_mul_le_mul_right h2 q0'
  -- the cut
  set P := fun t => (St t).toPos with hP
  set F := nbr (St N).free x with hF
  have pl := plays run sh
  have sparse := sparse_eq (ε := ε) run sh (by rw [cn]; exact Fm)
  have sp3 := fun i => graphs_sparse P (edge u v) q N (ChanceTest.gap ν₁ q) K₁ (τ / 16) (x := ε₃ * (n : ℝ) ^ 2)
    (by positivity) (by positivity) (sparse_error (d := 2 / (τ / 16) / q) sparse (by positivity) (by
      have h1 : 2 * ε * (n : ℝ) ^ 2 ≤ ε₃ * (n : ℝ) ^ 2 := by gcongr; linarith
      rwa [cn])) i
  obtain ⟨cut, c1, c2, c3, c4⟩ := H₃ n n1 (fun i => graphs P (edge u v) q N (ChanceTest.gap ν₁ q) K₁ (τ / 16) i)
    (fun i => if (i : ℕ) < K₁ then 2 / (τ / 16) / q else 1) (fun i => ⟨(sp3 i).1, by convert (sp3 i).2⟩) W F
  set name : ChanceTest.Name (Fin n) m b' := ⟨(W, cut), fun k hk => by rw [cn]; exact c1 k hk⟩ with hname
  have lam' : lam * (Fintype.card (Fin n) : ℝ) ≤ W.card := by rw [cn]; exact W1
  have two : ∀ star, ((ChanceTest.offAll q (τ / 16) P (edge u v) N (name, star)).card : ℝ) ≤
      T / 12 * W.card * (Fintype.card (Fin n) : ℝ) := by
    refine H₂ (Fin n) P (edge u v) q N ε name (by rw [Fintype.card_fin]; exact n3) q0 (by rw [cn]; exact low) ε0.le e2
      pl ⟨fun i hi => ?_, ?_, sparse⟩ lam'
    · have hi' : i < K₁ := mem_range.1 hi
      have := c4 ⟨i, by omega⟩
      simp only [graphs, hi', ite_true] at this
      refine this.mono δ2 ?_ ?_
      · exact (mul_le_mul_of_nonneg_right δ2 (by positivity)).trans (le_of_eq (by ring))
      · rw [cn]; gcongr
    · refine (c3.trans (mul_le_mul_of_nonneg_right δ2 n0.le)).trans (le_of_eq ?_)
      exact congrArg (δ₂ * ·) cn.symm
  have symm := H₁ (Fin n) P (edge u v) q N ε cut W (by rw [Fintype.card_fin]; exact n2) (by rw [cn]; exact low)
    (by rw [cn]; exact high) N3 ε0.le e1 pl (fun ρ hρ => by
      have := c4 ⟨K₁ + ρ, by omega⟩
      have k1 : ¬ K₁ + ρ < K₁ := by omega
      simp only [graphs, k1, ite_false, Nat.add_sub_cancel_left] at this
      exact this.mono δ1 (by linarith) (by rw [cn]; gcongr)) sparse lam'
  rw [cn] at two
  have mesh : (q : ℝ) ≤ τ * (b' * n) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at n8
    calc (q : ℝ) ^ 2 ≤ 4 * n := high
      _ ≤ n * (τ * b') ^ 2 * n := by gcongr
      _ = _ := by ring
  exact star_false (lam := lam) (b := b) (ε := ε) (a := a) (n := n) run sh cn.symm τ0 (by linarith) a1 ha Fm name
    (fun w hw => (mem_filter.1 (hWs hw)).2.2) c2 (c3.trans (by gcongr)) (fun star => chance_pays run Co (name, star))
    b'0 b0 ε0.le e3 q0 n0 hl hl' W1 W2 low high e4 e5 qL tn mesh two symm

/-- **Theorem C, given the regular partition** (proved in `StarDone.lean`). For every `β > 2` and `n` large, Breaker wins
the triangle game on `n` vertices with every bias `q` such that `q² ≥ β n`. -/
theorem breaker_wins (reg : RegularPartition) {β : ℝ} (hβ : 2 < β) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n →
    β * n ≤ (q : ℝ) ^ 2 → BreakerWins n q := by
  set b := min β 3 with hb
  have b2 : 2 < b := lt_min hβ (by norm_num)
  obtain ⟨n₀, H⟩ := wins_window reg b2
  refine ⟨max n₀ 16, fun n q hn low => ?_⟩
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have low' : b * n ≤ (q : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left β 3) (Nat.cast_nonneg n)).trans low
  have h0 : 0 ≤ b * n := by positivity
  have s0 := Real.sqrt_nonneg (b * n)
  have s1 := Real.sq_sqrt h0
  have c1 := Nat.le_ceil √(b * n)
  have c2 := (Nat.ceil_lt_add_one s0).le
  refine wins_mono (q := ⌈√(b * n)⌉₊) (Nat.ceil_le.2 (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, low'⟩))
    (H n _ ((le_max_left _ _).trans hn) ?_ ?_)
  · calc b * n = √(b * n) ^ 2 := s1.symm
      _ ≤ _ := by gcongr
  · have h3 : b * n ≤ 3 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
    have h4 : √(b * n) ≤ (n - 1) / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h5 : (⌈√(b * n)⌉₊ : ℝ) ^ 2 ≤ (√(b * n) + 1) ^ 2 := by gcongr
    linarith

end StarGame
