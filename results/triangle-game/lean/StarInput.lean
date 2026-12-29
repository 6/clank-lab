import StarFacts
import Assembly

/-!
# A good partner `w` gives the input of section 6
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg mem_threats Ends)
open StarTwins (rect starAt nbr mem_nbr)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S κ : Type} [Fintype V] [Fintype S] [Fintype κ] {p : Params V S} {N : ℕ} {St : ℕ → State V S}
  {u v : ℕ → V} {B : κ → Finset V} {inC : κ → Bool} {W F : Finset V} {w : V}

variable {η ε₁ B₀ c₀ a κ₁ κ₂ ν β σ stop Sq : ℝ}

lemma nbr_card (P : Pos V) (y : V) : (nbr P.maker y).card = deg P y := by
  unfold deg; congr 1

/-- `w` has at most `q` joins. -/
lemma joins_card (h : Run p N St u v) (Fm : Frame p.q η ε₁ B₀ c₀ a N St u v) (w : V) :
    ((joins u v N w).card : ℝ) ≤ p.q := by
  have h1 := count_leaves h w univ le_rfl
  rw [inter_univ, nbr_card, filter_true_of_mem fun _ _ => mem_univ _] at h1
  rw [← h1]
  exact_mod_cast Fm.deg_le N le_rfl w

lemma seen_eq (w : V) (t : ℕ) : seen St u v w t = nbr (St t).maker w ∩ Fr St t (leaf u v w t) := by
  ext y; unfold seen Fr; rw [mem_threats, mem_inter, mem_nbr, mem_nbr]

lemma news_eq (w : V) (t : ℕ) : news St u v w t = nbr (St t).maker (leaf u v w t) ∩ Fr St t w := by
  ext y; unfold news Fr; rw [mem_threats, mem_inter, mem_nbr, mem_nbr]

/-- The excess of `N(z) ∩ F(w)` over chance, from the shares. -/
lemma above_eq (t : ℕ) (w z : V) : above St B t w z =
    ∑ k, max ((((nbr (St t).maker z ∩ Fr St t w) ∩ B k).card : ℝ) -
      (nbr (St t).maker z ∩ B k).card * Symmetry.share (Fr St) B t w k) 0 := by
  unfold above Chance.exc Chance.exc1 Symmetry.share
  refine sum_congr rfl fun k _ => ?_
  rw [max_comm, inter_comm (B k) (Fr St t w), inter_assoc]

/-- The mass of the classes in `F` and in `C`. -/
lemma mass_F (C : Classes B inC W F) : ∑ k, (if inC k then 0 else ((B k).card : ℝ)) ≤ F.card := by
  refine le_trans (sum_le_sum fun k _ => ?_) (card_cut_le C F)
  cases hk : inC k
  · rw [inter_eq_right.2 (C.inF k hk)]; simp
  · simp

lemma mass_C (C : Classes B inC W F) :
    ∑ k, (if inC k then ((B k).card : ℝ) else 0) ≤ (Fintype.card V : ℝ) - F.card := by
  have h1 : ((univ \ F).card : ℝ) = (Fintype.card V : ℝ) - F.card := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Nat.cast_sub (card_le_univ F)]
  rw [← h1]
  refine le_trans (sum_le_sum fun k _ => ?_) (card_cut_le C (univ \ F))
  cases hk : inC k
  · simp
  · rw [inter_eq_right.2 fun y hy => mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (C.offF k hk) hy⟩]; simp

section run
variable (h : Run p N St u v) (Fm : Frame p.q η ε₁ B₀ c₀ a N St u v) (C : Classes B inC W F) (q0 : 0 < p.q)
  (hc : 0 < c₀) (G : Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w)
include h C q0

/-- The inner leaves in the classes. -/
theorem inner_kept (G : Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w) :
    Sq - (stop + (2 * ((outside B).card / (p.q : ℝ) ^ 2) / c₀ + κ₁)) ≤
      ∑ i : kept u v N B w, if (!inC (classOf i)) = true then 1 / (p.q : ℝ) else 0 := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  set I := univ.filter fun i : kept u v N B w => (!inC (classOf i)) = true with hI
  have h1 : (nbr (St N).maker w ∩ F).card ≤ I.card + (nbr (St N).maker w ∩ outside B).card := by
    rw [count_leaves h w F le_rfl, count_leaves h w (outside B) le_rfl,
      ← card_map ⟨Subtype.val, Subtype.val_injective⟩ (s := I)]
    refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
    obtain ⟨t1, t2⟩ := mem_filter.1 ht
    by_cases e : ∃ k, leaf u v w t ∈ B k
    · refine mem_union_left _ (mem_map.2 ⟨⟨t, mem_filter.2 ⟨t1, e⟩⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩)
      cases hk : inC (classOf (⟨t, mem_filter.2 ⟨t1, e⟩⟩ : kept u v N B w))
      · rfl
      · exact absurd t2 (disjoint_left.1 (C.offF _ hk) (classOf_mem ⟨t, mem_filter.2 ⟨t1, e⟩⟩))
    · push Not at e
      exact mem_union_right _ (mem_filter.2 ⟨t1, mem_filter.2 ⟨mem_univ _, e⟩⟩)
  have h1 := (Nat.cast_le (α := ℝ)).2 h1
  push_cast at h1
  have h2 := not_lt.1 G.crowd_out
  have h3 := G.inner
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ q0']
  have h4 : (Sq - (stop + (2 * ((outside B).card / (p.q : ℝ) ^ 2) / c₀ + κ₁))) * p.q =
      (Sq - stop) * p.q - (2 * (outside B).card / (c₀ * p.q) + κ₁ * p.q) := by field_simp; ring
  rw [h4]
  linarith

/-- **`x` of one leaf:** what the earlier leaves see, the chance error, and the leaves outside the classes. -/
theorem x_le (G : Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w) (i : kept u v N B w)
    (good : i.1 ∉ badJoins St u v N B p.q ν w) : ((seen St u v w i).card : ℝ) ≤
      ∑ j : kept u v N B w, (if j.1 < i.1 then Symmetry.share (Fr St) B i (leaf u v w i) (classOf j) else 0) +
        2 * ν * p.q + (2 * (outside B).card / (c₀ * p.q) + κ₁ * p.q) := by
  have _ := q0
  have iN := (kept_lt i).le
  have e1 := card_cut C (seen St u v w i)
  have e2 : above St B i (leaf u v w i) w ≤ 2 * ν * p.q := by
    by_contra hcon
    exact good (mem_filter.2 ⟨i.2, .inr (not_le.1 hcon)⟩)
  rw [above_eq, ← seen_eq] at e2
  have e3 : ((seen St u v w i ∩ outside B).card : ℝ) ≤ 2 * (outside B).card / (c₀ * p.q) + κ₁ * p.q := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) (not_lt.1 G.crowd_out)
    obtain ⟨y1, y2⟩ := mem_inter.1 hy
    rw [seen_eq] at y1
    have y3 : y ∈ nbr (St i.1).maker w ∩ {y} := mem_inter.2 ⟨(mem_inter.1 y1).1, mem_singleton_self y⟩
    have y4 := card_pos.2 ⟨y, y3⟩
    rw [count_leaves h w _ iN] at y4
    obtain ⟨j, hj⟩ := card_pos.1 y4
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    have y5 : 0 < ((joins u v N w).filter fun j => leaf u v w j ∈ ({y} : Finset V)).card :=
      card_pos.2 ⟨j, mem_filter.2 ⟨mem_joins.2 ⟨(mem_joins.1 j1).1.trans_le iN, (mem_joins.1 j1).2⟩, j2⟩⟩
    rw [← count_leaves h w _ le_rfl] at y5
    obtain ⟨y', hy'⟩ := card_pos.1 y5
    obtain ⟨a1, a2⟩ := mem_inter.1 hy'
    rw [mem_singleton.1 a2] at a1
    exact mem_inter.2 ⟨a1, y2⟩
  have e4 : ∑ k, ((seen St u v w i ∩ B k).card : ℝ) ≤
      ∑ k, ((nbr (St i.1).maker w ∩ B k).card : ℝ) * Symmetry.share (Fr St) B i (leaf u v w i) k + 2 * ν * p.q := by
    refine le_trans ?_ (add_le_add_right e2 _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := le_max_left (((seen St u v w i ∩ B k).card : ℝ) - (nbr (St i.1).maker w ∩ B k).card *
        Symmetry.share (Fr St) B i (leaf u v w i) k) 0
      linarith
  rw [sum_before C (fun k => Symmetry.share (Fr St) B i (leaf u v w i) k) iN]
  simp_rw [← fun k => count_leaves h w (B k) iN]
  linarith

include Fm hc in
/-- **(L5), integrated.** -/
theorem sym_le (κ0 : 0 ≤ κ₁) (ν0 : 0 ≤ ν)
    (G : Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w) :
    ∑ i : kept u v N B w, 1 / (p.q : ℝ) * max ((seen St u v w i).card / (p.q : ℝ) - ∑ j with j < i, 1 / (p.q : ℝ) *
      min (Symmetry.share (Fr St) B i (leaf u v w i) (classOf j))
        (Symmetry.share (Fr St) B j (leaf u v w j) (classOf i))) 0 ≤
      (errors (Fintype.card κ) η ε₁ c₀ κ₁ κ₂ ν β σ stop
        ((outside B).card / (p.q : ℝ) ^ 2)).sym := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have sg := (div_le_iff₀ (show (0 : ℝ) < (p.q : ℝ) ^ 2 by positivity)).2 G.sym
  unfold asym at sg
  set q : ℝ := (p.q : ℝ) with hq
  set Z := (outside B).card / q ^ 2 with hZ
  set sh := fun (i j : kept u v N B w) => Symmetry.share (Fr St) B i (leaf u v w i) (classOf j) with hsh
  have Z0 : 0 ≤ Z := by positivity
  have out0 : 0 ≤ 2 * Z / c₀ + κ₁ := by positivity
  have one : ∀ i : kept u v N B w, max ((seen St u v w i).card / q - ∑ j with j < i, 1 / q *
      min (sh i j) (sh j i)) 0 ≤ (2 * ν + (2 * Z / c₀ + κ₁)) +
        (if i.1 ∈ badJoins St u v N B p.q ν w then 1 else 0) +
          1 / q * ∑ j, (if j ≤ i then max 0 (sh i j - sh j i) else 0) := by
    intro i
    have t0 : 0 ≤ 1 / q * ∑ j, (if j ≤ i then max 0 (sh i j - sh j i) else 0) :=
      mul_nonneg (by positivity) (sum_nonneg fun j _ => by split_ifs; exacts [le_max_left _ _, le_rfl])
    have m0 : 0 ≤ ∑ j with j < i, 1 / q * min (sh i j) (sh j i) := sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (le_min (Symmetry.share_nonneg _ _ _) (Symmetry.share_nonneg _ _ _))
    split_ifs with hb
    · refine max_le ?_ (by linarith)
      have : ((seen St u v w i).card : ℝ) / q ≤ 1 := by
        rw [div_le_one q0']
        have := claims_eq h (kept_joins i)
        exact Nat.cast_le.2 (by omega : (seen St u v w i).card ≤ p.q)
      linarith
    · refine max_le ?_ (by linarith)
      have x1 := x_le h C q0 G i hb
      have x2 : ∑ j : kept u v N B w, (if j.1 < i.1 then sh i j else 0) ≤
          ∑ j with j < i, min (sh i j) (sh j i) + ∑ j, (if j ≤ i then max 0 (sh i j - sh j i) else 0) := by
        rw [sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        by_cases lt : j < i
        · rw [ite_eq_left (show j.1 < i.1 from lt), ite_eq_left lt, ite_eq_left lt.le]
          rcases le_total (sh i j) (sh j i) with le | le
          · rw [min_eq_left le]; linarith [le_max_left 0 (sh i j - sh j i)]
          · rw [min_eq_right le]; linarith [le_max_right 0 (sh i j - sh j i)]
        · rw [ite_eq_right (show ¬ j.1 < i.1 from lt), ite_eq_right lt, zero_add]
          split_ifs; exacts [le_max_left _ _, le_rfl]
      have x3 := div_le_div_of_nonneg_right (x1.trans (add_le_add_left (add_le_add_left x2 _) _)) q0'.le
      have x4 : 2 * ((outside B).card : ℝ) / (c₀ * q) + κ₁ * q = (2 * Z / c₀ + κ₁) * q := by
        rw [hZ]; field_simp
      rw [x4, add_div, mul_div_cancel_right₀ _ q0'.ne', add_div, mul_div_cancel_right₀ _ q0'.ne', add_div] at x3
      rw [← mul_sum]
      have e1 := one_div_mul_eq_div q (∑ j with j < i, min (sh i j) (sh j i))
      have e2 := one_div_mul_eq_div q (∑ j, (if j ≤ i then max 0 (sh i j - sh j i) else 0))
      linarith
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (by positivity)).trans ?_
  simp only [mul_add, sum_add_distrib]
  have K : ((kept u v N B w).card : ℝ) ≤ q :=
    (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (joins_card h Fm w)
  have mass : ∑ _i : kept u v N B w, 1 / q ≤ 1 := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]; exact (div_le_one q0').2 K
  have s1 : ∀ c : ℝ, 0 ≤ c → ∑ _i : kept u v N B w, 1 / q * c ≤ c := fun c c0 => by
    rw [← sum_mul]; exact mul_le_of_le_one_left c0 mass
  have s2 : ∑ i : kept u v N B w, 1 / q * (if i.1 ∈ badJoins St u v N B p.q ν w then 1 else 0) ≤ β := by
    rw [← mul_sum, sum_coe_sort (kept u v N B w) fun t => if t ∈ badJoins St u v N B p.q ν w then (1 : ℝ) else 0,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div, div_le_iff₀ q0']
    refine le_trans (Nat.cast_le.2 (card_le_card fun t ht => (mem_filter.1 ht).2)) G.few
  have s3 : ∑ i : kept u v N B w, 1 / q * (1 / q * ∑ j, (if j ≤ i then max 0 (sh i j - sh j i) else 0)) =
      (∑ j : kept u v N B w, ∑ i : kept u v N B w, (if j ≤ i then max 0 (sh i j - sh j i) else 0)) / q ^ 2 := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [s3]
  have a1 := s1 (2 * ν) (by linarith)
  have a2 := s1 (2 * Z / c₀) (by positivity)
  have a3 := s1 κ₁ κ0
  change _ ≤ 2 * ν + (2 * Z / c₀ + κ₁) + β + _
  linarith

set_option maxHeartbeats 1000000 in
-- one long list of fields
include Fm hc in
/-- **The input of section 6, field by field.** Here `S²q² = 2|F| + a q²` and `a q² = q² - 2n`. -/
theorem facts (κ0 : 0 ≤ κ₁) (κ₂0 : 0 ≤ κ₂) (ν0 : 0 ≤ ν) (hη : η ≤ 1) (ha : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * Fintype.card V) (S0 : 0 ≤ Sq)
    (hS : Sq ^ 2 * (p.q : ℝ) ^ 2 = 2 * F.card + a * (p.q : ℝ) ^ 2)
    (G : Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w) :
    Assembly.Facts (numbers p.q St u v N B inC ν Sq w) a (errors (Fintype.card κ) η ε₁ c₀ κ₁ κ₂ ν β σ
      stop ((outside B).card / (p.q : ℝ) ^ 2)) := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have eF : (Sq ^ 2 - a) / 2 = F.card / (p.q : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity)]; linarith
  have eC : (1 - Sq ^ 2) / 2 = ((Fintype.card V : ℝ) - F.card) / (p.q : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity)]; linarith
  have VF : ∑ k, (if inC k then 0 else ((B k).card : ℝ) / (p.q : ℝ) ^ 2) ≤ (Sq ^ 2 - a) / 2 := by
    rw [eF]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mass_F C) (sq_nonneg _))
    rw [sum_div]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have VC : ∑ k, (if inC k then ((B k).card : ℝ) / (p.q : ℝ) ^ 2 else 0) ≤ (1 - Sq ^ 2) / 2 := by
    rw [eC]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mass_C C) (sq_nonneg _))
    rw [sum_div]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have L2 := weighted (w := w) h C q0 G.rows κ₂0
  have sh0 : ∀ t y k, 0 ≤ Symmetry.share (Fr St) B t y k := fun t y k => Symmetry.share_nonneg t y k
  have sh1 : ∀ t y k, Symmetry.share (Fr St) B t y k ≤ 1 := fun t y k => Symmetry.share_le_one t y k
  have c0 : ∀ t, (0 : ℝ) ≤ cl p.q St u v t / p.q := fun t => by positivity
  have drop : ∀ o : κ → ℝ, (∀ k, 0 ≤ o k) → (0 : ℝ) ≤ ∑ i : kept u v N B w, 1 / (p.q : ℝ) *
      ∑ k, o k * (((news St u v w i ∩ B k).card : ℝ) / p.q) := fun o o0 => sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (o0 k) (by positivity))
  refine
    { q_pos := q0'
      card_le := ?_
      S_nonneg := S0
      S_le_one := ?_
      inner_ge := inner_kept h C q0 G
      e_symm := fun i j => min_comm _ _
      e_nonneg := fun i j => le_min (sh0 _ _ _) (sh0 _ _ _)
      e_le_one := fun i j => (min_le_left _ _).trans (sh1 _ _ _)
      x_nonneg := fun i => by change (0 : ℝ) ≤ _ / _; positivity
      c_nonneg := fun i => c0 i
      s_nonneg := fun i => ?_
      new_nonneg := fun i k => by change (0 : ℝ) ≤ _ / _; positivity
      rest_nonneg := fun i => by change (0 : ℝ) ≤ _ / _; positivity
      f_nonneg := fun i k => by change (0 : ℝ) ≤ _ / _; positivity
      u_nonneg := fun i k => sh0 _ _ _
      claims := fun i => ?_
      row_F := ?_
      row_C := ?_
      rest_le := ?_
      free_le := fun j => ?_
      chance := fun i hi => ?_
      bad_le := ?_
      sym := sym_le h Fm C q0 hc κ0 ν0 G
      leaf_F := fun j => ?_
      leaf_C := fun j => ?_
      V_pos := fun k => div_pos (by exact_mod_cast card_pos.2 (C.ne k)) (by positivity)
      V_C := VC
      V_F := VF
      degree := fun i => ?_
      u_le := fun i k => ?_ }
  · rw [Fintype.card_coe]
    exact (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (joins_card h Fm w)
  · change Sq ≤ 1
    have h1 : (F.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ F
    have h2 : 0 ≤ (1 - Sq ^ 2) / 2 := by rw [eC]; exact div_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  · change (0 : ℝ) ≤ 1 - _ / _
    have := (div_le_one q0').2 (Nat.cast_le.2 (Fm.deg_le i (kept_lt i).le (leaf u v w i)))
    linarith
  · change (cl p.q St u v i : ℝ) / p.q = 1 - (seen St u v w i).card / p.q -
      ∑ k, ((news St u v w i ∩ B k).card : ℝ) / p.q - (news St u v w i ∩ outside B).card / p.q
    have h1 := congrArg (Nat.cast (R := ℝ)) (claims_eq h (kept_joins i))
    push_cast at h1
    have h2 := card_cut C (news St u v w i)
    rw [← sum_div]
    field_simp
    linarith
  · have h1 := L2 (fun k => if inC k then 0 else 1) (fun k => by split_ifs <;> norm_num)
      (fun k => by split_ifs <;> norm_num)
    refine le_trans (le_of_eq ?_) (h1.trans (add_le_add_left (le_trans (le_of_eq ?_) VF) _))
    · congr 1
      · congr 1
        refine sum_congr rfl fun i _ => ?_
        change 1 / (p.q : ℝ) * (if (!inC (classOf i)) = true then _ else _) = _
        cases inC (classOf i) <;> simp [numbers]
      · refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun k _ => ?_)
        change (if inC k = true then _ else _) = _
        cases inC k <;> simp [numbers]
    · exact sum_congr rfl fun k _ => by split_ifs <;> simp
  · have h1 := L2 (fun k => if inC k then 1 else 0) (fun k => by split_ifs <;> norm_num)
      (fun k => by split_ifs <;> norm_num)
    refine le_trans (le_of_eq ?_) (h1.trans (add_le_add_left (le_trans (le_of_eq ?_) VC) _))
    · congr 1
      · congr 1
        refine sum_congr rfl fun i _ => ?_
        change 1 / (p.q : ℝ) * (if (!inC (classOf i)) = true then _ else _) = _
        cases inC (classOf i) <;> simp [numbers]
      · refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun k _ => ?_)
        change (if inC k = true then _ else _) = _
        cases inC k <;> simp [numbers]
    · exact sum_congr rfl fun k _ => by split_ifs <;> simp
  · change ∑ i : kept u v N B w, 1 / (p.q : ℝ) * (((news St u v w i ∩ outside B).card : ℝ) / p.q) ≤
      (outside B).card / (p.q : ℝ) ^ 2
    rw [sum_coe_sort (kept u v N B w) fun t => 1 / (p.q : ℝ) * (((news St u v w t ∩ outside B).card : ℝ) / p.q)]
    have h1 := news_le h w (outside B) le_rfl
    have h2 : ∑ t ∈ kept u v N B w, (news St u v w t ∩ outside B).card ≤ (outside B).card :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans (le_trans (Nat.le_add_left _ _) h1)
    have h2 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h2
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h2 (sq_nonneg _))
    rw [sum_div]; exact sum_congr rfl fun t _ => by field_simp
  · change ∑ k, _ * _ + ∑ k, _ * _ ≤ ((1 - (deg (St j).toPos (leaf u v w j) : ℝ) / p.q) ^ 2 - a) / 2 + ε₁
    have h1 := Fm.free_le j (kept_lt j).le (leaf u v w j)
    have h2 := card_cut_le C (Fr St j (leaf u v w j))
    have h3 := div_le_div_of_nonneg_right (h2.trans h1) (sq_nonneg (p.q : ℝ))
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [← share_mul C]
      split_ifs <;> ring
    · field_simp
  · have h1 : i.1 ∉ badJoins St u v N B p.q ν w := of_decide_eq_false hi
    have h2 : above St B i w (leaf u v w i) ≤ 2 * ν * p.q := by
      by_contra hcon
      exact h1 (mem_filter.2 ⟨i.2, .inl (not_le.1 hcon)⟩)
    rw [above_eq, ← news_eq] at h2
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ q0').2 h2)
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    change max ((_ : ℝ) / p.q - _ / p.q * _) 0 = _
    rw [← max_div_div_right q0'.le, zero_div, sub_div, div_mul_eq_mul_div]
    rfl
  · change ∑ i : kept u v N B w, (if decide (i.1 ∈ badJoins St u v N B p.q ν w) = true then 1 / (p.q : ℝ) else 0) ≤ β
    simp only [decide_eq_true_eq]
    rw [sum_coe_sort (kept u v N B w) fun t => if t ∈ badJoins St u v N B p.q ν w then 1 / (p.q : ℝ) else 0,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ q0']
    exact le_trans (Nat.cast_le.2 (card_le_card fun t ht => (mem_filter.1 ht).2)) G.few
  · set o : κ → ℝ := fun k => if inC k then 0 else Symmetry.share (Fr St) B j (leaf u v w j) k with ho
    have o0 : ∀ k, 0 ≤ o k := fun k => by rw [ho]; dsimp only; split_ifs; exacts [le_rfl, sh0 _ _ _]
    have h1 := L2 o o0 (fun k => by rw [ho]; dsimp only; split_ifs; exacts [zero_le_one, sh1 _ _ _])
    have h2 := drop o o0
    change _ ≤ ∑ k, o k * _ + _
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by
      change (0 : ℝ) ≤ 1 / p.q; positivity)) (sub_nonneg.2 hη)) ((le_add_of_nonneg_right h2).trans h1)
    change (if (!inC (classOf i)) = true then min _ _ * _ else 0) ≤ o (classOf i) * _
    cases hk : inC (classOf i)
    · rw [show o (classOf i) = Symmetry.share (Fr St) B j (leaf u v w j) (classOf i) by simp [ho, hk]]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (c0 i)
    · rw [show o (classOf i) = 0 by simp [ho, hk]]; simp
  · set o : κ → ℝ := fun k => if inC k then Symmetry.share (Fr St) B j (leaf u v w j) k else 0 with ho
    have o0 : ∀ k, 0 ≤ o k := fun k => by rw [ho]; dsimp only; split_ifs; exacts [sh0 _ _ _, le_rfl]
    have h1 := L2 o o0 (fun k => by rw [ho]; dsimp only; split_ifs; exacts [sh1 _ _ _, zero_le_one])
    have h2 := drop o o0
    change _ ≤ ∑ k, o k * _ + _
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by
      change (0 : ℝ) ≤ 1 / p.q; positivity)) (sub_nonneg.2 hη)) ((le_add_of_nonneg_right h2).trans h1)
    change (if (!inC (classOf i)) = true then 0 else min _ _ * _) ≤ o (classOf i) * _
    cases hk : inC (classOf i)
    · rw [show o (classOf i) = 0 by simp [ho, hk]]; simp
    · rw [show o (classOf i) = Symmetry.share (Fr St) B j (leaf u v w j) (classOf i) by simp [ho, hk]]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (c0 i)
  · change ∑ k, ((nbr (St i).maker (leaf u v w i) ∩ B k).card : ℝ) / p.q ≤ 1 - (1 - deg (St i).toPos (leaf u v w i) / p.q)
    rw [← sum_div, sub_sub_cancel, ← nbr_card]
    exact div_le_div_of_nonneg_right (card_cut_le C _) q0'.le
  · change (B k).card / (p.q : ℝ) ^ 2 * Symmetry.share (Fr St) B i w k ≤ (B k).card / (p.q : ℝ) ^ 2 -
      ∑ j with j < i, 1 / (p.q : ℝ) * (((news St u v w j ∩ B k).card : ℝ) / p.q)
    have h1 := (Nat.cast_le (α := ℝ)).2 (news_le h w (B k) (kept_lt i).le)
    push_cast at h1
    have h2 : ∑ j with j < i, 1 / (p.q : ℝ) * (((news St u v w j ∩ B k).card : ℝ) / p.q) ≤
        (∑ j ∈ joins u v i w, ((news St u v w j ∩ B k).card : ℝ)) / (p.q : ℝ) ^ 2 := by
      rw [sum_div]
      refine le_trans (le_of_eq (sum_map (univ.filter fun j => j < i) ⟨Subtype.val, Subtype.val_injective⟩
        (fun j => 1 / (p.q : ℝ) * (((news St u v w j ∩ B k).card : ℝ) / p.q))).symm) ?_
      refine (sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => by positivity).trans
        (sum_le_sum fun t _ => le_of_eq (by field_simp))
      obtain ⟨j, hj, rfl⟩ := mem_map.1 ht
      exact mem_joins.2 ⟨(mem_filter.1 hj).2, (mem_joins.1 (kept_joins j)).2⟩
    have h3 : (B k).card / (p.q : ℝ) ^ 2 * Symmetry.share (Fr St) B i w k = (Fr St i w ∩ B k).card / (p.q : ℝ) ^ 2 := by
      rw [← share_mul C]; ring
    have h4 := div_le_div_of_nonneg_right h1 (sq_nonneg (p.q : ℝ))
    rw [add_div] at h4
    rw [h3]
    unfold Fr
    linarith

end run

end StarGame
