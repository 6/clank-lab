import Griggs.Hall

/-!
# Remark 1 (Sharpness Among `G_01`-Blind Methods) and Section 1 Prior/Window Inequalities

Proves two supplementary results from first principles in pure Lean 4 core (`packages = []`,
zero external hypotheses, zero `sorry`, zero `native_decide`):
1. `rem_sharpness` (Remark 1): when `r_0 ∣ r_2` and `t (r_0 - t) ≥ r_1`, there is an NMP graph
   `G_23` (disjoint stars of size `r_2 / r_0`) such that for EVERY `L_1`-saturating matching
   `M : L_1 ↪ L_2`, there exists an NMP graph `G_01` for which `M` admits no nesting.
2. `sec1_prior_bounds` and `sec1_window_bounds` (Section 1 inequalities): prove the prior-work
   inequalities (`4 ≤ r_0`, `r_1 < r_0^2 - r_0`, `r_2 ≤ r_0 r_1`) and the post-Theorem 1 window
   inequalities (`1 ≤ k ≤ r_0 - 3`, `k r_0 < r_1 < r_2 < (k + 1) r_0`, `r_2 - r_1 ≥ k + 1`,
   `r_2 - r_1 ≤ r_0 - 2`) underlying the `O(r_0^5)` and `O(r_0^3)` profile counts.
-/

namespace Griggs

open Classical

/-! ## Part 1: Subset Selection Helpers on `Fin n` -/

/-- Any non-empty predicate `P` on `Fin n` attains a maximum of `f : Fin n → Nat`. -/
private theorem exists_argmax_pred {n : Nat} (f : Fin n → Nat) (P : Fin n → Prop)
    (hne : ∃ x, P x) : ∃ x₀, P x₀ ∧ ∀ x, P x → f x ≤ f x₀ := by
  induction n with
  | zero => rcases hne with ⟨x, _⟩; exact Fin.elim0 x
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let P' : Fin m → Prop := fun i => P i.castSucc
    by_cases hprev : ∃ i : Fin m, P' i
    · rcases ih (fun i => f i.castSucc) P' hprev with ⟨i₀, hi₀, hmax⟩
      by_cases hlast : P last
      · by_cases hcmp : f i₀.castSucc ≤ f last
        · refine ⟨last, hlast, fun x hx => ?_⟩
          by_cases heq : x.val = m
          · have : x = last := Fin.ext heq; rw [this]; exact Nat.le_refl _
          · exact Nat.le_trans (hmax ⟨x.val, by omega⟩ hx) hcmp
        · refine ⟨i₀.castSucc, hi₀, fun x hx => ?_⟩
          by_cases heq : x.val = m
          · have : x = last := Fin.ext heq; rw [this]; omega
          · exact hmax ⟨x.val, by omega⟩ hx
      · refine ⟨i₀.castSucc, hi₀, fun x hx => ?_⟩
        by_cases heq : x.val = m
        · have : x = last := Fin.ext heq; rw [this] at hx; exact False.elim (hlast hx)
        · exact hmax ⟨x.val, by omega⟩ hx
    · rcases hne with ⟨x, hx⟩
      have hxm : x = last := by
        apply Fin.ext; dsimp [last]; apply Classical.byContradiction; intro hne_m
        exact hprev ⟨⟨x.val, by omega⟩, hx⟩
      rw [hxm] at hx
      refine ⟨last, hx, fun y hy => ?_⟩
      have hym : y = last := by
        apply Fin.ext; dsimp [last]; apply Classical.byContradiction; intro hne_m
        exact hprev ⟨⟨y.val, by omega⟩, hy⟩
      rw [hym]; exact Nat.le_refl _

/-- For any `f : Fin n → Nat` and `m ≤ n`, there exists an `m`-subset `J` of top values of `f`. -/
private theorem exists_top_subset {n : Nat} (f : Fin n → Nat) (m : Nat) (hm : m ≤ n) :
    ∃ J : Fin n → Prop, cardPred n J = m ∧ ∀ y y', J y → ¬ J y' → f y' ≤ f y := by
  induction m with
  | zero =>
    exact ⟨fun _ => False, cardPred_false n, fun _ _ h => False.elim h⟩
  | succ m' ih =>
    rcases ih (by omega) with ⟨J', hcard', htop'⟩
    have hne : ∃ y, ¬ J' y := by
      apply Classical.byContradiction; intro hno
      have hall : cardPred n J' = n := (cardPred_eq_n_iff J').mpr (fun y => Classical.byContradiction (fun h => hno ⟨y, h⟩))
      omega
    rcases exists_argmax_pred f (fun y => ¬ J' y) hne with ⟨y0, hny0, hmax⟩
    let J : Fin n → Prop := fun y => J' y ∨ y = y0
    have hcard : cardPred n J = m' + 1 := by
      have hins := cardPred_insert J' y0 hny0
      have hcongr : cardPred n J = cardPred n (fun y => J' y ∨ y = y0) := rfl
      rw [hcongr, hins, hcard']
    refine ⟨J, hcard, fun y y' hy hny' => ?_⟩
    have hny'_old : ¬ J' y' := fun h => hny' (Or.inl h)
    rcases hy with hyJ' | rfl
    · exact htop' y y' hyJ' hny'_old
    · exact hmax y' hny'_old

/-- Any predicate `W` on `Fin n` with `m ≤ cardPred n W` has a sub-predicate of exact size `m`. -/
private theorem exists_subset_of_card {n : Nat} (W : Fin n → Prop) (m : Nat)
    (hm : m ≤ cardPred n W) :
    ∃ U : Fin n → Prop, (∀ u, U u → W u) ∧ cardPred n U = m := by
  suffices h : ∀ d : Nat, ∀ W : Fin n → Prop, cardPred n W = m + d →
      ∃ U : Fin n → Prop, (∀ u, U u → W u) ∧ cardPred n U = m from
    h (cardPred n W - m) W (by omega)
  intro d
  induction d with
  | zero =>
    intro W hW
    exact ⟨W, fun _ hu => hu, by omega⟩
  | succ d' ih =>
    intro W hW
    have hne : ∃ u, W u := by
      apply Classical.byContradiction; intro hno
      have h0 := (cardPred_eq_zero_iff W).mpr (fun u hu => hno ⟨u, hu⟩)
      omega
    rcases hne with ⟨u0, hu0⟩
    let W' : Fin n → Prop := fun u => W u ∧ u ≠ u0
    have hcard' : cardPred n W' = m + d' := by
      have her := cardPred_erase W u0 hu0
      have hcongr : cardPred n W' = cardPred n (fun u => W u ∧ u ≠ u0) := rfl
      rw [hcongr]
      have hcongr2 : cardPred n (fun u => W u ∧ u ≠ u0) = cardPred n (fun u => W u ∧ ¬ u = u0) := rfl
      omega
    rcases ih W' hcard' with ⟨U, hUW', hUcard⟩
    exact ⟨U, fun u hu => (hUW' u hu).1, hUcard⟩

/-! ## Part 2: Remark 1 (Sharpness Among `G_01`-Blind Methods When `r_0 ∣ r_2`) -/

/-- **Remark 1 (Sharpness among `G_01`-blind methods when `r_0 ∣ r_2`):**
    Suppose `0 < r0`, `r0 < r1 < r2`, `r2 = d * r0`, and `t * (r0 - t) ≥ r1` (where `t = r1 % r0`).
    There exists a bipartite NMP graph `G23 : BipGraph r2 r0` (`r0` disjoint stars of size `d`)
    such that for every `L_1`-saturating matching `M : Fin r1 → Fin r2`, there exists a bipartite
    NMP graph `G01 : BipGraph r0 r1` admitting no `r0` vertex-disjoint 4-chains using `M`. -/
theorem rem_sharpness {r0 r1 r2 d : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hr2 : r2 = d * r0) (ht : r1 ≤ (r1 % r0) * (r0 - r1 % r0)) :
    ∃ G23 : BipGraph r2 r0, BipHasNMP G23 ∧
      ∀ (M : Fin r1 → Fin r2), (∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂) →
        ∃ G01 : BipGraph r0 r1, BipHasNMP G01 ∧
          ¬ ∃ (uOf : Fin r0 → Fin r1) (yOf : Fin r0 → Fin r0),
              (∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂) ∧
              (∀ x, G01 x (uOf x) ∧ G23 (M (uOf x)) (yOf x)) := by
  have hd : 0 < d := by
    apply Classical.byContradiction; intro h0
    have : d = 0 := by omega
    rw [this, Nat.zero_mul] at hr2; omega
  let proj : Fin r2 → Fin r0 := fun v => ⟨v.val / d, by
    have hv : v.val < d * r0 := hr2 ▸ v.isLt
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hv)⟩
  let G23 : BipGraph r2 r0 := fun v y => proj v = y
  have hG23_nmp : BipHasNMP G23 := by
    intro S
    have hcard_le : cardPred r2 S ≤ d * cardPred r0 (bipNbhd G23 S) := by
      rw [← sumFin_cardPred_fiber proj S]
      unfold cardPred; rw [← sumFin_mul_left]
      apply sumFin_le; intro y
      by_cases hy : bipNbhd G23 S y
      · simp only [hy, ite_true, Nat.mul_one]
        let emb : Fin d → Fin r2 := fun j => ⟨y.val * d + j.val, by
          have h1 : (y.val + 1) * d ≤ r0 * d := Nat.mul_le_mul_right d y.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; rw [hr2, Nat.mul_comm d r0]; omega⟩
        have hemb_inj : ∀ j₁ j₂, emb j₁ = emb j₂ → j₁ = j₂ := fun j₁ j₂ h => by
          have hv := congrArg Fin.val h; dsimp [emb] at hv; exact Fin.ext (by omega)
        have hsub : cardPred r2 (fun v => S v ∧ proj v = y) ≤
            cardPred r2 (fun v => ∃ j : Fin d, True ∧ emb j = v) := by
          apply cardPred_mono; intro v ⟨_, hpy⟩
          have hdv : v.val / d = y.val := congrArg Fin.val hpy
          refine ⟨⟨v.val % d, Nat.mod_lt v.val hd⟩, trivial, Fin.ext ?_⟩
          dsimp [emb]
          have hdm := Nat.div_add_mod v.val d
          rw [Nat.mul_comm d, hdv] at hdm; omega
        rw [cardPred_image_inj emb hemb_inj (fun _ => True), cardPred_true d] at hsub
        exact hsub
      · simp only [hy, ite_false, Nat.mul_zero]
        have h0 := (cardPred_eq_zero_iff (fun v => S v ∧ proj v = y)).mpr (fun v ⟨hSv, hpy⟩ => hy ⟨v, hSv, hpy⟩)
        exact Nat.le_of_eq h0
    have hmul := Nat.mul_le_mul_left r0 hcard_le
    rw [← Nat.mul_assoc, Nat.mul_comm r0 d, ← hr2] at hmul
    exact hmul
  refine ⟨G23, hG23_nmp, fun M _hM_inj => ?_⟩
  let k := r1 / r0
  let t := r1 % r0
  have ht_lt : t < r0 := Nat.mod_lt r1 hr0
  have ht_pos : 1 ≤ t := by
    apply Classical.byContradiction; intro h0
    have ht0 : t = 0 := by omega
    change r1 ≤ t * (r0 - t) at ht
    rw [ht0, Nat.zero_mul] at ht; omega
  have hdiv : k * r0 + t = r1 := by
    have := Nat.div_add_mod r1 r0; rw [Nat.mul_comm] at this; exact this
  let load : Fin r0 → Nat := fun y => cardPred r1 (fun u => proj (M u) = y)
  have hsum_load : sumFin load = r1 := by
    have h := sumFin_cardPred_fiber (fun u : Fin r1 => proj (M u)) (fun _ => True)
    rw [cardPred_true r1] at h
    refine Eq.trans ?_ h; apply sumFin_congr; intro y; apply cardPred_congr; intro u; simp
  rcases exists_top_subset load t (by omega) with ⟨J, hJ_card, hJ_top⟩
  have hsumJ_ge : t * (k + 1) ≤ sumFin (fun y => if J y then load y else 0) := by
    apply Classical.byContradiction; intro hlt
    -- Some `y0 ∈ J` must satisfy `load y0 ≤ k`.
    have hex_le : ∃ y0, J y0 ∧ load y0 ≤ k := by
      apply Classical.byContradiction; intro hall
      have hge : t * (k + 1) ≤ sumFin (fun y => if J y then load y else 0) := by
        have h1 : t * (k + 1) = sumFin (fun y => if J y then k + 1 else 0) := by
          rw [← hJ_card]; unfold cardPred; rw [← sumFin_mul_right]
          apply sumFin_congr; intro y
          by_cases hy : J y <;> simp [hy]
        rw [h1]; apply sumFin_le; intro y
        by_cases hy : J y
        · simp only [hy, ite_true]
          apply Classical.byContradiction; intro hle; exact hall ⟨y, hy, by omega⟩
        · simp only [hy, ite_false]; exact Nat.le_refl 0
      exact hlt hge
    rcases hex_le with ⟨y0, hy0J, hload0⟩
    have hcomp_le : sumFin (fun y => if ¬ J y then load y else 0) ≤ (r0 - t) * k := by
      have h1 : (r0 - t) * k = sumFin (fun y => if ¬ J y then k else 0) := by
        have hc : cardPred r0 (fun y => ¬ J y) = r0 - t := by
          have := cardPred_compl J; omega
        rw [← hc]; unfold cardPred; rw [← sumFin_mul_right]
        apply sumFin_congr; intro y
        by_cases hy : J y <;> simp [hy]
      rw [h1]; apply sumFin_le; intro y
      by_cases hy : J y
      · simp only [hy, not_true_eq_false, ite_false]; exact Nat.le_refl 0
      · simp only [hy, not_false_eq_true, ite_true]
        exact Nat.le_trans (hJ_top y0 y hy0J hy) hload0
    have hsplit := sumFin_split_pred J load
    have htot' : t * (k + 1) + (r0 - t) * k = r1 := by
      have h1 : t * (k + 1) = t * k + t := Nat.mul_succ t k
      have h2 : t * k + (r0 - t) * k = r0 * k := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_comm r0 k] at h2; omega
    omega
  let W : Fin r1 → Prop := fun u => J (proj (M u))
  have hW_card : cardPred r1 W = sumFin (fun y => if J y then load y else 0) := by
    rw [← sumFin_cardPred_fiber (fun u : Fin r1 => proj (M u)) W]
    apply sumFin_congr; intro y
    by_cases hy : J y
    · simp only [hy, ite_true]
      apply cardPred_congr; intro u; exact ⟨fun h => h.2, fun h => ⟨by dsimp [W]; rw [h]; exact hy, h⟩⟩
    · simp only [hy, ite_false]
      exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hu, hp⟩ => hy (by dsimp [W] at hu; rw [← hp]; exact hu))
  rcases exists_subset_of_card W (t * (k + 1)) (hW_card ▸ hsumJ_ge) with ⟨U, hUW, hU_card⟩
  let G01 : BipGraph r0 r1 := fun x u => if x.val < t + 1 then U u else True
  have hG01_nmp : BipHasNMP G01 := by
    intro S
    by_cases hex_big : ∃ x, S x ∧ ¬ (x.val < t + 1)
    · rcases hex_big with ⟨x0, hx0S, hx0_big⟩
      have hall : cardPred r1 (bipNbhd G01 S) = r1 :=
        (cardPred_eq_n_iff _).mpr (fun u => ⟨x0, hx0S, by dsimp [G01]; simp only [hx0_big, ite_false]⟩)
      rw [hall, Nat.mul_comm r0 r1]
      exact Nat.mul_le_mul_left r1 (cardPred_le_n r0 S)
    · by_cases hS0 : cardPred r0 S = 0
      · rw [hS0, Nat.mul_zero]; exact Nat.zero_le _
      · have hSne : ∃ x, S x := by
          apply Classical.byContradiction; intro hno
          exact hS0 ((cardPred_eq_zero_iff S).mpr (fun x hx => hno ⟨x, hx⟩))
        rcases hSne with ⟨x0, hx0S⟩
        have hx0_lt : x0.val < t + 1 := Classical.byContradiction (fun h => hex_big ⟨x0, hx0S, h⟩)
        have hS_le : cardPred r0 S ≤ t + 1 := by
          have hsub : cardPred r0 S ≤ cardPred r0 (fun x : Fin r0 => x.val < t + 1) :=
            cardPred_mono _ _ (fun x hx => Classical.byContradiction (fun h => hex_big ⟨x, hx, h⟩))
          let emb : Fin (t + 1) → Fin r0 := fun i => ⟨i.val, by omega⟩
          have hemb_inj : ∀ i₁ i₂, emb i₁ = emb i₂ → i₁ = i₂ := fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val h; exact this)
          have hcard_lt : cardPred r0 (fun x : Fin r0 => x.val < t + 1) = t + 1 := by
            have h1 := cardPred_image_inj emb hemb_inj (fun _ => True)
            rw [cardPred_true (t + 1)] at h1
            refine Eq.trans ?_ h1
            apply cardPred_congr; intro x
            constructor
            · intro hlt; exact ⟨⟨x.val, hlt⟩, trivial, Fin.ext rfl⟩
            · rintro ⟨i, _, rfl⟩; exact i.isLt
          omega
        have hnb_ge : t * (k + 1) ≤ cardPred r1 (bipNbhd G01 S) := by
          rw [← hU_card]
          apply cardPred_mono; intro u hu
          exact ⟨x0, hx0S, by dsimp [G01]; simp only [hx0_lt, ite_true]; exact hu⟩
        have hkey : r1 * (t + 1) ≤ r0 * (t * (k + 1)) := by
          change r1 ≤ t * (r0 - t) at ht
          have h1 : t * (r0 - t) + t * t = t * r0 := by
            rw [← Nat.mul_add]; congr 1; omega
          have h2 : r0 * (t * (k + 1)) = k * r0 * t + r0 * t := by
            calc r0 * (t * (k + 1)) = r0 * (t * k + t) := by rw [Nat.mul_succ]
              _ = r0 * (t * k) + r0 * t := Nat.mul_add r0 (t * k) t
              _ = k * r0 * t + r0 * t := by
                congr 1; rw [Nat.mul_comm t k, ← Nat.mul_assoc, Nat.mul_comm r0 k, Nat.mul_assoc, Nat.mul_comm r0 t, ← Nat.mul_assoc]
          have h3 : r1 * (t + 1) = k * r0 * t + t * t + r1 := by
            calc r1 * (t + 1) = r1 * t + r1 := Nat.mul_succ r1 t
              _ = (k * r0 + t) * t + r1 := by rw [hdiv]
              _ = k * r0 * t + t * t + r1 := by rw [Nat.add_mul]
          rw [Nat.mul_comm t r0] at h1; omega
        exact Nat.le_trans (Nat.mul_le_mul_left r1 hS_le) (Nat.le_trans hkey (Nat.mul_le_mul_left r0 hnb_ge))
  refine ⟨G01, hG01_nmp, ?_⟩
  rintro ⟨uOf, yOf, hyOf_inj, hvalid⟩
  let S0 : Fin r0 → Prop := fun x => x.val < t + 1
  have hS0_card : cardPred r0 S0 = t + 1 := by
    let emb : Fin (t + 1) → Fin r0 := fun i => ⟨i.val, by omega⟩
    have h1 := cardPred_image_inj emb (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this)) (fun _ => True)
    rw [cardPred_true (t + 1)] at h1
    refine Eq.trans ?_ h1
    apply cardPred_congr; intro x
    constructor
    · intro hlt; exact ⟨⟨x.val, hlt⟩, trivial, Fin.ext rfl⟩
    · rintro ⟨i, _, rfl⟩; exact i.isLt
  have him_sub : cardPred r0 (fun y => ∃ x, S0 x ∧ yOf x = y) ≤ cardPred r0 J := by
    apply cardPred_mono; rintro y ⟨x, hxlt, rfl⟩
    rcases hvalid x with ⟨h01, h23⟩
    have hxlt' : x.val < t + 1 := hxlt
    dsimp [G01] at h01; simp only [hxlt', ite_true] at h01
    have hW : J (proj (M (uOf x))) := hUW (uOf x) h01
    dsimp [G23] at h23; rw [← h23]; exact hW
  rw [cardPred_image_inj yOf hyOf_inj S0, hS0_card, hJ_card] at him_sub
  omega

/-! ## Part 3: Section 1 Prior-Open and Post-Theorem-1 Window Inequalities -/

/-- **Section 1 Prior-Work Bounds:** Any reduced rank-3 profile `(r0, r1, r2)` (`0 < r0 < r1 < r2`)
    not settled by `[CL18, Thm. 2.6]` (`k r0 ≤ r1 ≤ k (r0 + 1)`), `[CL18, Thm. 2.3(b)–(c)]`
    (`r1 = r0 + 1` or `r2 > r0 r1`), and `[CL18, Thm. 2.4(c)]` (`f(i) ≥ 0`) satisfies
    `4 ≤ r0` (so `r0 ≤ 3` is settled), `r1 < r0 * r0 - r0`, and `r2 ≤ r0 * r1` (hence `< r0^5` pairs). -/
theorem sec1_prior_bounds {r0 r1 r2 : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (h_no_cl26 : ∀ k : Nat, 1 ≤ k → ¬ (k * r0 ≤ r1 ∧ r1 ≤ k * (r0 + 1)))
    (h_no_r1eq : r1 ≠ r0 + 1)
    (h_no_prod : ¬ (r2 > r0 * r1))
    (h_no_ensst14c : ∃ i : Nat, 1 ≤ i ∧ i ≤ r1 - r0 - 1 ∧
      (r0 * (1 + i) + (r2 - r0) - 1) / (r2 - r0) < (r0 * i) / (r1 - r0)) :
    4 ≤ r0 ∧ r1 < r0 * r0 - r0 ∧ r2 ≤ r0 * r1 := by
  have hr2_le : r2 ≤ r0 * r1 := by omega
  -- First prove `r1 < r0 * r0 - r0`: if `r1 ≥ r0 * r0 - r0`, let `k = r1 / r0 ≥ r0 - 1`,
  -- then `r1 % r0 < r0 ≤ k + 1`, so `r1 = k * r0 + r1 % r0 ≤ k * r0 + k = k * (r0 + 1)`!
  have hr1_lt : r1 < r0 * r0 - r0 := by
    apply Classical.byContradiction; intro hge
    let k := r1 / r0
    let t := r1 % r0
    have hdiv : k * r0 + t = r1 := by
      have := Nat.div_add_mod r1 r0; rw [Nat.mul_comm] at this; exact this
    have ht_lt : t < r0 := Nat.mod_lt r1 hr0
    have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
    have hk_ge : r0 - 1 ≤ k := by
      apply (Nat.le_div_iff_mul_le hr0).mpr
      have h1 : (r0 - 1) * r0 + r0 = r0 * r0 := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hk_hi : r1 ≤ k * (r0 + 1) := by
      rw [Nat.mul_succ]; omega
    exact h_no_cl26 k hk1 ⟨by omega, hk_hi⟩
  -- Next prove `4 ≤ r0`: for `r0 ≤ 2`, `r0 < r1 < r0^2 - r0` is empty; for `r0 = 3`, `r1 ∈ {4, 5}`,
  -- where `r1 = 4` contradicts `h_no_r1eq`, and `r1 = 5` gives `i = 1` with `⌈6/(r2-3)⌉ ≥ 1 = ⌊3/2⌋`!
  have hr0_ge4 : 4 ≤ r0 := by
    apply Classical.byContradiction; intro hlt4
    match r0 with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 =>
      have hr1_5 : r1 = 5 := by omega
      subst hr1_5
      rcases h_no_ensst14c with ⟨i, hi1, hi_le, hlt⟩
      have hi_eq : i = 1 := by omega
      subst hi_eq
      have h1 : (3 * (1 + 1) + (r2 - 3) - 1) / (r2 - 3) ≥ 1 := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr; omega
      have h2 : (3 * 1) / (5 - 3) = 1 := by decide
      omega
    | _ + 4 => omega
  exact ⟨hr0_ge4, hr1_lt, hr2_le⟩

/-- **Section 1 Post-Theorem-1 Window Bounds:** Any reduced rank-3 profile `(r0, r1, r2)`
    (`0 < r0 < r1 < r2`) not settled by Theorem 1 (`¬ ∃ q, r1 ≤ q * r0 ∧ q * r0 ≤ r2`) and
    `[CL18, Thm. 2.3(a)]` (`¬ (r1 + ⌈r2 / r0⌉ ≥ r2 + 1)`) satisfies, with `k = r1 / r0`:
    `1 ≤ k ≤ r0 - 3`, `k * r0 < r1 < r2 < (k + 1) * r0`, `r2 - r1 ≥ k + 1`, `r2 - r1 ≤ r0 - 2`
    (confining open profiles for each fixed `r0` to at most `max(0, r0 - 3)` narrow windows,
    at most `(r0 - 3) * r0 * r0` profiles in all). -/
theorem sec1_window_bounds {r0 r1 r2 : Nat} (hr0 : 0 < r0) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (h_no_thm1 : ∀ q : Nat, ¬ (r1 ≤ q * r0 ∧ q * r0 ≤ r2))
    (h_no_hls23a : ¬ (r1 + (r2 + r0 - 1) / r0 ≥ r2 + 1)) :
    let k := r1 / r0
    1 ≤ k ∧ k + 3 ≤ r0 ∧
    k * r0 < r1 ∧ r1 + (k + 1) ≤ r2 ∧ r2 < (k + 1) * r0 ∧ r2 - r1 ≤ r0 - 2 := by
  intro k
  have hdiv : k * r0 + r1 % r0 = r1 := by
    have := Nat.div_add_mod r1 r0; rw [Nat.mul_comm] at this; exact this
  have hmod_lt : r1 % r0 < r0 := Nat.mod_lt r1 hr0
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
  have hkr0_lt : k * r0 < r1 := by
    apply Classical.byContradiction; intro hge
    have heq : k * r0 = r1 := by omega
    exact h_no_thm1 k ⟨by omega, by omega⟩
  have hr2_lt : r2 < (k + 1) * r0 := by
    apply Classical.byContradiction; intro hge
    have hlo : r1 ≤ (k + 1) * r0 := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact h_no_thm1 (k + 1) ⟨hlo, by omega⟩
  have hgap_hi : r2 - r1 ≤ r0 - 2 := by
    rw [Nat.add_mul, Nat.one_mul] at hr2_lt; omega
  have hceil : (r2 + r0 - 1) / r0 = k + 1 := by
    have hlo : (k + 1) * r0 ≤ r2 + r0 - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hhi : r2 + r0 - 1 < (k + 2) * r0 := by
      have : (k + 2) * r0 = (k + 1) * r0 + r0 := Nat.succ_mul (k + 1) r0
      omega
    have hge : k + 1 ≤ (r2 + r0 - 1) / r0 := (Nat.le_div_iff_mul_le hr0).mpr hlo
    have hlt : (r2 + r0 - 1) / r0 < k + 2 := (Nat.div_lt_iff_lt_mul hr0).mpr hhi
    omega
  rw [hceil] at h_no_hls23a
  have hgap_lo : r1 + (k + 1) ≤ r2 := by omega
  have hk_ub : k + 3 ≤ r0 := by omega
  exact ⟨hk1, hk_ub, hkr0_lt, hgap_lo, hr2_lt, hgap_hi⟩

end Griggs
