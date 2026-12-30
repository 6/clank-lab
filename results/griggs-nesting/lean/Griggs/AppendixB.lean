import Griggs.AltEuler
import Griggs.Matroid
import Griggs.Theorem1
import GriggsBalancedFlow

/-!
# Appendix B Theorems: Two-Flow Switching (`thm:twoflow`) & Eulerian Orientation (`thm:eulerian`)

Pure Lean 4 core (zero external dependencies) formalizing the remaining two checked steps:
- **Theorem 5 (`thm_twoflow`):** `P ∈ NM(r_0, r_1, r_2, r_0)` with `r_0 < r_1 < r_2`,
  `r_1 = k * r_0 + (k + 1)`, `k ≥ 1`, and `(k + 1) * (k + 2) ≤ r_0 < (k + 1) * (k + 3)`
  is nested (explicit external hypothesis: `EdmondsPackingHyp`).
- **Theorem 6 (`thm_eulerian`):** `P ∈ NM(r_0, r_1, r_2, r_0)` with `r_0 < r_1 < r_2`,
  `t' = min (r_1 % r_0) (r_0 - r_1 % r_0)`, and `2 * t' * (r_0 - 2 * t') + r_0 * (r_2 - r_1) < 2 * r_1`
  is nested (explicit external hypotheses: `EdmondsPartitionHyp`, `EdmondsPackingHyp`).
-/

namespace Griggs

open Classical

/-! ## Local Combinatorial Helpers -/

private theorem sumFin_perm {n : Nat} (g : Fin n → Fin n) (hg : ∀ a b, g a = g b → a = b)
    (f : Fin n → Nat) : sumFin (fun x => f (g x)) = sumFin f := by
  rw [sumFin_injection g hg f]; apply sumFin_congr; intro y
  have hs := inj_imp_surj_fin g hg y; simp [hs]

private theorem sumFin_cardPred_fiber_all {m n : Nat} (f : Fin m → Fin n) :
    sumFin (fun y : Fin n => cardPred m (fun u => f u = y)) = m := by
  have h1 := sumFin_cardPred_fiber f (fun _ => True)
  have h2 : sumFin (fun y : Fin n => cardPred m (fun u => f u = y)) =
      sumFin (fun y : Fin n => cardPred m (fun u => True ∧ f u = y)) :=
    sumFin_congr _ _ (fun y => cardPred_congr _ _ (fun u => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩))
  rw [h2, h1, cardPred_true]

private theorem cardPred_le_of_inj_on {m n : Nat} (P : Fin m → Prop) (Q : Fin n → Prop)
    (f : Fin m → Fin n)
    (hmap : ∀ u, P u → Q (f u))
    (hinj : ∀ u v, P u → P v → f u = f v → u = v) :
    cardPred m P ≤ cardPred n Q := by
  have h1 := sumFin_cardPred_fiber f P
  rw [← h1]; unfold cardPred; apply sumFin_le; intro y
  by_cases hy : Q y
  · simp only [hy, ite_true]
    by_cases hex : ∃ u, P u ∧ f u = y
    · rcases hex with ⟨u0, hu0P, hu0f⟩
      have hle : cardPred m (fun u => P u ∧ f u = y) ≤ cardPred m (fun u => u = u0) :=
        cardPred_mono _ _ (fun u ⟨huP, huf⟩ => hinj u u0 huP hu0P (huf.trans hu0f.symm))
      rw [cardPred_singleton] at hle; exact hle
    · have hz : cardPred m (fun u => P u ∧ f u = y) = 0 :=
        (cardPred_eq_zero_iff _).mpr (fun u hu => hex ⟨u, hu⟩)
      unfold cardPred at hz; rw [hz]; exact Nat.zero_le 1
  · simp only [hy, ite_false]
    have hz : cardPred m (fun u => P u ∧ f u = y) = 0 :=
      (cardPred_eq_zero_iff _).mpr (fun u ⟨huP, huf⟩ => hy (huf ▸ hmap u huP))
    unfold cardPred at hz; rw [hz]; exact Nat.le_refl 0

/-! ## Part 1: Theorem 6 (`thm:eulerian`) -/

/-- Convex piecewise-linear lower bound on the sum of `inF0 + inF1` over any `B ⊆ L_3` in both regimes
    (`2 * t ≤ r0` with disjoint big sets, or `r0 ≤ 2 * t` with covering big sets). -/
private theorem eulerian_avg_inflow_lb {r0 r1 r2 : Nat}
    {P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)}
    (F0 F1 : N123Flow P) (B : Fin r0 → Prop)
    (hreg : (2 * (r1 % r0) ≤ r0 ∧ ∀ y, ¬ (F0.bigSet y ∧ F1.bigSet y)) ∨
            (r0 ≤ 2 * (r1 % r0) ∧ ∀ y, F0.bigSet y ∨ F1.bigSet y)) :
    let t := r1 % r0
    let tp := min t (r0 - t)
    2 * r1 * cardPred r0 B ≤
      r0 * sumFin (fun y : Fin r0 =>
        if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) +
      2 * tp * (r0 - 2 * tp) := by
  intro t tp
  have hr0 : 0 < r0 := P.pos 0
  have ht_lt : t < r0 := Nat.mod_lt r1 hr0
  let k := r1 / r0
  have hr1_eq : r1 = k * r0 + t := by
    have := Nat.div_add_mod r1 r0
    rw [Nat.mul_comm] at this; exact this.symm
  have hcb0 : cardPred r0 F0.bigSet = t := F0.card_bigSet hr0
  have hcb1 : cardPred r0 F1.bigSet = t := F1.card_bigSet hr0
  have hfib_eq : ∀ (F : N123Flow P) (y : Fin r0),
      cardPred r1 (fun u => F.pi u = y) = k + (if F.bigSet y then 1 else 0) := by
    intro F y
    have hlo := F.fiber_lo y; have hhi := F.fiber_hi y
    by_cases hb : F.bigSet y
    · simp only [hb, ite_true]; exact hb
    · simp only [hb, ite_false, Nat.add_zero]
      dsimp [N123Flow.bigSet] at hb; dsimp [k]; omega
  let b := cardPred r0 B
  have hb_le : b ≤ r0 := cardPred_le_n r0 B
  rcases hreg with ⟨h2t, hdisj⟩ | ⟨h2t, hcov⟩
  · -- Regime 1: `2 * t ≤ r0`, `tp = t`, `B0 ∩ B1 = ∅`
    have htp : tp = t := Nat.min_eq_left (by omega)
    rw [htp]
    let U : Fin r0 → Prop := fun y => F0.bigSet y ∨ F1.bigSet y
    have hcU : cardPred r0 U = 2 * t := by
      have hadd : cardPred r0 U = cardPred r0 F0.bigSet + cardPred r0 F1.bigSet := by
        unfold cardPred; rw [← sumFin_add]; apply sumFin_congr; intro y
        have hd := hdisj y
        by_cases h0 : F0.bigSet y <;> by_cases h1 : F1.bigSet y <;> simp [U, h0, h1] at hd ⊢
      omega
    have hsum_eq : sumFin (fun y : Fin r0 =>
        if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) =
        2 * k * b + cardPred r0 (fun y => B y ∧ U y) := by
      have hpt : ∀ y : Fin r0,
          (if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) =
          (if B y then 2 * k else 0) + (if B y ∧ U y then 1 else 0) := by
        intro y; rw [hfib_eq F0 y, hfib_eq F1 y]
        have hd := hdisj y
        by_cases hB : B y <;> by_cases h0 : F0.bigSet y <;> by_cases h1 : F1.bigSet y <;>
          simp [U, hB, h0, h1] at hd ⊢ <;> omega
      rw [sumFin_congr _ _ hpt, sumFin_add]
      have h1 : sumFin (fun y : Fin r0 => if B y then 2 * k else 0) = 2 * k * b := by
        have : sumFin (fun y : Fin r0 => if B y then 2 * k else 0) =
            sumFin (fun y : Fin r0 => (2 * k) * (if B y then 1 else 0)) :=
          sumFin_congr _ _ (fun y => by by_cases h : B y <;> simp [h])
        rw [this, sumFin_mul_left]; rfl
      rw [h1]; congr 1; unfold cardPred; apply sumFin_congr; intro y
      by_cases h : B y ∧ U y <;> simp [h]
    have hBU_lb : b + 2 * t ≤ r0 + cardPred r0 (fun y => B y ∧ U y) := by
      have hunion : cardPred r0 (fun y => B y ∨ U y) ≤ r0 := cardPred_le_n r0 _
      have hinc : cardPred r0 (fun y => B y ∨ U y) + cardPred r0 (fun y => B y ∧ U y) =
          b + cardPred r0 U := by
        dsimp [b]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro y
        by_cases hB : B y <;> by_cases hU : U y <;> simp [hB, hU]
      omega
    rw [hsum_eq, Nat.mul_add]
    have h2r1 : 2 * r1 * b = r0 * (2 * k * b) + 2 * t * b := by
      rw [hr1_eq, Nat.mul_add, Nat.add_mul]
      have : 2 * (k * r0) * b = r0 * (2 * k * b) := by
        calc 2 * (k * r0) * b = 2 * (r0 * k) * b := by rw [Nat.mul_comm k r0]
          _ = r0 * (2 * k) * b := by rw [← Nat.mul_assoc 2 r0 k, Nat.mul_comm 2 r0, Nat.mul_assoc r0 2 k]
          _ = r0 * (2 * k * b) := Nat.mul_assoc r0 (2 * k) b
      omega
    rw [h2r1]
    by_cases hsmall : b + 2 * t ≤ r0
    · have h1 : 2 * t * b ≤ 2 * t * (r0 - 2 * t) := Nat.mul_le_mul_left (2 * t) (by omega)
      omega
    · have h1 : r0 * (b + 2 * t - r0) ≤ r0 * cardPred r0 (fun y => B y ∧ U y) :=
        Nat.mul_le_mul_left r0 (by omega)
      -- Exact identity: `r0 * (b + 2*t - r0) + 2*t * (r0 - 2*t) = 2*t * b + (r0 - 2*t) * (b + 2*t - r0)`
      have hid : r0 * (b + 2 * t - r0) + 2 * t * (r0 - 2 * t) =
          2 * t * b + (r0 - 2 * t) * (b + 2 * t - r0) := by
        have hr0_split : r0 = (r0 - 2 * t) + 2 * t := by omega
        have hb_split : (b + 2 * t - r0) + (r0 - 2 * t) = b := by omega
        calc r0 * (b + 2 * t - r0) + 2 * t * (r0 - 2 * t)
            = ((r0 - 2 * t) + 2 * t) * (b + 2 * t - r0) + 2 * t * (r0 - 2 * t) := by rw [← hr0_split]
          _ = (r0 - 2 * t) * (b + 2 * t - r0) + 2 * t * (b + 2 * t - r0) + 2 * t * (r0 - 2 * t) := by
                rw [Nat.add_mul]
          _ = (r0 - 2 * t) * (b + 2 * t - r0) + 2 * t * ((b + 2 * t - r0) + (r0 - 2 * t)) := by
                rw [Nat.add_assoc, ← Nat.mul_add]
          _ = (r0 - 2 * t) * (b + 2 * t - r0) + 2 * t * b := by rw [hb_split]
          _ = 2 * t * b + (r0 - 2 * t) * (b + 2 * t - r0) := Nat.add_comm _ _
      omega
  · -- Regime 2: `r0 ≤ 2 * t`, `tp = r0 - t`, `B0 ∪ B1 = L_3`
    have htp : tp = r0 - t := Nat.min_eq_right (by omega)
    rw [htp]
    let I : Fin r0 → Prop := fun y => F0.bigSet y ∧ F1.bigSet y
    have hcI : cardPred r0 I = r0 - 2 * (r0 - t) := by
      have hinc : cardPred r0 (fun y => F0.bigSet y ∨ F1.bigSet y) + cardPred r0 I =
          cardPred r0 F0.bigSet + cardPred r0 F1.bigSet := by
        unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro y
        by_cases h0 : F0.bigSet y <;> by_cases h1 : F1.bigSet y <;> simp [I, h0, h1]
      have hall : cardPred r0 (fun y => F0.bigSet y ∨ F1.bigSet y) = r0 :=
        (cardPred_eq_n_iff _).mpr hcov
      omega
    have hsum_eq : sumFin (fun y : Fin r0 =>
        if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) =
        (2 * k + 1) * b + cardPred r0 (fun y => B y ∧ I y) := by
      have hpt : ∀ y : Fin r0,
          (if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) =
          (if B y then 2 * k + 1 else 0) + (if B y ∧ I y then 1 else 0) := by
        intro y; rw [hfib_eq F0 y, hfib_eq F1 y]
        have hc := hcov y
        by_cases hB : B y <;> by_cases h0 : F0.bigSet y <;> by_cases h1 : F1.bigSet y <;>
          simp [I, hB, h0, h1] at hc ⊢ <;> omega
      rw [sumFin_congr _ _ hpt, sumFin_add]
      have h1 : sumFin (fun y : Fin r0 => if B y then 2 * k + 1 else 0) = (2 * k + 1) * b := by
        have : sumFin (fun y : Fin r0 => if B y then 2 * k + 1 else 0) =
            sumFin (fun y : Fin r0 => (2 * k + 1) * (if B y then 1 else 0)) :=
          sumFin_congr _ _ (fun y => by by_cases h : B y <;> simp [h])
        rw [this, sumFin_mul_left]; rfl
      rw [h1]; congr 1; unfold cardPred; apply sumFin_congr; intro y
      by_cases h : B y ∧ I y <;> simp [h]
    have hBI_lb : b ≤ 2 * (r0 - t) + cardPred r0 (fun y => B y ∧ I y) := by
      have hunion : cardPred r0 (fun y => B y ∨ I y) ≤ r0 := cardPred_le_n r0 _
      have hinc : cardPred r0 (fun y => B y ∨ I y) + cardPred r0 (fun y => B y ∧ I y) =
          b + cardPred r0 I := by
        dsimp [b]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro y
        by_cases hB : B y <;> by_cases hI : I y <;> simp [hB, hI]
      omega
    rw [hsum_eq, Nat.mul_add]
    have h2r1 : 2 * r1 * b = r0 * ((2 * k + 1) * b) + (r0 - 2 * (r0 - t)) * b := by
      have hr1_alt : 2 * r1 = (2 * k + 1) * r0 + (r0 - 2 * (r0 - t)) := by
        rw [hr1_eq, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      rw [hr1_alt, Nat.add_mul]
      have : (2 * k + 1) * r0 * b = r0 * ((2 * k + 1) * b) := by
        calc (2 * k + 1) * r0 * b = r0 * (2 * k + 1) * b := by rw [Nat.mul_comm (2 * k + 1) r0]
          _ = r0 * ((2 * k + 1) * b) := Nat.mul_assoc r0 (2 * k + 1) b
      omega
    rw [h2r1]
    by_cases hsmall : b ≤ 2 * (r0 - t)
    · have h1 : (r0 - 2 * (r0 - t)) * b ≤ (r0 - 2 * (r0 - t)) * (2 * (r0 - t)) :=
        Nat.mul_le_mul_left _ hsmall
      rw [Nat.mul_comm (r0 - 2 * (r0 - t)) (2 * (r0 - t))] at h1
      omega
    · have h1 : r0 * (b - 2 * (r0 - t)) ≤ r0 * cardPred r0 (fun y => B y ∧ I y) :=
        Nat.mul_le_mul_left r0 (by omega)
      -- Exact identity: `r0 * (b - 2*tp) + 2*tp * (r0 - 2*tp) = (r0 - 2*tp) * b + 2*tp * (b - 2*tp)`
      have hid : r0 * (b - 2 * (r0 - t)) + 2 * (r0 - t) * (r0 - 2 * (r0 - t)) =
          (r0 - 2 * (r0 - t)) * b + 2 * (r0 - t) * (b - 2 * (r0 - t)) := by
        have hr0_split : r0 = (r0 - 2 * (r0 - t)) + 2 * (r0 - t) := by omega
        have hb_split : (b - 2 * (r0 - t)) + 2 * (r0 - t) = b := by omega
        calc r0 * (b - 2 * (r0 - t)) + 2 * (r0 - t) * (r0 - 2 * (r0 - t))
            = ((r0 - 2 * (r0 - t)) + 2 * (r0 - t)) * (b - 2 * (r0 - t)) +
                2 * (r0 - t) * (r0 - 2 * (r0 - t)) := by rw [← hr0_split]
          _ = (r0 - 2 * (r0 - t)) * (b - 2 * (r0 - t)) + 2 * (r0 - t) * (b - 2 * (r0 - t)) +
                (r0 - 2 * (r0 - t)) * (2 * (r0 - t)) := by
                rw [Nat.add_mul, Nat.mul_comm (2 * (r0 - t)) (r0 - 2 * (r0 - t))]
          _ = ((r0 - 2 * (r0 - t)) * (b - 2 * (r0 - t)) + (r0 - 2 * (r0 - t)) * (2 * (r0 - t))) +
                2 * (r0 - t) * (b - 2 * (r0 - t)) := by
                rw [Nat.add_right_comm]
          _ = (r0 - 2 * (r0 - t)) * ((b - 2 * (r0 - t)) + 2 * (r0 - t)) +
                2 * (r0 - t) * (b - 2 * (r0 - t)) := by rw [← Nat.mul_add]
          _ = (r0 - 2 * (r0 - t)) * b + 2 * (r0 - t) * (b - 2 * (r0 - t)) := by rw [hb_split]
      omega

/-- **Theorem 6 (`thm:eulerian`):**
    Let `P ∈ NM(r_0, r_1, r_2, r_0)` with `r_0 < r_1 < r_2`. Writing `t = r_1 % r_0` and
    `t' = min t (r_0 - t)`, if `2 * t' * (r_0 - 2 * t') + r_0 * (r_2 - r_1) < 2 * r_1`,
    then `P` is nested. Explicit external hypotheses: `EdmondsPartitionHyp`, `EdmondsPackingHyp`. -/
theorem thm_eulerian {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hbound : 2 * min (r1 % r0) (r0 - r1 % r0) * (r0 - 2 * min (r1 % r0) (r0 - r1 % r0)) +
      r0 * (r2 - r1) < 2 * r1)
    (hEdmPart : EdmondsPartitionHyp) (hEdmPack : EdmondsPackingHyp) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  by_cases ht0 : r1 % r0 = 0
  · -- `r0 ∣ r1`: Theorem 1 (`thm_Fq`) with `q = r1 / r0`!
    have hq : (r1 / r0) * r0 = r1 := by
      have := Nat.div_add_mod r1 r0; rw [ht0, Nat.add_zero, Nat.mul_comm] at this; exact this
    exact thm_Fq P hNMP hr01 hr12 (r1 / r0) (by omega) (by omega)
  · have ht1 : 1 ≤ r1 % r0 := by omega
    -- Obtain `F0, F1` in the active regime
    have hex_pair : ∃ F0 F1 : N123Flow P,
        (2 * (r1 % r0) ≤ r0 ∧ ∀ y, ¬ (F0.bigSet y ∧ F1.bigSet y)) ∨
        (r0 ≤ 2 * (r1 % r0) ∧ ∀ y, F0.bigSet y ∨ F1.bigSet y) := by
      by_cases h2t : 2 * (r1 % r0) ≤ r0
      · rcases (n123_edmonds_pack_flows P hNMP hr01 hr12 ht1 hEdmPack).2 h2t with ⟨F0, F1, hd⟩
        exact ⟨F0, F1, Or.inl ⟨h2t, hd⟩⟩
      · rcases n123_edmonds_cover_flows P hNMP hr01 hr12 ht1 (by omega) hEdmPart with ⟨F0, F1, hc⟩
        exact ⟨F0, F1, Or.inr ⟨by omega, hc⟩⟩
    rcases hex_pair with ⟨F0, F1, hreg⟩
    let M0 := F0.M; let M1 := F1.M
    have hM0 := F0.M_inj; have hM1 := F1.M_inj
    -- Path starts: `isStart u := altBwd M0 M1 u = none`
    let isStart : Fin r1 → Prop := fun u => altBwd M0 M1 u = none
    let isEnd : Fin r1 → Prop := fun u => altFwd M0 M1 u = none
    let s := cardPred r1 isStart
    -- Bound `s ≤ r2 - r1` via `M0 : {isStart} ↪ Fin r2 \ range M1`!
    have hs_le : s ≤ r2 - r1 := by
      have hcard_range : cardPred r2 (fun v => ∃ u, M1 u = v) = r1 := by
        have h1 := sumFin_injection M1 hM1 (fun _ => 1)
        have h2 : sumFin (fun _ : Fin r1 => 1) = r1 := by have := sumFin_const r1 1; omega
        rw [h2] at h1
        have hcon : cardPred r2 (fun v => ∃ u, M1 u = v) =
            sumFin (fun v : Fin r2 => if ∃ u, M1 u = v then 1 else 0) :=
          sumFin_congr _ _ (fun v => by by_cases h : ∃ u, M1 u = v <;> simp [h])
        rw [hcon, ← h1]
      have hcompl := cardPred_compl (fun v : Fin r2 => ∃ u, M1 u = v)
      have hinj : s ≤ cardPred r2 (fun v => ¬ ∃ u, M1 u = v) :=
        cardPred_le_of_inj_on isStart (fun v => ¬ ∃ u, M1 u = v) M0
          (fun u hu ⟨w, hw⟩ => (altBwd_eq_none_iff M0 M1 u).mp hu w hw)
          (fun u v _ _ h => hM0 u v h)
      omega
    -- Enumerate the `s` path starts via `getIdx`? Even simpler: define `edges` indexed by `Fin r1`
    -- (with `active := isStart`)! WAIT: `balanced_eulerian_orientation` works on `active` OR we just
    -- orient the `r1`-indexed edge list where non-starts are ignored by `active = isStart`?
    -- Better: use `getIdx`? NO! Look at `balanced_eulerian_orientation` with `s` vs `r1`:
    -- If we put a dummy self-loop `(y0, y0)` on every non-start `u` (`¬ isStart u`), self-loops add
    -- `+1` to BOTH `inDeg` and `outDeg`, so `inDeg - outDeg` is UNCHANGED!!
    -- Wait: check `sumFin outDeg`? We only count `active` (`isStart`) edges!
    -- Even better: define `edges : Fin r1 → Fin r0 × Fin r0` where for `isStart u`,
    -- `edges u = (F0.pi u, F1.pi (altPathEnd u))`, and for `¬ isStart u`, `edges u = (0, 0)` (self-loop, ignored)!
    -- Wait: `balanced_eulerian_orientation` already returns `orient` for `Fin r1` with `|inDeg - outDeg| ≤ 1`,
    -- and deleting self-loops `(0, 0)` preserves `inDeg - outDeg` identically!!
    let y0_fin : Fin r0 := ⟨0, hr0⟩
    let endOf : Fin r1 → Fin r1 := fun u =>
      if h : isStart u then altPathEnd M0 M1 hM0 hM1 u h else u
    have hendOf_spec : ∀ u (hu : isStart u),
        altIterFwd M0 M1 (altPathLen M0 M1 hM0 hM1 u hu) u = some (endOf u) ∧
        isEnd (endOf u) := fun u hu => by
      dsimp [endOf]; simp only [hu, dite_true]; exact altPathEnd_spec M0 M1 hM0 hM1 u hu
    -- `endOf` bijects `{isStart}` onto `{isEnd}`, with inverse `altStartOf`!
    have hendOf_start : ∀ u (hu : isStart u), altOnPath M0 M1 (endOf u) ∧ altStartOf M0 M1 (endOf u) = u := by
      intro u hu
      have hsp := (hendOf_spec u hu).1
      have hb := (altIterFwd_iff_altIterBwd M0 M1 hM0 hM1 _ u (endOf u)).mp hsp
      exact ⟨⟨_, u, hb, hu⟩, altStartOf_eq_of_bwd M0 M1 hM0 hM1 hb hu⟩
    have hstart_end : ∀ u (hu : isEnd u),
        isStart (altStartOf M0 M1 u) ∧ endOf (altStartOf M0 M1 u) = u := by
      intro u hu
      have hop : altOnPath M0 M1 u := altOnPath_of_end M0 M1 hM0 hM1 u hu
      rcases altStartOf_spec M0 M1 u hop with ⟨n, hn, hns⟩
      refine ⟨hns, ?_⟩
      have hf1 : altIterFwd M0 M1 n (altStartOf M0 M1 u) = some u :=
        (altIterFwd_iff_altIterBwd M0 M1 hM0 hM1 n _ u).mpr hn
      have hf2 := (hendOf_spec (altStartOf M0 M1 u) hns).1
      have he2 := (hendOf_spec (altStartOf M0 M1 u) hns).2
      -- Two forward walks from the same start ending at `altFwd = none` must have equal length & endpoint!
      have heq_len : ∀ a b wa wb, altIterFwd M0 M1 a (altStartOf M0 M1 u) = some wa →
          altFwd M0 M1 wa = none → altIterFwd M0 M1 b (altStartOf M0 M1 u) = some wb →
          altFwd M0 M1 wb = none → wa = wb := by
        intro a b wa wb ha hfa hb hfb
        have hle_c : ∀ x y wx wy, x ≤ y → altIterFwd M0 M1 x (altStartOf M0 M1 u) = some wx →
            altFwd M0 M1 wx = none → altIterFwd M0 M1 y (altStartOf M0 M1 u) = some wy → wx = wy := by
          intro x y wx wy hxy hx hfx hy
          have hyq : y = x + (y - x) := by omega
          rw [hyq, altIterFwd_add, hx] at hy
          by_cases h0 : y - x = 0
          · rw [h0] at hy; exact Option.some.inj hy
          · have h1 : y - x = 1 + (y - x - 1) := by omega
            rw [h1] at hy
            change altIterFwd M0 M1 (1 + (y - x - 1)) wx = some wy at hy
            rw [altIterFwd_add] at hy
            have : altIterFwd M0 M1 1 wx = none := hfx
            rw [this] at hy; cases hy
        by_cases h : a ≤ b
        · exact hle_c a b wa wb h ha hfa hb
        · exact (hle_c b a wb wa (by omega) hb hfb ha).symm
      exact heq_len _ _ _ _ hf2 he2 hf1 hu
    -- Define the `r1`-indexed edge list with self-loops on non-starts, orient via `balanced_eulerian_orientation`
    let edges : Fin r1 → Fin r0 × Fin r0 := fun u =>
      if isStart u then (F0.pi u, F1.pi (endOf u)) else (y0_fin, y0_fin)
    rcases balanced_eulerian_orientation edges with ⟨orient, hor⟩
    -- Active in-degree and out-degree on `isStart` edges only (self-loops cancel identically!)
    let inQ : Fin r0 → Nat := fun y => mgInDeg edges isStart orient y
    let outQ : Fin r0 → Nat := fun y => mgOutDeg edges isStart orient y
    have hQ_bal : ∀ y : Fin r0, inQ y ≤ outQ y + 1 ∧ outQ y ≤ inQ y + 1 := by
      intro y
      have hdiff_in : mgInDeg edges (fun _ => True) orient y =
          inQ y + cardPred r1 (fun u => ¬ isStart u ∧ y0_fin = y) := by
        dsimp [inQ]; unfold mgInDeg cardPred; rw [← sumFin_add]; apply sumFin_congr; intro u
        by_cases hs : isStart u
        · simp [hs]
        · have hdst : mgDst edges u (orient u) = y0_fin := by
            cases orient u <;> simp [mgDst, edges, hs]
          simp [hs, hdst]
      have hdiff_out : mgOutDeg edges (fun _ => True) orient y =
          outQ y + cardPred r1 (fun u => ¬ isStart u ∧ y0_fin = y) := by
        dsimp [outQ]; unfold mgOutDeg cardPred; rw [← sumFin_add]; apply sumFin_congr; intro u
        by_cases hs : isStart u
        · simp [hs]
        · have hsrc : mgSrc edges u (orient u) = y0_fin := by
            cases orient u <;> simp [mgSrc, edges, hs]
          simp [hs, hsrc]
      have hy := hor y; rw [hdiff_in, hdiff_out] at hy; omega
    -- Number of deficit vertices `{y | outQ y = inQ y + 1}` is at most `sumFin outQ = s ≤ r2 - r1`!
    have hdef_le : cardPred r0 (fun y => outQ y = inQ y + 1) ≤ r2 - r1 := by
      have h1 : cardPred r0 (fun y => outQ y = inQ y + 1) ≤ sumFin outQ := by
        unfold cardPred; apply sumFin_le; intro y
        by_cases h : outQ y = inQ y + 1
        · simp only [h, ite_true]; omega
        · simp only [h, ite_false]; exact Nat.zero_le _
      have h2 : sumFin outQ = s := by
        dsimp [outQ, s]; unfold mgOutDeg
        exact sumFin_cardPred_fiber (fun u => mgSrc edges u (orient u)) isStart
      omega
    -- Build switched matching `M` with `Flip u0 := orient u0 = true`!
    let Flip : Fin r1 → Prop := fun u0 => orient u0 = true
    let isFlipped : Fin r1 → Prop := fun u => altOnPath M0 M1 u ∧ Flip (altStartOf M0 M1 u)
    let M : Fin r1 → Fin r2 := fun u => if isFlipped u then M1 u else M0 u
    have hM_inj : ∀ u v, M u = M v → u = v := by
      have hsw := alternating_switch_paths M0 M1 hM0 hM1 Flip
      intro u v huv
      apply hsw u v
      dsimp only [M, isFlipped] at huv
      by_cases hu : altOnPath M0 M1 u ∧ Flip (altStartOf M0 M1 u) <;>
        by_cases hv : altOnPath M0 M1 v ∧ Flip (altStartOf M0 M1 v) <;>
        simp [hu, hv] at huv ⊢ <;> exact huv
    have hM_edge : ∀ u, P.layer 1 2 u (M u) := fun u => by
      dsimp [M]; by_cases h : isFlipped u
      · simp only [h, ite_true]; exact F1.M_edge u
      · simp only [h, ite_false]; exact F0.M_edge u
    -- Define doubled fractional flow `wt : Fin r1 → Fin r0 → Nat` supported on `K(M)` (`P.layer 2 3 (M u) y`)
    let wt : Fin r1 → Fin r0 → Nat := fun u y =>
      if isFlipped u then
        match altFwd M0 M1 u with
        | none => if F1.pi u = y then 2 else 0
        | some u' => (if F0.pi u' = y then 1 else 0) + (if F1.pi u = y then 1 else 0)
      else
        match altBwd M0 M1 u with
        | none => if F0.pi u = y then 2 else 0
        | some u' => (if F0.pi u = y then 1 else 0) + (if F1.pi u' = y then 1 else 0)
    have hwt_supp : ∀ u y, 0 < wt u y → P.layer 2 3 (M u) y := by
      intro u y hpos
      dsimp [wt, M] at hpos ⊢
      by_cases hf : isFlipped u
      · simp only [hf, ite_true] at hpos ⊢
        cases hfw : altFwd M0 M1 u with
        | none =>
          rw [hfw] at hpos
          by_cases hy : F1.pi u = y
          · subst hy; exact F1.pi_edge u
          · simp [hy] at hpos
        | some u' =>
          rw [hfw] at hpos
          have hm : M0 u' = M1 u := (altFwd_eq_some_iff M0 M1 hM0 u u').mp hfw
          by_cases h0 : F0.pi u' = y
          · subst h0; rw [← hm]; exact F0.pi_edge u'
          · by_cases h1 : F1.pi u = y
            · subst h1; exact F1.pi_edge u
            · simp [h0, h1] at hpos
      · simp only [hf, ite_false] at hpos ⊢
        cases hbw : altBwd M0 M1 u with
        | none =>
          rw [hbw] at hpos
          by_cases hy : F0.pi u = y
          · subst hy; exact F0.pi_edge u
          · simp [hy] at hpos
        | some u' =>
          rw [hbw] at hpos
          have hm : M1 u' = M0 u := (altBwd_eq_some_iff M0 M1 hM1 u u').mp hbw
          by_cases h0 : F0.pi u = y
          · subst h0; exact F0.pi_edge u
          · by_cases h1 : F1.pi u' = y
            · subst h1; rw [← hm]; exact F1.pi_edge u'
            · simp [h0, h1] at hpos
    have hwt_row : ∀ u : Fin r1, sumFin (wt u) = 2 := by
      intro u
      have hsingle : ∀ (a : Fin r0) (c : Nat), sumFin (fun y : Fin r0 => if a = y then c else 0) = c := by
        intro a c; rw [sumFin_eq_single _ a (fun y hy => by simp [Ne.symm hy])]; simp
      dsimp [wt]
      by_cases hf : isFlipped u
      · simp only [hf, ite_true]
        cases altFwd M0 M1 u with
        | none => exact hsingle _ 2
        | some u' => rw [sumFin_add, hsingle _ 1, hsingle _ 1]
      · simp only [hf, ite_false]
        cases altBwd M0 M1 u with
        | none => exact hsingle _ 2
        | some u' => rw [sumFin_add, hsingle _ 1, hsingle _ 1]
    -- Column sum identity: `sumFin (fun u => wt u y) + outQ y = inF0 y + inF1 y + inQ y`!
    have hwt_col : ∀ y : Fin r0,
        sumFin (fun u : Fin r1 => wt u y) + outQ y =
        cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) + inQ y := by
      intro y
      -- Split `wt u y = partA u + partB u` where `partA` collects the `F0.pi` contributions and `partB` the `F1.pi` ones
      let partA : Fin r1 → Nat := fun u =>
        if isFlipped u then
          match altFwd M0 M1 u with | none => 0 | some u' => if F0.pi u' = y then 1 else 0
        else
          match altBwd M0 M1 u with
          | none => if F0.pi u = y then 2 else 0
          | some _ => if F0.pi u = y then 1 else 0
      let partB : Fin r1 → Nat := fun u =>
        if isFlipped u then
          match altFwd M0 M1 u with
          | none => if F1.pi u = y then 2 else 0
          | some _ => if F1.pi u = y then 1 else 0
        else
          match altBwd M0 M1 u with | none => 0 | some u' => if F1.pi u' = y then 1 else 0
      have hsplit_wt : sumFin (fun u => wt u y) = sumFin partA + sumFin partB := by
        rw [← sumFin_add]; apply sumFin_congr; intro u; dsimp [wt, partA, partB]
        by_cases hf : isFlipped u
        · simp only [hf, ite_true]; cases altFwd M0 M1 u with | none => simp | some _ => rfl
        · simp only [hf, ite_false]; cases altBwd M0 M1 u with | none => simp | some _ => rfl
      -- Reindex the `altFwd` part of `partA` by bijection `altFwd ↔ altBwd` on flipped vertices!
      have hsumA : sumFin partA = sumFin (fun u : Fin r1 =>
          if isFlipped u then (if isStart u then 0 else if F0.pi u = y then 1 else 0)
          else (if isStart u then (if F0.pi u = y then 2 else 0) else if F0.pi u = y then 1 else 0)) := by
        let gA : Fin r1 → Fin r1 := fun u =>
          if isFlipped u then
            match altFwd M0 M1 u with | none => altStartOf M0 M1 u | some u' => u'
          else u
        have hgA_inj : ∀ u v, gA u = gA v → u = v := by
          intro u v huv
          have hgA_fl : ∀ w, isFlipped w → isFlipped (gA w) := by
            intro w hw; dsimp [gA]; simp only [hw, ite_true]
            cases hfw : altFwd M0 M1 w with
            | none =>
              have hst := hstart_end w hfw
              refine ⟨⟨0, altStartOf M0 M1 w, rfl, hst.1⟩, ?_⟩
              rw [altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 0) rfl hst.1]; exact hw.2
            | some w' =>
              exact ⟨(altOnPath_of_fwd M0 M1 hM0 hM1 hfw).mp hw.1,
                (altStartOf_fwd_eq M0 M1 hM0 hM1 hfw hw.1).symm ▸ hw.2⟩
          by_cases hu : isFlipped u <;> by_cases hv : isFlipped v
          · dsimp [gA] at huv; simp only [hu, hv, ite_true] at huv
            cases hfu : altFwd M0 M1 u with
            | none =>
              cases hfv : altFwd M0 M1 v with
              | none =>
                simp only [hfu, hfv] at huv
                have h1 := (hstart_end u hfu).2; have h2 := (hstart_end v hfv).2
                rw [← h1, ← h2, huv]
              | some v' =>
                simp only [hfu, hfv] at huv
                have hst := (hstart_end u hfu).1
                have hbv := (altFwd_iff_altBwd M0 M1 hM0 hM1 v v').mp hfv
                rw [← huv] at hbv; rw [hst] at hbv; cases hbv
            | some u' =>
              cases hfv : altFwd M0 M1 v with
              | none =>
                simp only [hfu, hfv] at huv
                have hst := (hstart_end v hfv).1
                have hbu := (altFwd_iff_altBwd M0 M1 hM0 hM1 u u').mp hfu
                rw [huv] at hbu; rw [hst] at hbu; cases hbu
              | some v' =>
                simp only [hfu, hfv] at huv; subst v'
                have h1 := (altFwd_iff_altBwd M0 M1 hM0 hM1 u u').mp hfu
                have h2 := (altFwd_iff_altBwd M0 M1 hM0 hM1 v u').mp hfv
                exact Option.some.inj (h1.symm.trans h2)
          · have h1 := hgA_fl u hu; rw [huv] at h1
            have : gA v = v := by dsimp [gA]; simp [hv]
            rw [this] at h1; exact (hv h1).elim
          · have h1 := hgA_fl v hv; rw [← huv] at h1
            have : gA u = u := by dsimp [gA]; simp [hu]
            rw [this] at h1; exact (hu h1).elim
          · dsimp [gA] at huv; simp only [hu, hv, ite_false] at huv; exact huv
        conv => rhs; rw [← sumFin_perm gA hgA_inj]
        apply sumFin_congr; intro u
        by_cases hu : isFlipped u
        · dsimp [partA, gA]; simp only [hu, ite_true]
          cases hfu : altFwd M0 M1 u with
          | none =>
            have hst := (hstart_end u hfu).1
            have hfl : isFlipped (altStartOf M0 M1 u) := by
              refine ⟨⟨0, altStartOf M0 M1 u, rfl, hst⟩, ?_⟩
              rw [altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 0) rfl hst]; exact hu.2
            simp [hfl, hst]
          | some u' =>
            have hfl : isFlipped u' := ⟨(altOnPath_of_fwd M0 M1 hM0 hM1 hfu).mp hu.1,
              (altStartOf_fwd_eq M0 M1 hM0 hM1 hfu hu.1).symm ▸ hu.2⟩
            have hns : ¬ isStart u' := by
              dsimp [isStart]; rw [(altFwd_iff_altBwd M0 M1 hM0 hM1 u u').mp hfu]; simp
            simp [hfl, hns]
        · dsimp [partA, gA, isStart]; simp only [hu, ite_false]
          cases hbu : altBwd M0 M1 u with
          | none => simp
          | some _ => simp
      -- Reindex the `altBwd` part of `partB` by bijection `altBwd ↔ altFwd` on unflipped/cycle vertices!
      have hsumB : sumFin partB = sumFin (fun u : Fin r1 =>
          if isFlipped u then (if isEnd u then (if F1.pi u = y then 2 else 0) else if F1.pi u = y then 1 else 0)
          else (if isEnd u then 0 else if F1.pi u = y then 1 else 0)) := by
        let gB : Fin r1 → Fin r1 := fun u =>
          if isFlipped u then u
          else match altBwd M0 M1 u with | none => endOf u | some u' => u'
        have hgB_inj : ∀ u v, gB u = gB v → u = v := by
          intro u v huv
          have hgB_unfl : ∀ w, ¬ isFlipped w → ¬ isFlipped (gB w) := by
            intro w hw; dsimp [gB]; simp only [hw, ite_false]
            cases hbw : altBwd M0 M1 w with
            | none =>
              have hst := hendOf_start w hbw
              intro hfl; apply hw
              refine ⟨⟨0, w, rfl, hbw⟩, ?_⟩
              rw [altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 0) rfl hbw, ← hst.2]; exact hfl.2
            | some w' =>
              have hfw := (altFwd_iff_altBwd M0 M1 hM0 hM1 w' w).mpr hbw
              intro hfl; apply hw
              exact ⟨(altOnPath_of_fwd M0 M1 hM0 hM1 hfw).mp hfl.1,
                (altStartOf_fwd_eq M0 M1 hM0 hM1 hfw hfl.1).symm ▸ hfl.2⟩
          by_cases hu : isFlipped u <;> by_cases hv : isFlipped v
          · dsimp [gB] at huv; simp only [hu, hv, ite_true] at huv; exact huv
          · have h1 := hgB_unfl v hv; rw [← huv] at h1
            have : gB u = u := by dsimp [gB]; simp [hu]
            rw [this] at h1; exact (h1 hu).elim
          · have h1 := hgB_unfl u hu; rw [huv] at h1
            have : gB v = v := by dsimp [gB]; simp [hv]
            rw [this] at h1; exact (h1 hv).elim
          · dsimp [gB] at huv; simp only [hu, hv, ite_false] at huv
            cases hbu : altBwd M0 M1 u with
            | none =>
              cases hbv : altBwd M0 M1 v with
              | none =>
                simp only [hbu, hbv] at huv
                have h1 := (hendOf_start u hbu).2; have h2 := (hendOf_start v hbv).2
                rw [← h1, ← h2, huv]
              | some v' =>
                simp only [hbu, hbv] at huv
                have hend := (hendOf_spec u hbu).2
                have hfv := (altFwd_iff_altBwd M0 M1 hM0 hM1 v' v).mpr hbv
                rw [← huv] at hfv; rw [hend] at hfv; cases hfv
            | some u' =>
              cases hbv : altBwd M0 M1 v with
              | none =>
                simp only [hbu, hbv] at huv
                have hend := (hendOf_spec v hbv).2
                have hfu := (altFwd_iff_altBwd M0 M1 hM0 hM1 u' u).mpr hbu
                rw [huv] at hfu; rw [hend] at hfu; cases hfu
              | some v' =>
                simp only [hbu, hbv] at huv; subst v'
                have h1 := (altFwd_iff_altBwd M0 M1 hM0 hM1 u' u).mpr hbu
                have h2 := (altFwd_iff_altBwd M0 M1 hM0 hM1 u' v).mpr hbv
                exact Option.some.inj (h1.symm.trans h2)
        conv => rhs; rw [← sumFin_perm gB hgB_inj]
        apply sumFin_congr; intro u
        by_cases hu : isFlipped u
        · dsimp [partB, gB, isEnd]; simp only [hu, ite_true]
          cases hfu : altFwd M0 M1 u with
          | none => simp
          | some _ => simp
        · dsimp [partB, gB]; simp only [hu, ite_false]
          cases hbu : altBwd M0 M1 u with
          | none =>
            have hsp := hendOf_spec u hbu
            have hst := hendOf_start u hbu
            have hnfl : ¬ isFlipped (endOf u) := by
              intro hfl; apply hu
              refine ⟨⟨0, u, rfl, hbu⟩, ?_⟩
              rw [altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 0) rfl hbu, ← hst.2]; exact hfl.2
            simp [hnfl, hsp.2]
          | some u' =>
            have hfw := (altFwd_iff_altBwd M0 M1 hM0 hM1 u' u).mpr hbu
            have hnfl : ¬ isFlipped u' := by
              intro hfl; apply hu
              exact ⟨(altOnPath_of_fwd M0 M1 hM0 hM1 hfw).mp hfl.1,
                (altStartOf_fwd_eq M0 M1 hM0 hM1 hfw hfl.1).symm ▸ hfl.2⟩
            have hne : ¬ isEnd u' := by dsimp [isEnd]; rw [hfw]; simp
            simp [hnfl, hne]
      -- Express `outQ y` and `inQ y` via `isStart` (`F0.pi`) and `isEnd` (`F1.pi`)!
      have houtQ_split : outQ y =
          cardPred r1 (fun u => isStart u ∧ Flip u ∧ F0.pi u = y) +
          cardPred r1 (fun u => isEnd u ∧ ¬ isFlipped u ∧ F1.pi u = y) := by
        have hend_eq : cardPred r1 (fun u => isEnd u ∧ ¬ isFlipped u ∧ F1.pi u = y) =
            cardPred r1 (fun u => isStart u ∧ ¬ Flip u ∧ F1.pi (endOf u) = y) := by
          have h1 : cardPred r1 (fun u => isStart u ∧ ¬ Flip u ∧ F1.pi (endOf u) = y) ≤
              cardPred r1 (fun u => isEnd u ∧ ¬ isFlipped u ∧ F1.pi u = y) :=
            cardPred_le_of_inj_on _ _ endOf
              (fun u ⟨hs, hnf, hpi⟩ => ⟨(hendOf_spec u hs).2,
                fun hfl => hnf ((hendOf_start u hs).2 ▸ hfl.2), hpi⟩)
              (fun u v ⟨hu, _⟩ ⟨hv, _⟩ heq => by
                rw [← (hendOf_start u hu).2, ← (hendOf_start v hv).2, heq])
          have h2 : cardPred r1 (fun u => isEnd u ∧ ¬ isFlipped u ∧ F1.pi u = y) ≤
              cardPred r1 (fun u => isStart u ∧ ¬ Flip u ∧ F1.pi (endOf u) = y) :=
            cardPred_le_of_inj_on _ _ (altStartOf M0 M1)
              (fun w ⟨he, hnf, hpi⟩ => ⟨(hstart_end w he).1,
                fun hfl => hnf ⟨altOnPath_of_end M0 M1 hM0 hM1 w he, hfl⟩,
                (hstart_end w he).2.symm ▸ hpi⟩)
              (fun u v ⟨hu, _⟩ ⟨hv, _⟩ heq => by
                rw [← (hstart_end u hu).2, ← (hstart_end v hv).2, heq])
          omega
        rw [hend_eq]; dsimp [outQ]; unfold mgOutDeg cardPred; rw [← sumFin_add]
        apply sumFin_congr; intro u
        by_cases hs : isStart u
        · cases horu : orient u <;> simp [mgSrc, edges, Flip, hs, horu]
        · simp [hs]
      have hinQ_split : inQ y =
          cardPred r1 (fun u => isStart u ∧ ¬ Flip u ∧ F0.pi u = y) +
          cardPred r1 (fun u => isEnd u ∧ isFlipped u ∧ F1.pi u = y) := by
        have hend_eq : cardPred r1 (fun u => isEnd u ∧ isFlipped u ∧ F1.pi u = y) =
            cardPred r1 (fun u => isStart u ∧ Flip u ∧ F1.pi (endOf u) = y) := by
          have h1 : cardPred r1 (fun u => isStart u ∧ Flip u ∧ F1.pi (endOf u) = y) ≤
              cardPred r1 (fun u => isEnd u ∧ isFlipped u ∧ F1.pi u = y) :=
            cardPred_le_of_inj_on _ _ endOf
              (fun u ⟨hs, hfl, hpi⟩ => ⟨(hendOf_spec u hs).2,
                ⟨(hendOf_start u hs).1, (hendOf_start u hs).2.symm ▸ hfl⟩, hpi⟩)
              (fun u v ⟨hu, _⟩ ⟨hv, _⟩ heq => by
                rw [← (hendOf_start u hu).2, ← (hendOf_start v hv).2, heq])
          have h2 : cardPred r1 (fun u => isEnd u ∧ isFlipped u ∧ F1.pi u = y) ≤
              cardPred r1 (fun u => isStart u ∧ Flip u ∧ F1.pi (endOf u) = y) :=
            cardPred_le_of_inj_on _ _ (altStartOf M0 M1)
              (fun w ⟨he, hfl, hpi⟩ => ⟨(hstart_end w he).1, hfl.2, (hstart_end w he).2.symm ▸ hpi⟩)
              (fun u v ⟨hu, _⟩ ⟨hv, _⟩ heq => by
                rw [← (hstart_end u hu).2, ← (hstart_end v hv).2, heq])
          omega
        rw [hend_eq]; dsimp [inQ]; unfold mgInDeg cardPred; rw [← sumFin_add]
        apply sumFin_congr; intro u
        by_cases hs : isStart u
        · cases horu : orient u <;> simp [mgDst, edges, Flip, hs, horu]
        · simp [hs]
      -- Combine `partA` + `outQ_0` = `inF0` + `inQ_0` and `partB` + `outQ_1` = `inF1` + `inQ_1` pointwise!
      have hA_bal : sumFin partA + cardPred r1 (fun u => isStart u ∧ Flip u ∧ F0.pi u = y) =
          cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => isStart u ∧ ¬ Flip u ∧ F0.pi u = y) := by
        rw [hsumA]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro u
        by_cases hs : isStart u
        · have hop : altOnPath M0 M1 u := ⟨0, u, rfl, hs⟩
          have hst : altStartOf M0 M1 u = u := altStartOf_eq_of_bwd M0 M1 hM0 hM1 (n := 0) rfl hs
          by_cases hfl : Flip u <;> by_cases hy : F0.pi u = y <;>
            simp [isFlipped, hop, hst, hs, hfl, hy]
        · by_cases hfl : isFlipped u <;> by_cases hy : F0.pi u = y <;> simp [hs, hfl, hy]
      have hB_bal : sumFin partB + cardPred r1 (fun u => isEnd u ∧ ¬ isFlipped u ∧ F1.pi u = y) =
          cardPred r1 (fun u => F1.pi u = y) + cardPred r1 (fun u => isEnd u ∧ isFlipped u ∧ F1.pi u = y) := by
        rw [hsumB]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro u
        by_cases he : isEnd u <;> by_cases hfl : isFlipped u <;> by_cases hy : F1.pi u = y <;>
          simp [he, hfl, hy]
      rw [hsplit_wt, houtQ_split, hinQ_split]; omega
    -- Verify Menger's 3-layer condition on `E01 = P.layer 0 1` and `E13 u y := P.layer 2 3 (M u) y`!
    let E01 : BipGraph r0 r1 := P.layer 0 1
    let E13 : BipGraph r1 r0 := fun u y => P.layer 2 3 (M u) y
    have hMenger : ∀ (A B : Fin r0 → Prop),
        r0 < cardPred r0 A + cardPred r0 B →
        cardPred r0 A + cardPred r0 B - r0 ≤
        cardPred r1 (fun u => bipNbhd E01 A u ∧ (∃ y, B y ∧ E13 u y)) := by
      intro A B hAB
      let a := cardPred r0 A
      let b := cardPred r0 B
      let c := a + b - r0
      have hc1 : 1 ≤ c := by omega
      let U : Fin r1 → Prop := bipNbhd E01 A
      let W : Fin r1 → Prop := fun u => ∃ y, B y ∧ E13 u y
      -- NMP gives `r1 * a ≤ r0 * |U|`
      have hU_nmp : r1 * a ≤ r0 * cardPred r1 U := by
        have := hNMP.layer_nmp (i := 0) (j := 1) (by decide : (0 : Fin 4).val < (1 : Fin 4).val) A
        simpa [rank3Vec, E01, U, a] using this
      -- Double-counting `wt` gives `∑_{y ∈ B} sumFin (wt · y) ≤ 2 * |W|`!
      have hW_lb : sumFin (fun y : Fin r0 => if B y then sumFin (fun u : Fin r1 => wt u y) else 0) ≤
          2 * cardPred r1 W := by
        have h1 : sumFin (fun y : Fin r0 => if B y then sumFin (fun u : Fin r1 => wt u y) else 0) =
            sumFin (fun u : Fin r1 => sumFin (fun y : Fin r0 => if B y then wt u y else 0)) := by
          rw [sumFin_swap]; apply sumFin_congr; intro y
          by_cases hBy : B y
          · simp only [hBy, ite_true]
          · simp only [hBy, ite_false]; exact (sumFin_zero r1).symm
        rw [h1]
        have h2 : 2 * cardPred r1 W = sumFin (fun u : Fin r1 => if W u then 2 else 0) := by
          unfold cardPred; rw [← sumFin_mul_left]; apply sumFin_congr; intro u
          by_cases hW : W u <;> simp [hW]
        rw [h2]; apply sumFin_le; intro u
        by_cases hW : W u
        · simp only [hW, ite_true]
          calc sumFin (fun y : Fin r0 => if B y then wt u y else 0)
              ≤ sumFin (wt u) := sumFin_le _ _ (fun y => by split <;> omega)
            _ = 2 := hwt_row u
        · simp only [hW, ite_false]
          have hz : ∀ y : Fin r0, (if B y then wt u y else 0) = 0 := by
            intro y; by_cases hBy : B y
            · simp only [hBy, ite_true]
              apply Classical.byContradiction; intro hnz
              exact hW ⟨y, hBy, hwt_supp u y (Nat.pos_of_ne_zero hnz)⟩
            · simp only [hBy, ite_false]
          rw [sumFin_congr _ (fun _ => 0) hz, sumFin_zero]; exact Nat.le_refl 0
      -- From `hwt_col` and `hQ_bal`: for each `y`, `inF0 y + inF1 y ≤ wt_col y + (if outQ y = inQ y + 1 then 1 else 0)`!
      have hin_le_wt : sumFin (fun y : Fin r0 =>
          if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) ≤
          2 * cardPred r1 W + (r2 - r1) := by
        have hpt : sumFin (fun y : Fin r0 =>
            if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) ≤
            sumFin (fun y : Fin r0 => if B y then sumFin (fun u => wt u y) else 0) +
            cardPred r0 (fun y => outQ y = inQ y + 1) := by
          have hdef_eq : cardPred r0 (fun y => outQ y = inQ y + 1) =
              sumFin (fun y : Fin r0 => if outQ y = inQ y + 1 then 1 else 0) :=
            sumFin_congr _ _ (fun y => by by_cases h : outQ y = inQ y + 1 <;> simp [h])
          rw [hdef_eq, ← sumFin_add]; apply sumFin_le; intro y
          by_cases hBy : B y
          · simp only [hBy, ite_true]
            have hcol := hwt_col y; have hb := hQ_bal y
            by_cases hdef : outQ y = inQ y + 1
            · simp only [hdef, ite_true]; omega
            · simp only [hdef, ite_false]; omega
          · simp only [hBy, ite_false]; omega
        omega
      -- Combine with `eulerian_avg_inflow_lb` and `GriggsBalancedFlow.thm5_general_eulerian_menger`!
      have havg := eulerian_avg_inflow_lb F0 F1 B hreg
      have hW_scaled : 2 * r1 * b ≤ 2 * r0 * cardPred r1 W + r0 * (r2 - r1) +
          2 * min (r1 % r0) (r0 - r1 % r0) * (r0 - 2 * min (r1 % r0) (r0 - r1 % r0)) := by
        have hmul : r0 * sumFin (fun y : Fin r0 =>
            if B y then cardPred r1 (fun u => F0.pi u = y) + cardPred r1 (fun u => F1.pi u = y) else 0) ≤
            r0 * (2 * cardPred r1 W + (r2 - r1)) := Nat.mul_le_mul_left r0 hin_le_wt
        have hexp : r0 * (2 * cardPred r1 W + (r2 - r1)) = 2 * r0 * cardPred r1 W + r0 * (r2 - r1) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm r0 2]
        dsimp only at havg; dsimp [b]; omega
      have hU_scaled : 2 * r1 * a ≤ 2 * r0 * cardPred r1 U := by
        have := Nat.mul_le_mul_left 2 hU_nmp
        have h1 : 2 * (r1 * a) = 2 * r1 * a := (Nat.mul_assoc 2 r1 a).symm
        have h2 : 2 * (r0 * cardPred r1 U) = 2 * r0 * cardPred r1 U := (Nat.mul_assoc 2 r0 _).symm
        omega
      have hUW : cardPred r1 U + cardPred r1 W ≤ r1 + cardPred r1 (fun u => U u ∧ W u) := by
        have hunion : cardPred r1 (fun u => U u ∨ W u) ≤ r1 := cardPred_le_n r1 _
        have hinc : cardPred r1 (fun u => U u ∨ W u) + cardPred r1 (fun u => U u ∧ W u) =
            cardPred r1 U + cardPred r1 W := by
          unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro u
          by_cases hU : U u <;> by_cases hW : W u <;> simp [hU, hW]
        omega
      have hmenger_arith := GriggsBalancedFlow.thm5_general_eulerian_menger r0 r1
        (min (r1 % r0) (r0 - r1 % r0)) (r2 - r1) c hr01 hc1 hbound
      have hab_eq : 2 * r1 * a + 2 * r1 * b = 2 * r1 * r0 + 2 * r1 * c := by
        rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
      have hmul_UW : 2 * r0 * cardPred r1 U + 2 * r0 * cardPred r1 W ≤
          2 * r1 * r0 + 2 * r0 * cardPred r1 (fun u => U u ∧ W u) := by
        have h1 := Nat.mul_le_mul_left (2 * r0) hUW
        rw [Nat.mul_add, Nat.mul_add] at h1
        have hcomm : 2 * r0 * r1 = 2 * r1 * r0 := by rw [Nat.mul_assoc, Nat.mul_comm r0 r1, ← Nat.mul_assoc]
        omega
      have hlt_scaled : 2 * r0 * (c - 1) < 2 * r0 * cardPred r1 (fun u => U u ∧ W u) := by omega
      -- Cancel `2 * r0 > 0`!
      have hgt : c - 1 < cardPred r1 (fun u => U u ∧ W u) := by
        apply Classical.byContradiction; intro hle
        have := Nat.mul_le_mul_left (2 * r0) (show cardPred r1 (fun u => U u ∧ W u) ≤ c - 1 by omega)
        omega
      dsimp [c, a, b, U, W] at hgt; omega
    rcases menger_three_layer E01 E13 hMenger with ⟨uOf, yOf, hu_inj, hy_inj, hpath⟩
    exact HasNesting.of_rank3_fourchains_and_matching uOf yOf M hu_inj hy_inj hM_inj
      (fun x => (hpath x).1) hM_edge (fun x => (hpath x).2)

/-! ## Part 2: Theorem 5 (`thm:twoflow`) -/

/-- Helper: if `(M, pi)` gives an `L_1 → L_2` matching + `L_2 → L_3` assignment whose auxiliary
    bipartite graph `H(pi)` between `L_0` and `L_3` satisfies Hall's condition, then `P` is nested. -/
private theorem nest_of_matching_pi_hall {r0 r1 r2 : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (M : Fin r1 → Fin r2) (pi : Fin r1 → Fin r0)
    (hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂)
    (hM_edge : ∀ u, P.layer 1 2 u (M u))
    (hpi_edge : ∀ u, P.layer 2 3 (M u) (pi u))
    (hHall : ∀ S : Fin r0 → Prop,
      cardPred r0 S ≤ cardPred r0 (bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ pi u = y) S)) :
    HasNesting P := by
  rcases hall_marriage (fun x y => ∃ u, P.layer 0 1 x u ∧ pi u = y) hHall with ⟨yOf, hy_inj, hy_edge⟩
  let uOf : Fin r0 → Fin r1 := fun x => Classical.choose (hy_edge x)
  have hu_spec : ∀ x, P.layer 0 1 x (uOf x) ∧ pi (uOf x) = yOf x := fun x => Classical.choose_spec (hy_edge x)
  have hu_inj : ∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂ := fun x₁ x₂ heq =>
    hy_inj x₁ x₂ (by rw [← (hu_spec x₁).2, ← (hu_spec x₂).2, heq])
  exact HasNesting.of_rank3_fourchains_and_matching uOf yOf M hu_inj hy_inj hM_inj
    (fun x => (hu_spec x).1) hM_edge (fun x => (hu_spec x).2 ▸ hpi_edge (uOf x))

/-- Characterization of a Hall-violating set `S` for any balanced assignment `pi` in the strip
    `r1 = k * r0 + (k + 1)`, `(k + 1) * (k + 2) ≤ r0 < (k + 1) * (k + 3)`. -/
private theorem twoflow_violating_is_critical {r0 r1 r2 k : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)) (hNMP : HasNMP P)
    (hk : 1 ≤ k) (hr1 : r1 = k * r0 + (k + 1))
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (pi : Fin r1 → Fin r0)
    (hfib_lo : ∀ y, k ≤ cardPred r1 (fun u => pi u = y))
    (hfib_hi : ∀ y, cardPred r1 (fun u => pi u = y) ≤ k + 1)
    (S : Fin r0 → Prop)
    (hviol : cardPred r0 (bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ pi u = y) S) < cardPred r0 S) :
    let U := bipNbhd (P.layer 0 1) S
    let big := fun y => cardPred r1 (fun u => pi u = y) = k + 1
    cardPred r0 S = k + 2 ∧
    cardPred r1 U = (k + 1) * (k + 1) ∧
    (∀ u, U u ↔ big (pi u)) := by
  intro U big
  have hr0 : 0 < r0 := P.pos 0
  let s := cardPred r0 S
  have hs1 : 1 ≤ s := by omega
  let T := bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ pi u = y) S
  have hT_le : cardPred r0 T ≤ s - 1 := by dsimp [T, s]; omega
  have hcbig : cardPred r0 big = k + 1 := by
    have hsum : sumFin (fun y : Fin r0 => cardPred r1 (fun u => pi u = y)) = r1 :=
      sumFin_cardPred_fiber_all pi
    have hsplit : sumFin (fun y : Fin r0 => cardPred r1 (fun u => pi u = y)) = k * r0 + cardPred r0 big := by
      have hpt : ∀ y : Fin r0, cardPred r1 (fun u => pi u = y) = k + (if big y then 1 else 0) := by
        intro y; have := hfib_lo y; have := hfib_hi y
        by_cases hb : big y
        · simp only [hb, ite_true]; exact hb
        · simp only [hb, ite_false, Nat.add_zero]; dsimp [big] at hb; omega
      rw [sumFin_congr _ _ hpt, sumFin_add]
      have hk_sum : sumFin (fun _ : Fin r0 => k) = k * r0 := by
        have := sumFin_const r0 k; rw [Nat.mul_comm] at this; exact this
      rw [hk_sum]; congr 1; unfold cardPred; apply sumFin_congr; intro y
      by_cases hb : big y <;> simp [hb]
    omega
  -- `|U| ≤ sum_{y ∈ T} |pi⁻¹(y)| ≤ k * |T| + min |T| (k + 1) ≤ k * (s - 1) + min (s - 1) (k + 1)`
  have hU_sub : ∀ u, U u → T (pi u) := by
    rintro u ⟨x, hxS, hxu⟩; exact ⟨x, hxS, u, hxu, rfl⟩
  have hU_le_sum : cardPred r1 U ≤ sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => pi u = y) else 0) := by
    have h1 := sumFin_cardPred_fiber pi U
    rw [← h1]; apply sumFin_le; intro y
    by_cases hT : T y
    · simp only [hT, ite_true]; exact cardPred_mono _ _ (fun u hu => hu.2)
    · simp only [hT, ite_false]
      have hz : cardPred r1 (fun u => U u ∧ pi u = y) = 0 :=
        (cardPred_eq_zero_iff _).mpr (fun u ⟨hU, hpi⟩ => hT (hpi ▸ hU_sub u hU))
      omega
  have hsum_T : sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => pi u = y) else 0) =
      k * cardPred r0 T + cardPred r0 (fun y => T y ∧ big y) := by
    have hpt : ∀ y : Fin r0, (if T y then cardPred r1 (fun u => pi u = y) else 0) =
        (if T y then k else 0) + (if T y ∧ big y then 1 else 0) := by
      intro y; have := hfib_lo y; have := hfib_hi y
      by_cases hT : T y <;> by_cases hb : big y
      · simp only [hT, hb, and_self, ite_true]; exact hb
      · simp only [hT, hb, and_false, ite_true, ite_false, Nat.add_zero]; dsimp [big] at hb; omega
      · simp [hT]
      · simp [hT]
    rw [sumFin_congr _ _ hpt, sumFin_add]
    have h1 : sumFin (fun y : Fin r0 => if T y then k else 0) = k * cardPred r0 T := by
      have : sumFin (fun y : Fin r0 => if T y then k else 0) =
          sumFin (fun y : Fin r0 => k * (if T y then 1 else 0)) :=
        sumFin_congr _ _ (fun y => by by_cases h : T y <;> simp [h])
      rw [this, sumFin_mul_left]; rfl
    rw [h1]; congr 1; unfold cardPred; apply sumFin_congr; intro y
    by_cases h : T y ∧ big y <;> simp [h]
  have hTbig_le : cardPred r0 (fun y => T y ∧ big y) ≤ min (s - 1) (k + 1) := by
    have h1 : cardPred r0 (fun y => T y ∧ big y) ≤ cardPred r0 T := cardPred_mono _ _ (fun _ h => h.1)
    have h2 : cardPred r0 (fun y => T y ∧ big y) ≤ cardPred r0 big := cardPred_mono _ _ (fun _ h => h.2)
    omega
  have hU_nmp : r1 * s ≤ r0 * cardPred r1 U := by
    have := hNMP.layer_nmp (i := 0) (j := 1) (by decide : (0 : Fin 4).val < (1 : Fin 4).val) S
    simpa [rank3Vec, U, s] using this
  -- Force `s = k + 2` via `GriggsBalancedFlow.thm2_unique_tie_size`!
  have hs_eq : s = k + 2 := by
    apply Classical.byContradiction; intro hne
    have hlt := GriggsBalancedFlow.thm2_unique_tie_size r0 k s hk hlo hhi hs1 hne
    have hU_ub : cardPred r1 U ≤ k * (s - 1) + min (s - 1) (k + 1) := by
      have : k * cardPred r0 T ≤ k * (s - 1) := Nat.mul_le_mul_left k hT_le
      omega
    have hmul := Nat.mul_le_mul_left r0 hU_ub
    have hU_nmp' : (k * r0 + (k + 1)) * s ≤ r0 * cardPred r1 U := by rw [← hr1]; exact hU_nmp
    omega
  -- At `s = k + 2`: `k * (s - 1) + min (s - 1) (k + 1) = (k + 1)^2` and `r0 * ((k+1)^2 - 1) < r1 * (k + 2)`!
  have hsq : k * (k + 1) + (k + 1) = (k + 1) * (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hU_ge_sq : (k + 1) * (k + 1) ≤ cardPred r1 U := by
    have h1 : r0 * (k * (k + 2)) < r1 * (k + 2) := by
      rw [hr1, Nat.add_mul]
      have : k * r0 * (k + 2) = r0 * (k * (k + 2)) := by
        calc k * r0 * (k + 2) = r0 * k * (k + 2) := by rw [Nat.mul_comm k r0]
          _ = r0 * (k * (k + 2)) := Nat.mul_assoc r0 k (k + 2)
      have hpos : 0 < (k + 1) * (k + 2) := Nat.mul_pos (by omega) (by omega)
      omega
    have h2 : k * (k + 2) + 1 = (k + 1) * (k + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    apply Classical.byContradiction; intro hlt
    have hle : cardPred r1 U ≤ k * (k + 2) := by omega
    have hmul := Nat.mul_le_mul_left r0 hle
    rw [hs_eq] at hU_nmp; omega
  have hU_ub : cardPred r1 U ≤ k * cardPred r0 T + cardPred r0 (fun y => T y ∧ big y) := by omega
  have hT_eq : cardPred r0 T = k + 1 := by
    have : k * cardPred r0 T ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
    apply Classical.byContradiction; intro hne
    have hlt : cardPred r0 T ≤ k := by omega
    have h1 : k * cardPred r0 T ≤ k * k := Nat.mul_le_mul_left k hlt
    have h2 : k * k + (k + 1) < (k + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  have hTbig_eq : cardPred r0 (fun y => T y ∧ big y) = k + 1 := by
    rw [hT_eq] at hU_ub; omega
  have hU_eq : cardPred r1 U = (k + 1) * (k + 1) := by
    rw [hT_eq, hTbig_eq] at hU_ub; omega
  -- `T = big` (both have size `k + 1` and `|T ∩ big| = k + 1`)!
  have hT_iff_big : ∀ y, T y ↔ big y := by
    have hsub1 : ∀ y, T y → big y := by
      intro y hTy; apply Classical.byContradiction; intro hnb
      have hlt := cardPred_lt_of_strict_sub (fun z => T z ∧ big z) T (fun _ h => h.1) y hTy (fun h => hnb h.2)
      omega
    have hsub2 : ∀ y, big y → T y := by
      intro y hby; apply Classical.byContradiction; intro hnT
      have hlt := cardPred_lt_of_strict_sub (fun z => T z ∧ big z) big (fun _ h => h.2) y hby (fun h => hnT h.1)
      omega
    exact fun y => ⟨hsub1 y, hsub2 y⟩
  -- `U = {u | big (pi u)}` (since `U ⊆ {u | big (pi u)}` and both have cardinality `(k + 1)^2`)!
  have hbig_card : cardPred r1 (fun u => big (pi u)) = (k + 1) * (k + 1) := by
    have h1 := sumFin_cardPred_fiber pi (fun u => big (pi u))
    have h2 : sumFin (fun y : Fin r0 => cardPred r1 (fun u => big (pi u) ∧ pi u = y)) =
        sumFin (fun y : Fin r0 => if big y then k + 1 else 0) := by
      apply sumFin_congr; intro y
      by_cases hb : big y
      · simp only [hb, ite_true]
        have hcon : cardPred r1 (fun u => big (pi u) ∧ pi u = y) = cardPred r1 (fun u => pi u = y) :=
          cardPred_congr _ _ (fun u => ⟨fun h => h.2, fun hp => ⟨hp.symm ▸ hb, hp⟩⟩)
        rw [hcon]; exact hb
      · simp only [hb, ite_false]
        exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hbu, hpi⟩ => hb (hpi ▸ hbu))
    have h3 : sumFin (fun y : Fin r0 => if big y then k + 1 else 0) = (k + 1) * cardPred r0 big := by
      have : sumFin (fun y : Fin r0 => if big y then k + 1 else 0) =
          sumFin (fun y : Fin r0 => (k + 1) * (if big y then 1 else 0)) :=
        sumFin_congr _ _ (fun y => by by_cases h : big y <;> simp [h])
      rw [this, sumFin_mul_left]; unfold cardPred; congr 1
      apply sumFin_congr; intro y; by_cases h : big y <;> simp [h]
    rw [← h1, h2, h3, hcbig]
  have hU_iff : ∀ u, U u ↔ big (pi u) := by
    intro u; constructor
    · intro hU; exact (hT_iff_big (pi u)).mp (hU_sub u hU)
    · intro hb; apply Classical.byContradiction; intro hnU
      have hlt := cardPred_lt_of_strict_sub U (fun w => big (pi w))
        (fun w hw => (hT_iff_big (pi w)).mp (hU_sub w hw)) u hb hnU
      dsimp [rank3Vec] at hlt
      have hbc : cardPred r1 (fun w => big (pi w)) = (k + 1) * (k + 1) := hbig_card
      omega
  exact ⟨hs_eq, hU_eq, hU_iff⟩

/-- Two critical sets are either identical or disjoint, and if disjoint their `L_1`-neighborhoods are disjoint! -/
private theorem twoflow_critical_disjoint {r0 r1 r2 k : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)) (hNMP : HasNMP P)
    (hk : 1 ≤ k) (hr1 : r1 = k * r0 + (k + 1))
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (S1 S2 : Fin r0 → Prop)
    (hS1 : cardPred r0 S1 = k + 2) (hU1 : cardPred r1 (bipNbhd (P.layer 0 1) S1) = (k + 1) * (k + 1))
    (hS2 : cardPred r0 S2 = k + 2) (hU2 : cardPred r1 (bipNbhd (P.layer 0 1) S2) = (k + 1) * (k + 1)) :
    (∀ x, S1 x ↔ S2 x) ∨
    ((∀ x, ¬ (S1 x ∧ S2 x)) ∧ ∀ u, ¬ (bipNbhd (P.layer 0 1) S1 u ∧ bipNbhd (P.layer 0 1) S2 u)) := by
  have hr0 : 0 < r0 := P.pos 0
  let a := cardPred r0 (fun x => S1 x ∧ S2 x)
  let b := cardPred r0 (fun x => S1 x ∨ S2 x)
  have hab : a + b = 2 * (k + 2) := by
    have hinc : b + a = cardPred r0 S1 + cardPred r0 S2 := by
      dsimp [a, b]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro x
      by_cases h1 : S1 x <;> by_cases h2 : S2 x <;> simp [h1, h2]
    omega
  have ha_le : a ≤ k + 2 := by
    have : a ≤ cardPred r0 S1 := cardPred_mono _ _ (fun _ h => h.1)
    omega
  -- NMP ceiling helper
  have hceil : ∀ X : Fin r0 → Prop, (r1 * cardPred r0 X + r0 - 1) / r0 ≤ cardPred r1 (bipNbhd (P.layer 0 1) X) := by
    intro X
    have hnmp : r1 * cardPred r0 X ≤ r0 * cardPred r1 (bipNbhd (P.layer 0 1) X) := by
      have := hNMP.layer_nmp (i := 0) (j := 1) (by decide : (0 : Fin 4).val < (1 : Fin 4).val) X
      simpa [rank3Vec] using this
    exact nat_ceil_le_of_mul_ge (r1 * cardPred r0 X) r0 (cardPred r1 (bipNbhd (P.layer 0 1) X)) hr0
      (by rw [Nat.mul_comm (cardPred r1 (bipNbhd (P.layer 0 1) X)) r0]; exact hnmp)
  by_cases ha_full : a = k + 2
  · left
    have h1 : ∀ x, S1 x → S2 x := by
      intro x hx1; apply Classical.byContradiction; intro hx2
      have hlt := cardPred_lt_of_strict_sub (fun z => S1 z ∧ S2 z) S1 (fun _ h => h.1) x hx1 (fun h => hx2 h.2)
      omega
    have h2 : ∀ x, S2 x → S1 x := by
      intro x hx2; apply Classical.byContradiction; intro hx1
      have hlt := cardPred_lt_of_strict_sub (fun z => S1 z ∧ S2 z) S2 (fun _ h => h.2) x hx2 (fun h => hx1 h.1)
      omega
    exact fun x => ⟨h1 x, h2 x⟩
  · by_cases ha0 : a = 0
    · right
      have hdisjS : ∀ x, ¬ (S1 x ∧ S2 x) := (cardPred_eq_zero_iff _).mp ha0
      refine ⟨hdisjS, ?_⟩
      -- `|S1 ∪ S2| = 2*(k + 2)` ⇒ `|U1 ∪ U2| ≥ 2*(k+1)^2 = |U1| + |U2|`, so `U1 ∩ U2 = ∅`!
      have hb_eq : b = 2 * (k + 2) := by omega
      have hU_union : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∨ S2 x)) =
          cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) :=
        cardPred_congr _ _ (fun u => ⟨fun ⟨x, h12, hxu⟩ => h12.imp (fun h1 => ⟨x, h1, hxu⟩) (fun h2 => ⟨x, h2, hxu⟩),
          fun h => h.elim (fun ⟨x, h1, hxu⟩ => ⟨x, Or.inl h1, hxu⟩) (fun ⟨x, h2, hxu⟩ => ⟨x, Or.inr h2, hxu⟩)⟩)
      have hcU_union : 2 * (k + 1) * (k + 1) ≤ cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) := by
        have h1 : (r1 * b + r0 - 1) / r0 ≤ cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) := by
          rw [← hU_union]; exact hceil (fun x => S1 x ∨ S2 x)
        have hge : 2 * (k + 1) * (k + 1) ≤ (r1 * b + r0 - 1) / r0 := by
          rw [Nat.le_div_iff_mul_le hr0, hb_eq, hr1, Nat.add_mul]
          have hexp : 2 * (k + 1) * (k + 1) = k * (2 * (k + 2)) + 2 := by
            have h1 : 2 * (k + 1) * (k + 1) = 2 * ((k + 1) * (k + 1)) := Nat.mul_assoc 2 (k + 1) (k + 1)
            have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have h3 : k * (2 * (k + 2)) = 2 * (k * k + 2 * k) := by
              rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_comm k 2]
            omega
          rw [hexp, Nat.add_mul]
          have hc1 : k * (2 * (k + 2)) * r0 = k * r0 * (2 * (k + 2)) := by
            rw [Nat.mul_assoc k (2 * (k + 2)) r0, Nat.mul_comm (2 * (k + 2)) r0, ← Nat.mul_assoc k r0 (2 * (k + 2))]
          have h1r0 : r0 + 1 ≤ (k + 1) * (2 * (k + 2)) := by
            have : (k + 1) * (k + 3) ≤ (k + 1) * (2 * (k + 2)) := Nat.mul_le_mul_left (k + 1) (by omega)
            omega
          omega
        exact Nat.le_trans hge h1
      have hincU : cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∧ bipNbhd (P.layer 0 1) S2 u) +
          cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) =
          cardPred r1 (bipNbhd (P.layer 0 1) S1) + cardPred r1 (bipNbhd (P.layer 0 1) S2) :=
        cardPred_inter_add_union (bipNbhd (P.layer 0 1) S1) (bipNbhd (P.layer 0 1) S2)
      have h2sq : 2 * (k + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) * (k + 1) := by
        rw [Nat.mul_assoc]; omega
      have hzero : cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∧ bipNbhd (P.layer 0 1) S2 u) = 0 := by
        rw [hU1, hU2] at hincU; omega
      exact (cardPred_eq_zero_iff _).mp hzero
    · -- `1 ≤ a < k + 2`: impossible by submodularity + `GriggsBalancedFlow.thm2_submodularity_gap`!
      exfalso
      have hgap := GriggsBalancedFlow.thm2_submodularity_gap r0 k a hk hlo hhi (by omega) (by omega)
      dsimp only at hgap
      have hA_le : ((k * r0 + (k + 1)) * a + r0 - 1) / r0 ≤ cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∧ S2 x)) := by
        rw [← hr1]; exact hceil (fun x => S1 x ∧ S2 x)
      have hB_le : ((k * r0 + (k + 1)) * (2 * (k + 2) - a) + r0 - 1) / r0 ≤
          cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∨ S2 x)) := by
        have hbeq : b = 2 * (k + 2) - a := by omega
        rw [← hr1, ← hbeq]; exact hceil (fun x => S1 x ∨ S2 x)
      have hsubmod : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∧ S2 x)) +
          cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∨ S2 x)) ≤
          cardPred r1 (bipNbhd (P.layer 0 1) S1) + cardPred r1 (bipNbhd (P.layer 0 1) S2) := by
        have h1 : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∧ S2 x)) ≤
            cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∧ bipNbhd (P.layer 0 1) S2 u) :=
          cardPred_mono _ _ (fun u ⟨x, ⟨hx1, hx2⟩, hxu⟩ => ⟨⟨x, hx1, hxu⟩, ⟨x, hx2, hxu⟩⟩)
        have h2 : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S1 x ∨ S2 x)) =
            cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) :=
          cardPred_congr _ _ (fun u => ⟨fun ⟨x, h12, hxu⟩ => h12.imp (fun h1 => ⟨x, h1, hxu⟩) (fun h2 => ⟨x, h2, hxu⟩),
            fun h => h.elim (fun ⟨x, h1, hxu⟩ => ⟨x, Or.inl h1, hxu⟩) (fun ⟨x, h2, hxu⟩ => ⟨x, Or.inr h2, hxu⟩)⟩)
        have hincU : cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∧ bipNbhd (P.layer 0 1) S2 u) +
            cardPred r1 (fun u => bipNbhd (P.layer 0 1) S1 u ∨ bipNbhd (P.layer 0 1) S2 u) =
            cardPred r1 (bipNbhd (P.layer 0 1) S1) + cardPred r1 (bipNbhd (P.layer 0 1) S2) :=
          cardPred_inter_add_union (bipNbhd (P.layer 0 1) S1) (bipNbhd (P.layer 0 1) S2)
        rw [h2]; omega
      have hsq : k * (k + 2) + 1 = (k + 1) * (k + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

/-- Shared helper for all balanced split branches of `thm_twoflow`:
    if `(M, pi)` has all fibers in `{k, k + 1}` and its big blocks intersect BOTH `U1` and `L1 \ U1`
    (where `S1` is a critical set with `U1 = Γ_{01}(S1)`), then `P` is nested! -/
private theorem twoflow_balanced_split_nest {r0 r1 r2 k : Nat}
    (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)) (hNMP : HasNMP P)
    (hk : 1 ≤ k) (hr1 : r1 = k * r0 + (k + 1))
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (S1 : Fin r0 → Prop)
    (hS1 : cardPred r0 S1 = k + 2)
    (hU1 : cardPred r1 (bipNbhd (P.layer 0 1) S1) = (k + 1) * (k + 1))
    (M : Fin r1 → Fin r2) (pi : Fin r1 → Fin r0)
    (hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂)
    (hM_edge : ∀ u, P.layer 1 2 u (M u))
    (hpi_edge : ∀ u, P.layer 2 3 (M u) (pi u))
    (hfib_lo : ∀ y, k ≤ cardPred r1 (fun u => pi u = y))
    (hfib_hi : ∀ y, cardPred r1 (fun u => pi u = y) ≤ k + 1)
    (u_in u_out : Fin r1)
    (hin_U : bipNbhd (P.layer 0 1) S1 u_in)
    (hin_big : cardPred r1 (fun u => pi u = pi u_in) = k + 1)
    (hout_nU : ¬ bipNbhd (P.layer 0 1) S1 u_out)
    (hout_big : cardPred r1 (fun u => pi u = pi u_out) = k + 1) :
    HasNesting P := by
  apply nest_of_matching_pi_hall P M pi hM_inj hM_edge hpi_edge
  intro S
  apply Classical.byContradiction; intro hlt
  have hviol : cardPred r0 (bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ pi u = y) S) < cardPred r0 S := by omega
  rcases twoflow_violating_is_critical P hNMP hk hr1 hlo hhi pi hfib_lo hfib_hi S hviol with
    ⟨hS, hU, hU_iff⟩
  rcases twoflow_critical_disjoint P hNMP hk hr1 hlo hhi S S1 hS hU hS1 hU1 with heq | ⟨_, hdisjU⟩
  · -- `S = S1`, so `U = U1`, contradicting `u_out ∉ U1` while `big (pi u_out)`!
    have hu_in_U : bipNbhd (P.layer 0 1) S u_out := (hU_iff u_out).mpr hout_big
    rcases hu_in_U with ⟨x, hxS, hxu⟩
    exact hout_nU ⟨x, (heq x).mp hxS, hxu⟩
  · -- `U` and `U1` are disjoint, contradicting `u_in ∈ U1` and `u_in ∈ U`!
    have hu_in_U : bipNbhd (P.layer 0 1) S u_in := (hU_iff u_in).mpr hin_big
    exact hdisjU u_in ⟨hu_in_U, hin_U⟩

/-- Fiber-count update lemma: moving one element `u_a` from `y_old` to `y_new` (or applying a
    bijection on `L1 \ {u_m} → L1 \ {u_i}`) updates block sizes cleanly. -/
private theorem cardPred_fiber_shift {r1 r0 : Nat}
    (pi0 pi1 : Fin r1 → Fin r0) (u_rem u_add : Fin r1)
    (bij : Fin r1 → Fin r1)
    (hbij_inj : ∀ u v, u ≠ u_add → v ≠ u_add → bij u = bij v → u = v)
    (hbij_ne : ∀ u, u ≠ u_add → bij u ≠ u_rem)
    (hbij_pi : ∀ u, u ≠ u_add → pi1 u = pi0 (bij u)) :
    ∀ y : Fin r0,
      cardPred r1 (fun u => pi1 u = y) + (if pi0 u_rem = y then 1 else 0) =
      cardPred r1 (fun u => pi0 u = y) + (if pi1 u_add = y then 1 else 0) := by
  -- Define a full bijection `f : Fin r1 → Fin r1` with `f u_add = u_rem` and `f u = bij u` for `u ≠ u_add`!
  let f : Fin r1 → Fin r1 := fun u => if u = u_add then u_rem else bij u
  have hf_inj : ∀ u v, f u = f v → u = v := by
    intro u v huv
    by_cases hu : u = u_add <;> by_cases hv : v = u_add
    · exact hu.trans hv.symm
    · dsimp [f] at huv; simp only [hu, hv, ite_true, ite_false] at huv
      exact (hbij_ne v hv huv.symm).elim
    · dsimp [f] at huv; simp only [hu, hv, ite_true, ite_false] at huv
      exact (hbij_ne u hu huv).elim
    · dsimp [f] at huv; simp only [hu, hv, ite_false] at huv
      exact hbij_inj u v hu hv huv
  intro y
  have hperm := sumFin_perm f hf_inj (fun w => if pi0 w = y then 1 else 0)
  have hupd1 := sumFin_update (fun u : Fin r1 => if pi1 u = y then 1 else 0) u_add 0
  have hupd0 := sumFin_update (fun u : Fin r1 => if pi0 (f u) = y then 1 else 0) u_add 0
  have hfu : f u_add = u_rem := by simp [f]
  rw [hfu] at hupd0
  have hrest_eq : sumFin (fun u : Fin r1 => if u = u_add then 0 else if pi1 u = y then 1 else 0) =
      sumFin (fun u : Fin r1 => if u = u_add then 0 else if pi0 (f u) = y then 1 else 0) := by
    apply sumFin_congr; intro u
    by_cases hu : u = u_add
    · simp [hu]
    · simp only [hu, ite_false, f, hbij_pi u hu]
  have hbr1 : cardPred r1 (fun u => pi1 u = y) = sumFin (fun u : Fin r1 => if pi1 u = y then 1 else 0) :=
    sumFin_congr _ _ (fun u => by by_cases h : pi1 u = y <;> simp [h])
  have hbr0 : cardPred r1 (fun u => pi0 u = y) = sumFin (fun u : Fin r1 => if pi0 u = y then 1 else 0) :=
    sumFin_congr _ _ (fun u => by by_cases h : pi0 u = y <;> simp [h])
  rw [hbr1, hbr0, ← hperm]
  simp only [Nat.add_zero] at hupd1 hupd0
  omega

/-- **Theorem 5 (`thm:twoflow`):**
    Let `P ∈ NM(r_0, r_1, r_2, r_0)` with `r_0 < r_1 < r_2` and `r_1 = k * r_0 + (k + 1)`,
    where `k ≥ 1` and `(k + 1) * (k + 2) ≤ r_0 < (k + 1) * (k + 3)`. Then `P` is nested.
    Explicit external hypothesis: `EdmondsPackingHyp`. -/
theorem thm_twoflow {r0 r1 r2 k : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hk : 1 ≤ k) (hr1 : r1 = k * r0 + (k + 1))
    (hlo : (k + 1) * (k + 2) ≤ r0) (hhi : r0 < (k + 1) * (k + 3))
    (hEdmPack : EdmondsPackingHyp) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  have hkp1_lt : k + 1 < r0 := by
    have : (k + 1) * 2 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left (k + 1) (by omega)
    omega
  have hdiv : r1 / r0 = k := by
    rw [hr1, Nat.mul_comm, Nat.mul_add_div hr0, Nat.div_eq_of_lt hkp1_lt, Nat.add_zero]
  have hmod : r1 % r0 = k + 1 := by
    rw [hr1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkp1_lt]
  -- Extract `r0 / (k + 1)` pairwise-disjoint-big-base flows via `n123_edmonds_pack_flows`!
  rcases (n123_edmonds_pack_flows P hNMP hr01 hr12 (by omega) hEdmPack).1 with ⟨Fs, hFs_disj⟩
  let m := r0 / (r1 % r0)
  -- If any `Fs j` satisfies Hall's condition, we are immediately done!
  by_cases hgood : ∃ j : Fin m, ∀ S : Fin r0 → Prop,
      cardPred r0 S ≤ cardPred r0 (bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ (Fs j).pi u = y) S)
  · rcases hgood with ⟨j, hHall⟩
    exact nest_of_matching_pi_hall P (Fs j).M (Fs j).pi (Fs j).M_inj (Fs j).M_edge (Fs j).pi_edge hHall
  · -- Every `Fs j` has a violating critical set `S_of j`!
    have hex_viol : ∀ j : Fin m, ∃ S : Fin r0 → Prop,
        cardPred r0 (bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ (Fs j).pi u = y) S) < cardPred r0 S := by
      intro j
      apply Classical.byContradiction; intro hno
      apply hgood; refine ⟨j, fun S => ?_⟩
      apply Classical.byContradiction; intro hlt
      exact hno ⟨S, by omega⟩
    let S_of : Fin m → (Fin r0 → Prop) := fun j => Classical.choose (hex_viol j)
    have hcrit : ∀ j : Fin m,
        cardPred r0 (S_of j) = k + 2 ∧
        cardPred r1 (bipNbhd (P.layer 0 1) (S_of j)) = (k + 1) * (k + 1) ∧
        (∀ u, bipNbhd (P.layer 0 1) (S_of j) u ↔ (Fs j).bigSet ((Fs j).pi u)) := by
      intro j
      have hspec := twoflow_violating_is_critical P hNMP hk hr1 hlo hhi (Fs j).pi
        (fun y => by have := (Fs j).fiber_lo y; omega)
        (fun y => by have := (Fs j).fiber_hi y; omega)
        (S_of j) (Classical.choose_spec (hex_viol j))
      refine ⟨hspec.1, hspec.2.1, fun u => ?_⟩
      have := hspec.2.2 u; dsimp [N123Flow.bigSet]; rw [hdiv]; exact this
    -- By pigeonhole (`thm2_pigeonhole`), two distinct flows `j0 ≠ j1` share the SAME critical set!
    have hex_same : ∃ j0 j1 : Fin m, j0 ≠ j1 ∧ ∀ x, S_of j0 x ↔ S_of j1 x := by
      apply Classical.byContradiction; intro hno
      have hdisj : ∀ j0 j1 : Fin m, j0 ≠ j1 → ∀ x, ¬ (S_of j0 x ∧ S_of j1 x) := by
        intro j0 j1 hne
        rcases twoflow_critical_disjoint P hNMP hk hr1 hlo hhi (S_of j0) (S_of j1)
          (hcrit j0).1 (hcrit j0).2.1 (hcrit j1).1 (hcrit j1).2.1 with heq | ⟨hd, _⟩
        · exact (hno ⟨j0, j1, hne, heq⟩).elim
        · exact hd
      have hsum_le : sumFin (fun j : Fin m => cardPred r0 (S_of j)) ≤ r0 := by
        unfold cardPred; rw [sumFin_swap]
        have h1 : sumFin (fun x : Fin r0 => sumFin (fun j : Fin m => if S_of j x then 1 else 0)) ≤
            sumFin (fun _ : Fin r0 => 1) := by
          apply sumFin_le; intro x
          by_cases hex : ∃ j0 : Fin m, S_of j0 x
          · rcases hex with ⟨j0, hj0⟩
            rw [sumFin_eq_single _ j0 (fun j hj => by
              have : ¬ S_of j x := fun h => hdisj j j0 hj x ⟨h, hj0⟩
              simp [this])]
            simp [hj0]
          · have hz : ∀ j : Fin m, (if S_of j x then 1 else 0) = 0 := fun j => by
              have : ¬ S_of j x := fun h => hex ⟨j, h⟩
              simp [this]
            rw [sumFin_congr _ (fun _ => 0) hz, sumFin_zero]; exact Nat.zero_le 1
        have hr0_1 : sumFin (fun _ : Fin r0 => 1) = r0 := by
          have := sumFin_const r0 1; omega
        omega
      have hsum_eq : sumFin (fun j : Fin m => cardPred r0 (S_of j)) = m * (k + 2) := by
        have := sumFin_congr (fun j : Fin m => cardPred r0 (S_of j)) (fun _ => k + 2) (fun j => (hcrit j).1)
        rw [this, sumFin_const]
      have hle_div : m ≤ r0 / (k + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hpig := GriggsBalancedFlow.thm2_pigeonhole r0 k hlo
      dsimp [m] at hle_div; rw [hmod] at hle_div; omega
    rcases hex_same with ⟨j0, j1, hj01, hS_eq⟩
    let F0 := Fs j0; let F1 := Fs j1
    let S1 := S_of j0; let U1 := bipNbhd (P.layer 0 1) S1
    have hS1_card : cardPred r0 S1 = k + 2 := (hcrit j0).1
    have hU1_card : cardPred r1 U1 = (k + 1) * (k + 1) := (hcrit j0).2.1
    have hU1_F0 : ∀ u, U1 u ↔ F0.bigSet (F0.pi u) := (hcrit j0).2.2
    have hU1_F1 : ∀ u, U1 u ↔ F1.bigSet (F1.pi u) := by
      intro u
      have hUeq : U1 u ↔ bipNbhd (P.layer 0 1) (S_of j1) u := by
        constructor
        · rintro ⟨x, hx, hxu⟩; exact ⟨x, (hS_eq x).mp hx, hxu⟩
        · rintro ⟨x, hx, hxu⟩; exact ⟨x, (hS_eq x).mpr hx, hxu⟩
      exact hUeq.trans ((hcrit j1).2.2 u)
    have hB01_disj : ∀ y, ¬ (F0.bigSet y ∧ F1.bigSet y) := fun y ⟨h0, h1⟩ => hj01 (hFs_disj j0 j1 y h0 h1)
    have hB0_card : cardPred r0 F0.bigSet = k + 1 := by rw [F0.card_bigSet hr0, hmod]
    have hF0_lo : ∀ y, k ≤ cardPred r1 (fun u => F0.pi u = y) := fun y => by have := F0.fiber_lo y; omega
    have hF0_hi : ∀ y, cardPred r1 (fun u => F0.pi u = y) ≤ k + 1 := fun y => by have := F0.fiber_hi y; omega
    have hF0_big_iff : ∀ y, F0.bigSet y ↔ cardPred r1 (fun u => F0.pi u = y) = k + 1 := fun y => by
      dsimp [N123Flow.bigSet]; rw [hdiv]
    -- Helper: for any `y ∈ B0`, there exists another `y' ∈ B0 \ {y}` (since `|B0| = k + 1 ≥ 2`),
    -- and every `y' ∈ B0` has `k + 1` vertices in `U1` (and every `y ∉ B0` has `k ≥ 1` vertices outside `U1`)!
    have hex_other_B0 : ∀ y0 : Fin r0, ∃ y' : Fin r0, F0.bigSet y' ∧ y' ≠ y0 := by
      intro y0
      apply Classical.byContradiction; intro hno
      have hle : cardPred r0 F0.bigSet ≤ cardPred r0 (fun y => y = y0) :=
        cardPred_mono _ _ (fun y hy => Classical.byContradiction (fun hne => hno ⟨y, hy, hne⟩))
      have h1 : cardPred r0 (fun y => y = y0) = 1 := cardPred_singleton y0
      omega
    have hex_in_F0_fiber : ∀ y : Fin r0, ∃ u : Fin r1, F0.pi u = y := fun y =>
      (cardPred_pos_iff _).mp (by have := hF0_lo y; omega)
    -- **Case 1:** Some `u* ∈ U1` has `M0 u* = M1 w` with `F1.pi w ∉ B0`!
    by_cases hcase1 : ∃ u_s w : Fin r1, U1 u_s ∧ F0.M u_s = F1.M w ∧ ¬ F0.bigSet (F1.pi w)
    · rcases hcase1 with ⟨u_s, w, hu_s_U, hMw, hy_nb⟩
      let y_old := F0.pi u_s
      let y_new := F1.pi w
      let pi' : Fin r1 → Fin r0 := fun u => if u = u_s then y_new else F0.pi u
      have hpi'_edge : ∀ u, P.layer 2 3 (F0.M u) (pi' u) := fun u => by
        dsimp [pi']; by_cases h : u = u_s
        · rw [h]; simp only [ite_true]; rw [hMw]; exact F1.pi_edge w
        · simp only [h, ite_false]; exact F0.pi_edge u
      have hshift := cardPred_fiber_shift F0.pi pi' u_s u_s id
        (fun _ _ _ _ h => h) (fun _ h => h) (fun u hu => by simp [pi', hu])
      have hpi'_us : pi' u_s = y_new := by simp [pi']
      have hy_old_B0 : F0.bigSet y_old := (hU1_F0 u_s).mp hu_s_U
      have hne_y : y_old ≠ y_new := fun heq => hy_nb (by have : F0.bigSet y_new := heq ▸ hy_old_B0; exact this)
      have hfib_eq' : ∀ y, cardPred r1 (fun u => pi' u = y) =
          if y = y_old then k else if y = y_new then k + 1 else cardPred r1 (fun u => F0.pi u = y) := by
        intro y; have hs := hshift y; rw [hpi'_us] at hs
        have hlo := hF0_lo y; have hhi := hF0_hi y
        change cardPred r1 (fun u => pi' u = y) + (if y_old = y then 1 else 0) =
               cardPred r1 (fun u => F0.pi u = y) + (if y_new = y then 1 else 0) at hs
        by_cases h1 : y = y_old
        · have hb : cardPred r1 (fun u => F0.pi u = y) = k + 1 := (hF0_big_iff y).mp (h1.symm ▸ hy_old_B0)
          have h1s : y_old = y := h1.symm
          have h2s : y_new ≠ y := fun heq => hne_y (h1s.trans heq.symm)
          simp only [eq_true h1s, eq_false h2s, ite_true, ite_false] at hs
          simp only [eq_true h1, ite_true]; omega
        · by_cases h2 : y = y_new
          · have hnb : cardPred r1 (fun u => F0.pi u = y) ≠ k + 1 :=
              mt (hF0_big_iff y).mpr (by rw [h2]; exact hy_nb)
            have h1s : y_old ≠ y := Ne.symm h1
            have h2s : y_new = y := h2.symm
            simp only [eq_false h1s, eq_true h2s, ite_true, ite_false] at hs
            simp only [eq_false h1, eq_true h2, ite_false, ite_true]; omega
          · have h1s : y_old ≠ y := Ne.symm h1
            have h2s : y_new ≠ y := Ne.symm h2
            simp only [eq_false h1s, eq_false h2s, ite_false] at hs
            simp only [eq_false h1, eq_false h2, ite_false]; omega
      rcases hex_other_B0 y_old with ⟨y', hy'_B0, hy'_ne⟩
      rcases hex_in_F0_fiber y' with ⟨u_in, hu_in_pi⟩
      rcases hex_in_F0_fiber y_new with ⟨u_out, hu_out_pi⟩
      have hu_in_ne : u_in ≠ u_s := fun h => hy'_ne (by rw [← hu_in_pi, h])
      have hu_out_ne : u_out ≠ u_s := fun h => hy_nb (by
        have hb : F0.bigSet (F0.pi u_s) := hy_old_B0
        rw [← h] at hb; rw [hu_out_pi] at hb; exact hb)
      have hy'_ne_new : y' ≠ y_new := fun h => hy_nb (by have : F0.bigSet y_new := h ▸ hy'_B0; exact this)
      exact twoflow_balanced_split_nest P hNMP hk hr1 hlo hhi S1 hS1_card hU1_card
        F0.M pi' F0.M_inj F0.M_edge hpi'_edge
        (fun y => by
          rw [hfib_eq' y]; have := hF0_lo y
          split
          · omega
          · split <;> omega)
        (fun y => by
          rw [hfib_eq' y]; have := hF0_hi y
          split
          · omega
          · split <;> omega)
        u_in u_out
        ((hU1_F0 u_in).mpr (hu_in_pi.symm ▸ hy'_B0))
        (by have hp : pi' u_in = y' := by simp [pi', hu_in_ne, hu_in_pi]
            rw [hp, hfib_eq' y']; simp [hy'_ne, hy'_ne_new]; exact (hF0_big_iff y').mp hy'_B0)
        (fun hU => hy_nb (by have := (hU1_F0 u_out).mp hU; rw [hu_out_pi] at this; exact this))
        (by have hp : pi' u_out = y_new := by simp [pi', hu_out_ne, hu_out_pi]
            rw [hp, hfib_eq' y_new]; simp [Ne.symm hne_y])
    · -- **Case 2:** Every `u ∈ U1` with `M0 u ∈ range M1` maps into `B0` under `F1`.
      -- Under `F1`, total inflow into `B0` is `k * (k + 1) < (k + 1)^2 = |U1|`, so `∃ u0 ∈ U1` with `M0 u0 ∉ range M1`!
      have hex_start : ∃ u0 : Fin r1, U1 u0 ∧ altBwd F0.M F1.M u0 = none := by
        apply Classical.byContradiction; intro hno
        have hall_bwd : ∀ u, U1 u → ∃ w, F1.M w = F0.M u ∧ F0.bigSet (F1.pi w) := by
          intro u hUu
          have hne_none : altBwd F0.M F1.M u ≠ none := fun h => hno ⟨u, hUu, h⟩
          cases hbw : altBwd F0.M F1.M u with
          | none => exact (hne_none hbw).elim
          | some w =>
            have hMw : F1.M w = F0.M u := (altBwd_eq_some_iff F0.M F1.M F1.M_inj u w).mp hbw
            have hB0 : F0.bigSet (F1.pi w) :=
              Classical.byContradiction (fun hnb => hcase1 ⟨u, w, hUu, hMw.symm, hnb⟩)
            exact ⟨w, hMw, hB0⟩
        -- Map `U1` injectively into `{w | F0.bigSet (F1.pi w)}`, which has size `k * (k + 1)`!
        have hU1_le_B0 : cardPred r1 U1 ≤ cardPred r1 (fun w => F0.bigSet (F1.pi w)) := by
          have haux : cardPred r1 U1 = sumFin (fun w : Fin r1 =>
              sumFin (fun u : Fin r1 => if U1 u ∧ F1.M w = F0.M u then 1 else 0)) := by
            rw [sumFin_swap]; unfold cardPred; apply sumFin_congr; intro u
            by_cases hUu : U1 u
            · rcases hall_bwd u hUu with ⟨w0, hMw0, _⟩
              rw [sumFin_eq_single _ w0 (fun w hw => by
                have : F1.M w ≠ F0.M u := fun heq => hw (F1.M_inj w w0 (heq.trans hMw0.symm))
                simp [this])]
              simp [hUu, hMw0]
            · have hz : ∀ w : Fin r1, (if U1 u ∧ F1.M w = F0.M u then 1 else 0) = 0 := fun w => by simp [hUu]
              rw [sumFin_congr _ (fun _ => 0) hz, sumFin_zero]; simp [hUu]
          rw [haux]; unfold cardPred; apply sumFin_le; intro w
          by_cases hw : F0.bigSet (F1.pi w)
          · simp only [hw, ite_true]
            by_cases hex : ∃ u0, F1.M w = F0.M u0
            · rcases hex with ⟨u0, hu0⟩
              rw [sumFin_eq_single _ u0 (fun u hu => by
                have : F1.M w ≠ F0.M u := fun heq => hu (F0.M_inj u u0 (heq.symm.trans hu0))
                simp [this])]
              split <;> omega
            · have hz : ∀ u : Fin r1, (if U1 u ∧ F1.M w = F0.M u then 1 else 0) = 0 := fun u => by
                have : F1.M w ≠ F0.M u := fun h => hex ⟨u, h⟩
                simp [this]
              rw [sumFin_congr _ (fun _ => 0) hz, sumFin_zero]; exact Nat.zero_le 1
          · simp only [hw, ite_false]
            have hz : ∀ u : Fin r1, (if U1 u ∧ F1.M w = F0.M u then 1 else 0) = 0 := by
              intro u; by_cases hc : U1 u ∧ F1.M w = F0.M u
              · exfalso; exact hcase1 ⟨u, w, hc.1, hc.2.symm, hw⟩
              · simp [hc]
            rw [sumFin_congr _ (fun _ => 0) hz, sumFin_zero]; exact Nat.le_refl 0
        have hcard_F1_B0 : cardPred r1 (fun w => F0.bigSet (F1.pi w)) = k * (k + 1) := by
          have h1 := sumFin_cardPred_fiber F1.pi (fun w => F0.bigSet (F1.pi w))
          have h2 : sumFin (fun y : Fin r0 => cardPred r1 (fun w => F0.bigSet (F1.pi w) ∧ F1.pi w = y)) =
              sumFin (fun y : Fin r0 => if F0.bigSet y then k else 0) := by
            apply sumFin_congr; intro y
            by_cases hb0 : F0.bigSet y
            · simp only [hb0, ite_true]
              have hcon : cardPred r1 (fun w => F0.bigSet (F1.pi w) ∧ F1.pi w = y) =
                  cardPred r1 (fun w => F1.pi w = y) := by
                unfold cardPred; apply sumFin_congr; intro w
                by_cases hp : F1.pi w = y
                · subst hp; simp [hb0]
                · simp [hp]
              rw [hcon]
              have hlo1 := F1.fiber_lo y; have hhi1 := F1.fiber_hi y
              have hnb1 : ¬ F1.bigSet y := fun h1 => hB01_disj y ⟨hb0, h1⟩
              dsimp [N123Flow.bigSet] at hnb1; omega
            · simp only [hb0, ite_false]
              exact (cardPred_eq_zero_iff _).mpr (fun w ⟨hbw, hpi⟩ => hb0 (hpi ▸ hbw))
          have h3 : sumFin (fun y : Fin r0 => if F0.bigSet y then k else 0) = k * cardPred r0 F0.bigSet := by
            have : sumFin (fun y : Fin r0 => if F0.bigSet y then k else 0) =
                sumFin (fun y : Fin r0 => k * (if F0.bigSet y then 1 else 0)) :=
              sumFin_congr _ _ (fun y => by by_cases h : F0.bigSet y <;> simp [h])
            rw [this, sumFin_mul_left]; rfl
          rw [← h1, h2, h3, hB0_card]
        have hlt_sq : k * (k + 1) < (k + 1) * (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      rcases hex_start with ⟨u0, hu0_U, hu0_start⟩
      let mlen := altPathLen F0.M F1.M F0.M_inj F1.M_inj u0 hu0_start
      let u_m := altPathEnd F0.M F1.M F0.M_inj F1.M_inj u0 hu0_start
      have hum_spec := altPathEnd_spec F0.M F1.M F0.M_inj F1.M_inj u0 hu0_start
      -- Every `j ≤ mlen` has a unique vertex `pVert j` with `altIterFwd j u0 = some (pVert j)`!
      have hex_pVert : ∀ j, j ≤ mlen → ∃ w, altIterFwd F0.M F1.M j u0 = some w := by
        intro j hjm
        cases hj : altIterFwd F0.M F1.M j u0 with
        | none =>
          have := altIterFwd_none_mono F0.M F1.M hjm u0 hj
          rw [hum_spec.1] at this; cases this
        | some w => exact ⟨w, rfl⟩
      -- Choose the LAST index `i ≤ mlen` whose vertex lies in `U1`!
      have hU_idx : ∃ i, i ≤ mlen ∧ ∃ w, altIterFwd F0.M F1.M i u0 = some w ∧ U1 w :=
        ⟨0, Nat.zero_le mlen, u0, rfl, hu0_U⟩
      rcases exists_max_nat (fun j => ∃ w, altIterFwd F0.M F1.M j u0 = some w ∧ U1 w) mlen hU_idx with
        ⟨i, hi_le, ⟨u_i, hui_fwd, hui_U⟩, hi_max⟩
      -- Suffix predicate and switched matching `Ms`
      let inSuf : Fin r1 → Prop := fun u => ∃ j, i ≤ j ∧ altIterFwd F0.M F1.M j u0 = some u
      let Ms : Fin r1 → Fin r2 := fun u => if inSuf u then F1.M u else F0.M u
      have hMs_inj : ∀ u v, Ms u = Ms v → u = v :=
        alternating_switch_suffix F0.M F1.M F0.M_inj F1.M_inj u0 i
      have hMs_edge : ∀ u, P.layer 1 2 u (Ms u) := fun u => by
        dsimp [Ms]; by_cases h : inSuf u
        · simp only [h, ite_true]; exact F1.M_edge u
        · simp only [h, ite_false]; exact F0.M_edge u
      -- For every `u` in `inSuf`, its position `j` is unique and `j ≤ mlen`, and `j = mlen ↔ u = u_m`!
      have hinSuf_uniq : ∀ j1 j2 u, altIterFwd F0.M F1.M j1 u0 = some u →
          altIterFwd F0.M F1.M j2 u0 = some u → j1 = j2 := by
        intro j1 j2 u h1 h2
        have hb1 := (altIterFwd_iff_altIterBwd F0.M F1.M F0.M_inj F1.M_inj j1 u0 u).mp h1
        have hb2 := (altIterFwd_iff_altIterBwd F0.M F1.M F0.M_inj F1.M_inj j2 u0 u).mp h2
        exact (altOnPath_unique_start F0.M F1.M F0.M_inj F1.M_inj hb1 hu0_start hb2 hu0_start).1
      have hinSuf_le : ∀ j u, altIterFwd F0.M F1.M j u0 = some u → j ≤ mlen := by
        intro j u hj; apply Classical.byContradiction; intro hgt
        have h1 : altIterFwd F0.M F1.M (mlen + 1) u0 = none := by
          change (altIterFwd F0.M F1.M mlen u0).bind (altFwd F0.M F1.M) = none
          rw [hum_spec.1]; exact hum_spec.2
        have := altIterFwd_none_mono F0.M F1.M (show mlen + 1 ≤ j by omega) u0 h1
        rw [hj] at this; cases this
      have hinSuf_after_i : ∀ j u, i < j → altIterFwd F0.M F1.M j u0 = some u → ¬ U1 u := by
        intro j u hgt hj hUu
        have hle := hi_max j (hinSuf_le j u hj) ⟨u, hj, hUu⟩
        omega
      -- Define shifted assignment `piS`: on `inSuf \ {u_m}`, shift forward to `altFwd u`; on `u_m`, use `F1.pi u_m`; else `F0.pi u`!
      let nextMap : Fin r1 → Fin r1 := fun u =>
        if inSuf u then
          match altFwd F0.M F1.M u with | none => u | some u' => u'
        else u
      let piS : Fin r1 → Fin r0 := fun u =>
        if u = u_m then F1.pi u_m else F0.pi (nextMap u)
      have hum_inSuf : inSuf u_m := ⟨mlen, hi_le, hum_spec.1⟩
      have hui_inSuf : inSuf u_i := ⟨i, Nat.le_refl i, hui_fwd⟩
      have hnext_fwd_some : ∀ u, inSuf u → u ≠ u_m →
          ∃ u', altFwd F0.M F1.M u = some u' ∧ nextMap u = u' ∧ inSuf u' ∧ u' ≠ u_i := by
        intro u ⟨j, hji, hj⟩ hne
        have hjm : j ≤ mlen := hinSuf_le j u hj
        have hlt : j < mlen := by
          apply Classical.byContradiction; intro hge
          have heq : j = mlen := by omega
          rw [heq, hum_spec.1] at hj; exact hne (Option.some.inj hj.symm)
        rcases hex_pVert (j + 1) (by omega) with ⟨u', hu'⟩
        have hfw : altFwd F0.M F1.M u = some u' := by
          change (altIterFwd F0.M F1.M j u0).bind (altFwd F0.M F1.M) = some u' at hu'
          rw [hj] at hu'; exact hu'
        refine ⟨u', hfw, ?_, ⟨j + 1, by omega, hu'⟩, ?_⟩
        · dsimp [nextMap]; simp [show inSuf u from ⟨j, hji, hj⟩, hfw]
        · intro heq; subst heq; have := hinSuf_uniq (j + 1) i u' hu' hui_fwd; omega
      have hpiS_edge : ∀ u, P.layer 2 3 (Ms u) (piS u) := by
        intro u
        by_cases hm : u = u_m
        · subst hm; dsimp [Ms, piS]; simp only [hum_inSuf, ite_true]; exact F1.pi_edge u_m
        · dsimp [Ms, piS]; simp only [hm, ite_false]
          by_cases hs : inSuf u
          · rcases hnext_fwd_some u hs hm with ⟨u', hfw, hnx, _, _⟩
            simp only [hs, ite_true, hnx]
            have hM : F0.M u' = F1.M u := (altFwd_eq_some_iff F0.M F1.M F0.M_inj u u').mp hfw
            rw [← hM]; exact F0.pi_edge u'
          · simp only [hs, ite_false, nextMap]; exact F0.pi_edge u
      -- Fiber-size shift from `F0.pi` to `piS`: removes `u_i` from `F0.pi u_i`, adds `u_m` to `F1.pi u_m`!
      have hshift := cardPred_fiber_shift F0.pi piS u_i u_m nextMap
        (fun u v hu hv heq => by
          by_cases hsu : inSuf u <;> by_cases hsv : inSuf v
          · rcases hnext_fwd_some u hsu hu with ⟨u', hfwu, hnxu, _, _⟩
            rcases hnext_fwd_some v hsv hv with ⟨v', hfwv, hnxv, _, _⟩
            rw [hnxu, hnxv] at heq; subst v'
            have h1 := (altFwd_iff_altBwd F0.M F1.M F0.M_inj F1.M_inj u u').mp hfwu
            have h2 := (altFwd_iff_altBwd F0.M F1.M F0.M_inj F1.M_inj v u').mp hfwv
            exact Option.some.inj (h1.symm.trans h2)
          · rcases hnext_fwd_some u hsu hu with ⟨u', _, hnxu, hsu', _⟩
            have hnxv : nextMap v = v := by dsimp [nextMap]; simp [hsv]
            rw [hnxu, hnxv] at heq; exact (hsv (heq ▸ hsu')).elim
          · rcases hnext_fwd_some v hsv hv with ⟨v', _, hnxv, hsv', _⟩
            have hnxu : nextMap u = u := by dsimp [nextMap]; simp [hsu]
            rw [hnxu, hnxv] at heq; exact (hsu (heq.symm ▸ hsv')).elim
          · have hnxu : nextMap u = u := by dsimp [nextMap]; simp [hsu]
            have hnxv : nextMap v = v := by dsimp [nextMap]; simp [hsv]
            rw [hnxu, hnxv] at heq; exact heq)
        (fun u hu => by
          by_cases hsu : inSuf u
          · rcases hnext_fwd_some u hsu hu with ⟨u', _, hnx, _, hne⟩
            rw [hnx]; exact hne
          · have hnx : nextMap u = u := by dsimp [nextMap]; simp [hsu]
            rw [hnx]; intro heq; exact hsu (heq ▸ hui_inSuf))
        (fun u hu => by dsimp [piS]; simp [hu])
      have hpiS_um : piS u_m = F1.pi u_m := by simp [piS]
      let y0 := F0.pi u_i
      let y1 := F1.pi u_m
      have hy0_B0 : F0.bigSet y0 := (hU1_F0 u_i).mp hui_U
      -- Split on whether `y1 ∈ B0 \ {y0}` (creates a `(k + 2)`-block!) or not (all blocks stay in `{k, k + 1}`!)
      by_cases hbal : ¬ F0.bigSet y1 ∨ y1 = y0
      · -- **Balanced branch (`i = m`, OR `y1 = y0`, OR `y1 ∉ B0`):** all blocks stay in `{k, k + 1}`!
        have hfib_eq' : ∀ y, cardPred r1 (fun u => piS u = y) =
            if y1 = y0 then cardPred r1 (fun u => F0.pi u = y)
            else if y = y0 then k else if y = y1 then k + 1 else cardPred r1 (fun u => F0.pi u = y) := by
          intro y; have hs := hshift y; rw [hpiS_um] at hs
          change cardPred r1 (fun u => piS u = y) + (if y0 = y then 1 else 0) =
                 cardPred r1 (fun u => F0.pi u = y) + (if y1 = y then 1 else 0) at hs
          have hlo := hF0_lo y; have hhi := hF0_hi y
          by_cases hye : y1 = y0
          · rw [hye] at hs; simp only [hye, ite_true]; omega
          · simp only [hye, ite_false]
            have hnb1 : ¬ F0.bigSet y1 := hbal.resolve_right hye
            by_cases h1 : y = y0
            · have hb : cardPred r1 (fun u => F0.pi u = y) = k + 1 := (hF0_big_iff y).mp (h1.symm ▸ hy0_B0)
              have h1s : y0 = y := h1.symm
              have h2s : y1 ≠ y := fun heq => hye (heq.trans h1)
              simp only [eq_true h1s, eq_false h2s, ite_true, ite_false] at hs
              simp only [eq_true h1, ite_true]; omega
            · by_cases h2 : y = y1
              · have hnb : cardPred r1 (fun u => F0.pi u = y) ≠ k + 1 :=
                  mt (hF0_big_iff y).mpr (by rw [h2]; exact hnb1)
                have h1s : y0 ≠ y := Ne.symm h1
                have h2s : y1 = y := h2.symm
                simp only [eq_false h1s, eq_true h2s, ite_true, ite_false] at hs
                simp only [eq_false h1, eq_true h2, ite_false, ite_true]; omega
              · have h1s : y0 ≠ y := Ne.symm h1
                have h2s : y1 ≠ y := Ne.symm h2
                simp only [eq_false h1s, eq_false h2s, ite_false] at hs
                simp only [eq_false h1, eq_false h2, ite_false]; omega
        have hlo' : ∀ y, k ≤ cardPred r1 (fun u => piS u = y) := fun y => by
          rw [hfib_eq' y]; have := hF0_lo y
          split
          · omega
          · split
            · omega
            · split <;> omega
        have hhi' : ∀ y, cardPred r1 (fun u => piS u = y) ≤ k + 1 := fun y => by
          rw [hfib_eq' y]; have := hF0_hi y
          split
          · omega
          · split
            · omega
            · split <;> omega
        -- Find `u_in ∈ U1` in a big block of `piS` (from any `y' ∈ B0 \ {y0}`!)
        rcases hex_other_B0 y0 with ⟨y', hy'_B0, hy'_ne⟩
        rcases hex_in_F0_fiber y' with ⟨u_in, hu_in_pi⟩
        have hu_in_U : U1 u_in := (hU1_F0 u_in).mpr (hu_in_pi.symm ▸ hy'_B0)
        -- `u_in` is NOT strictly after `i` on the path (since `u_in ∈ U1`), and `u_in ≠ u_i` (since `y' ≠ y0`),
        -- so `u_in ∉ inSuf`, hence `piS u_in = F0.pi u_in = y'`!
        have hu_in_nsuf : ¬ inSuf u_in := by
          rintro ⟨j, hji, hj⟩
          by_cases hje : j = i
          · subst hje; have : u_in = u_i := Option.some.inj (hj.symm.trans hui_fwd)
            exact hy'_ne (by rw [← hu_in_pi, this])
          · exact hinSuf_after_i j u_in (by omega) hj hu_in_U
        have hu_in_ne_m : u_in ≠ u_m := fun h => hu_in_nsuf (h ▸ hum_inSuf)
        have hpiS_uin : piS u_in = y' := by dsimp [piS, nextMap]; simp [hu_in_ne_m, hu_in_nsuf, hu_in_pi]
        have hu_in_big : cardPred r1 (fun u => piS u = piS u_in) = k + 1 := by
          rw [hpiS_uin, hfib_eq' y']
          have hb' := (hF0_big_iff y').mp hy'_B0
          by_cases hye : y1 = y0
          · simp [hye, hb']
          · have hnb1 : ¬ F0.bigSet y1 := hbal.resolve_right hye
            have hny1 : y' ≠ y1 := fun h => hnb1 (h ▸ hy'_B0)
            simp [hye, hy'_ne, hny1, hb']
        -- Find `u_out ∉ U1` in a big block of `piS`!
        have hex_uout : ∃ u_out, ¬ U1 u_out ∧ cardPred r1 (fun u => piS u = piS u_out) = k + 1 := by
          by_cases him : i = mlen
          · -- `u_i = u_m`, so `y1 = F1.pi u_m ∈ B1`, hence `y1 ∉ B0` and `y1 ≠ y0`!
            -- Take any `u_out` in `F0.pi⁻¹(y1)`: since `u_out ∉ U1`, `u_out ≠ u_m` (as `u_m = u_i ∈ U1`), so `u_out ∉ inSuf`!
            have hum_eq : u_m = u_i := by
              have h1 : altIterFwd F0.M F1.M mlen u0 = some u_m := hum_spec.1
              rw [← him] at h1; exact Option.some.inj (h1.symm.trans hui_fwd)
            have hy1_B1 : F1.bigSet y1 := (hU1_F1 u_m).mp (hum_eq ▸ hui_U)
            have hy1_nB0 : ¬ F0.bigSet y1 := fun h0 => hB01_disj y1 ⟨h0, hy1_B1⟩
            have hy1_ne : y1 ≠ y0 := fun h => hy1_nB0 (h ▸ hy0_B0)
            rcases hex_in_F0_fiber y1 with ⟨u_out, hu_out_pi⟩
            have hu_out_nU : ¬ U1 u_out := fun hU => hy1_nB0 (hu_out_pi ▸ (hU1_F0 u_out).mp hU)
            have hu_out_nsuf : ¬ inSuf u_out := by
              rintro ⟨j, hji, hj⟩
              have hj_le := hinSuf_le j u_out hj
              have hje : j = i := by omega
              subst hje; have : u_out = u_i := Option.some.inj (hj.symm.trans hui_fwd)
              exact hu_out_nU (this ▸ hui_U)
            have hu_out_nem : u_out ≠ u_m := fun h => hu_out_nsuf (h ▸ hum_inSuf)
            have hpi_out : piS u_out = y1 := by dsimp [piS, nextMap]; simp [hu_out_nem, hu_out_nsuf, hu_out_pi]
            refine ⟨u_out, hu_out_nU, ?_⟩
            rw [hpi_out, hfib_eq' y1]; simp [hy1_ne]
          · -- `i < mlen`, so `u_m ∉ U1` AND `piS u_m = y1` is a big block of `piS`!
            have hum_nU : ¬ U1 u_m := hinSuf_after_i mlen u_m (by omega) hum_spec.1
            refine ⟨u_m, hum_nU, ?_⟩
            rw [hpiS_um, hfib_eq' y1]
            by_cases hye : y1 = y0
            · simp [hye]; exact (hF0_big_iff y0).mp hy0_B0
            · simp [hye]
        rcases hex_uout with ⟨u_out, hu_out_nU, hu_out_big⟩
        exact twoflow_balanced_split_nest P hNMP hk hr1 hlo hhi S1 hS1_card hU1_card
          Ms piS hMs_inj hMs_edge hpiS_edge hlo' hhi' u_in u_out hu_in_U hu_in_big hu_out_nU hu_out_big
      · -- **Size-`(k + 2)` block branch:** `y1 ∈ B0 \ {y0}`, so `i < mlen` (`u_m ∉ U1`),
        -- `|piS⁻¹(y1)| = k + 2`, `k - 1` blocks in `B0 \ {y0, y1}` have size `k + 1`, and the rest have size `k`!
        have hy1_B0 : F0.bigSet y1 := Classical.byContradiction (fun h => hbal (Or.inl h))
        have hy1_ne : y1 ≠ y0 := fun h => hbal (Or.inr h)
        have hi_lt : i < mlen := by
          apply Classical.byContradiction; intro hge
          have heq : i = mlen := by omega
          have hum_eq : u_m = u_i := by
            have h1 : altIterFwd F0.M F1.M mlen u0 = some u_m := hum_spec.1
            rw [← heq] at h1; exact Option.some.inj (h1.symm.trans hui_fwd)
          have hy1_B1 : F1.bigSet y1 := (hU1_F1 u_m).mp (hum_eq ▸ hui_U)
          exact hB01_disj y1 ⟨hy1_B0, hy1_B1⟩
        have hum_nU : ¬ U1 u_m := hinSuf_after_i mlen u_m hi_lt hum_spec.1
        have hfib_eq' : ∀ y, cardPred r1 (fun u => piS u = y) =
            if y = y1 then k + 2 else if y = y0 then k else cardPred r1 (fun u => F0.pi u = y) := by
          intro y; have hs := hshift y; rw [hpiS_um] at hs
          change cardPred r1 (fun u => piS u = y) + (if y0 = y then 1 else 0) =
                 cardPred r1 (fun u => F0.pi u = y) + (if y1 = y then 1 else 0) at hs
          by_cases h1 : y = y1
          · have hb : cardPred r1 (fun u => F0.pi u = y) = k + 1 := (hF0_big_iff y).mp (h1.symm ▸ hy1_B0)
            have h1s : y1 = y := h1.symm
            have h2s : y0 ≠ y := fun heq => hy1_ne (h1s.trans heq.symm)
            simp only [eq_true h1s, eq_false h2s, ite_true, ite_false] at hs
            simp only [eq_true h1, ite_true]; omega
          · by_cases h2 : y = y0
            · have hb : cardPred r1 (fun u => F0.pi u = y) = k + 1 := (hF0_big_iff y).mp (h2.symm ▸ hy0_B0)
              have h1s : y1 ≠ y := Ne.symm h1
              have h2s : y0 = y := h2.symm
              simp only [eq_false h1s, eq_true h2s, ite_true, ite_false] at hs
              simp only [eq_false h1, eq_true h2, ite_false, ite_true]; omega
            · have h1s : y1 ≠ y := Ne.symm h1
              have h2s : y0 ≠ y := Ne.symm h2
              simp only [eq_false h1s, eq_false h2s, ite_false] at hs
              simp only [eq_false h1, eq_false h2, ite_false]; omega
        -- Excess over `k` of every block `y` under `piS`: `2` at `y1`, `1` on `B0 \ {y0, y1}`, `0` elsewhere!
        let exc : Fin r0 → Nat := fun y => cardPred r1 (fun u => piS u = y) - k
        have hfib_exc : ∀ y, cardPred r1 (fun u => piS u = y) = k + exc y := by
          intro y; dsimp [exc]; rw [hfib_eq' y]; have := hF0_lo y
          split
          · omega
          · split <;> omega
        have hexc_eq : ∀ y, exc y = if y = y1 then 2 else if F0.bigSet y ∧ y ≠ y0 then 1 else 0 := by
          intro y; dsimp [exc]; rw [hfib_eq' y]; have := hF0_lo y; have := hF0_hi y
          by_cases h1 : y = y1
          · subst h1; simp
          · by_cases h2 : y = y0
            · subst h2; simp [h1]
            · simp only [h1, h2, ite_false, not_false_eq_true, and_true]
              by_cases hb : F0.bigSet y
              · have := (hF0_big_iff y).mp hb; simp [hb, this]
              · have := mt (hF0_big_iff y).mpr hb; simp [hb]; omega
        have hsum_exc : sumFin exc = k + 1 := by
          have h1 : sumFin (fun y => cardPred r1 (fun u => piS u = y)) = r1 :=
            sumFin_cardPred_fiber_all piS
          have h2 : sumFin (fun y => cardPred r1 (fun u => piS u = y)) = k * r0 + sumFin exc := by
            rw [sumFin_congr _ _ hfib_exc, sumFin_add]
            have := sumFin_const r0 k; rw [Nat.mul_comm] at this; rw [this]
          omega
        -- Every `u` with `exc (piS u) > 0` lies in `U1 ∪ {u_m}`!
        have hexc_in_U1m : ∀ u, 0 < exc (piS u) → U1 u ∨ u = u_m := by
          intro u hpos
          by_cases hum : u = u_m
          · exact Or.inr hum
          · left
            have hB0_u : F0.bigSet (piS u) := by
              rw [hexc_eq] at hpos
              by_cases h1 : piS u = y1
              · exact h1 ▸ hy1_B0
              · simp only [h1, ite_false] at hpos
                by_cases h2 : F0.bigSet (piS u) ∧ piS u ≠ y0
                · exact h2.1
                · simp [h2] at hpos
            by_cases hs : inSuf u
            · rcases hnext_fwd_some u hs hum with ⟨u', hfw, hnx, ⟨j', hj', hfj'⟩, hne_i⟩
              -- `u'` is at `j' > i`, so `u' ∉ U1`, hence `F0.pi u' ∉ B0`, contradicting `piS u = F0.pi u' ∈ B0`!
              exfalso
              have hpi_u : piS u = F0.pi u' := by dsimp [piS]; simp [hum, hnx]
              have hU' : U1 u' := (hU1_F0 u').mpr (hpi_u ▸ hB0_u)
              have hjgt : i < j' := by
                apply Classical.byContradiction; intro hle
                have heq : j' = i := by omega
                subst heq; exact hne_i (Option.some.inj (hfj'.symm.trans hui_fwd))
              exact hinSuf_after_i j' u' hjgt hfj' hU'
            · have hpi_u : piS u = F0.pi u := by dsimp [piS, nextMap]; simp [hum, hs]
              exact (hU1_F0 u).mpr (hpi_u ▸ hB0_u)
        -- Also identify `u_{i+1}` (exists since `i < mlen`) and `y_new := F0.pi u_{i+1} ∉ B0`!
        rcases hnext_fwd_some u_i hui_inSuf (fun h => hum_nU (h ▸ hui_U)) with
          ⟨u_ip1, _hfw_i, hnx_i, ⟨j_ip1, hj_ip1, hfj_ip1⟩, hne_ip1⟩
        have hpiS_ui : piS u_i = F0.pi u_ip1 := by
          dsimp [piS]; simp [show u_i ≠ u_m from fun h => hum_nU (h ▸ hui_U), hnx_i]
        have hu_ip1_nU : ¬ U1 u_ip1 := by
          have hjgt : i < j_ip1 := by
            apply Classical.byContradiction; intro hle
            have heq : j_ip1 = i := by omega
            subst heq; exact hne_ip1 (Option.some.inj (hfj_ip1.symm.trans hui_fwd))
          exact hinSuf_after_i j_ip1 u_ip1 hjgt hfj_ip1
        have hynew_nB0 : ¬ F0.bigSet (F0.pi u_ip1) := fun h => hu_ip1_nU ((hU1_F0 u_ip1).mpr h)
        -- Verify Hall's condition for `(Ms, piS)` across all 4 size regimes!
        apply nest_of_matching_pi_hall P Ms piS hMs_inj hMs_edge hpiS_edge
        intro S
        apply Classical.byContradiction; intro hlt
        let s := cardPred r0 S
        let U := bipNbhd (P.layer 0 1) S
        let T := bipNbhd (fun x y => ∃ u, P.layer 0 1 x u ∧ piS u = y) S
        have hT_le : cardPred r0 T ≤ s - 1 := by dsimp [T, s]; omega
        have hs1 : 1 ≤ s := by omega
        have hU_sub : ∀ u, U u → T (piS u) := fun u ⟨x, hx, hxu⟩ => ⟨x, hx, u, hxu, rfl⟩
        have hU_le_T : cardPred r1 U ≤ k * cardPred r0 T + sumFin (fun y => if T y then exc y else 0) := by
          have h1 := sumFin_cardPred_fiber piS U
          have h2 : cardPred r1 U ≤ sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => piS u = y) else 0) := by
            rw [← h1]; apply sumFin_le; intro y
            by_cases hTy : T y
            · simp only [hTy, ite_true]; exact cardPred_mono _ _ (fun _ h => h.2)
            · simp only [hTy, ite_false]
              have hz : cardPred r1 (fun u => U u ∧ piS u = y) = 0 :=
                (cardPred_eq_zero_iff _).mpr (fun u ⟨hU, hp⟩ => hTy (hp ▸ hU_sub u hU))
              omega
          have h3 : sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => piS u = y) else 0) =
              k * cardPred r0 T + sumFin (fun y => if T y then exc y else 0) := by
            have hpt : ∀ y : Fin r0, (if T y then cardPred r1 (fun u => piS u = y) else 0) =
                (if T y then k else 0) + (if T y then exc y else 0) := by
              intro y; rw [hfib_exc y]; by_cases hTy : T y <;> simp [hTy]
            rw [sumFin_congr _ _ hpt, sumFin_add]
            have hkT : sumFin (fun y : Fin r0 => if T y then k else 0) = k * cardPred r0 T := by
              have : sumFin (fun y : Fin r0 => if T y then k else 0) =
                  sumFin (fun y : Fin r0 => k * (if T y then 1 else 0)) :=
                sumFin_congr _ _ (fun y => by by_cases h : T y <;> simp [h])
              rw [this, sumFin_mul_left]; rfl
            rw [hkT]
          omega
        have hU_nmp : r1 * s ≤ r0 * cardPred r1 U := by
          have := hNMP.layer_nmp (i := 0) (j := 1) (by decide : (0 : Fin 4).val < (1 : Fin 4).val) S
          simpa [rank3Vec, U, s] using this
        have hceil_S : ∀ X : Fin r0 → Prop,
            (r1 * cardPred r0 X + r0 - 1) / r0 ≤ cardPred r1 (bipNbhd (P.layer 0 1) X) := by
          intro X
          have hnmp : r1 * cardPred r0 X ≤ r0 * cardPred r1 (bipNbhd (P.layer 0 1) X) := by
            have := hNMP.layer_nmp (i := 0) (j := 1) (by decide : (0 : Fin 4).val < (1 : Fin 4).val) X
            simpa [rank3Vec] using this
          exact nat_ceil_le_of_mul_ge (r1 * cardPred r0 X) r0 (cardPred r1 (bipNbhd (P.layer 0 1) X)) hr0
            (by rw [Nat.mul_comm (cardPred r1 (bipNbhd (P.layer 0 1) X)) r0]; exact hnmp)
        -- Total excess on `T`: at most `min (|T| + 1) (k + 1)` (and `0` if `|T| = 0`)!
        have hexc_T_le_tot : sumFin (fun y => if T y then exc y else 0) ≤ k + 1 := by
          rw [← hsum_exc]; apply sumFin_le; intro y; split <;> omega
        have hexc_T_le_card : sumFin (fun y => if T y then exc y else 0) ≤ cardPred r0 T + (if T y1 then 1 else 0) := by
          have h1 : sumFin (fun y => if T y then exc y else 0) ≤
              sumFin (fun y => (if T y then 1 else 0) + (if y = y1 ∧ T y then 1 else 0)) := by
            apply sumFin_le; intro y; rw [hexc_eq y]
            by_cases hTy : T y <;> by_cases h1 : y = y1 <;> simp [hTy, h1] <;> split <;> omega
          rw [sumFin_add] at h1
          have hsingle : sumFin (fun y : Fin r0 => if y = y1 ∧ T y then 1 else 0) = if T y1 then 1 else 0 := by
            rw [sumFin_eq_single _ y1 (fun y hy => by simp [hy])]; simp
          rw [hsingle] at h1; exact h1
        -- **Subcase (1): `1 ≤ s ≤ k`**
        by_cases hs_le_k : s ≤ k
        · by_cases hs_eq1 : s = 1
          · have hT0 : cardPred r0 T = 0 := by omega
            have hT_no : ∀ y, ¬ T y := (cardPred_eq_zero_iff T).mp hT0
            have hU0 : cardPred r1 U = 0 := (cardPred_eq_zero_iff U).mpr (fun u hU => hT_no (piS u) (hU_sub u hU))
            have hpos : 0 < r1 * 1 := by omega
            rw [hs_eq1, hU0] at hU_nmp; omega
          · have hU_ub : cardPred r1 U ≤ k * (s - 1) + s := by
              have : k * cardPred r0 T ≤ k * (s - 1) := Nat.mul_le_mul_left k hT_le
              have : sumFin (fun y => if T y then exc y else 0) ≤ cardPred r0 T + 1 := by
                have := hexc_T_le_card; split at this <;> omega
              omega
            have hlt_k := GriggsBalancedFlow.thm2_size_k_plus_2_s_le_k r0 k s hk hs1 hs_le_k
            have hmul := Nat.mul_le_mul_left r0 hU_ub
            have hU_nmp' : (k * r0 + (k + 1)) * s ≤ r0 * cardPred r1 U := by rw [← hr1]; exact hU_nmp
            omega
        · -- **Subcase (3): `s ≥ k + 3`**
          by_cases hs_ge3 : k + 3 ≤ s
          · have hU_ub : cardPred r1 U ≤ k * (s - 1) + min (s - 1) (k + 1) := by
              have : k * cardPred r0 T ≤ k * (s - 1) := Nat.mul_le_mul_left k hT_le
              rw [Nat.min_eq_right (by omega)]; omega
            have hlt3 := GriggsBalancedFlow.thm2_unique_tie_size r0 k s hk hlo hhi hs1 (by omega)
            have hmul := Nat.mul_le_mul_left r0 hU_ub
            have hU_nmp' : (k * r0 + (k + 1)) * s ≤ r0 * cardPred r1 U := by rw [← hr1]; exact hU_nmp
            omega
          · -- **Subcase (2): `s = k + 1`**
            by_cases hs_kp1 : s = k + 1
            · -- `|T| ≤ k`, so `|U| ≤ k^2 + k + 1`! NMP gives `|U| ≥ k * (k + 1) + 1 = k^2 + k + 1`!
              have hU_ge : k * (k + 1) + 1 ≤ cardPred r1 U := by
                have hlt1 : r0 * (k * (k + 1)) < r1 * (k + 1) := by
                  rw [hr1, Nat.add_mul]
                  have : k * r0 * (k + 1) = r0 * (k * (k + 1)) := by
                    calc k * r0 * (k + 1) = r0 * k * (k + 1) := by rw [Nat.mul_comm k r0]
                      _ = r0 * (k * (k + 1)) := Nat.mul_assoc r0 k (k + 1)
                  have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
                  omega
                apply Classical.byContradiction; intro hlt'
                have hmul := Nat.mul_le_mul_left r0 (show cardPred r1 U ≤ k * (k + 1) by omega)
                rw [hs_kp1] at hU_nmp; omega
              have hU_ub : cardPred r1 U ≤ k * (k + 1) + 1 := by
                have : k * cardPred r0 T ≤ k * k := Nat.mul_le_mul_left k (by omega)
                have hkk : k * k + (k + 1) = k * (k + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
                omega
              have hU_eq : cardPred r1 U = k * (k + 1) + 1 := by omega
              -- Force `|T| = k`, `sum_{T} exc = k + 1`, so `T` contains ALL `k` positive-excess blocks (`{y | exc y > 0}`)!
              have hT_eq : cardPred r0 T = k := by
                apply Classical.byContradiction; intro hne
                have hle : cardPred r0 T ≤ k - 1 := by omega
                have h1 : k * cardPred r0 T ≤ k * (k - 1) := Nat.mul_le_mul_left k hle
                have h2 : k * (k - 1) + k = k * k := by
                  have : (k - 1) + 1 = k := by omega
                  calc k * (k - 1) + k = k * (k - 1) + k * 1 := by rw [Nat.mul_one]
                    _ = k * ((k - 1) + 1) := (Nat.mul_add _ _ _).symm
                    _ = k * k := by rw [this]
                have h3 : sumFin (fun y => if T y then exc y else 0) ≤ cardPred r0 T + 1 := by
                  have := hexc_T_le_card; split at this <;> omega
                have h4 : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
                omega
              have hexc_T_eq : sumFin (fun y => if T y then exc y else 0) = k + 1 := by
                have : k * k + (k + 1) = k * (k + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
                rw [hT_eq] at hU_le_T; omega
              -- Every `y ∈ T` has `exc y > 0` (since `|{y | exc y > 0}| = k` and `sum_{T} exc = sum exc = k + 1`)!
              have hT_pos_exc : ∀ y, T y → 0 < exc y := by
                intro y hTy; apply Classical.byContradiction; intro h0
                have he0 : exc y = 0 := by omega
                -- Every `z ∈ T \ {y}` has `exc z ≤ 1` except `y1` (`exc y1 = 2`), so `sum_{T} exc ≤ (|T| - 1) + 1 = k`!
                have hle_k : sumFin (fun z => if T z then exc z else 0) ≤
                    sumFin (fun z => (if T z ∧ z ≠ y then 1 else 0) + (if z = y1 then 1 else 0)) := by
                  apply sumFin_le; intro z; rw [hexc_eq z]
                  by_cases hz : z = y
                  · subst hz; rw [← hexc_eq z, he0]; split <;> omega
                  · by_cases hTz : T z
                    · by_cases h1 : z = y1
                      · have htzne : T z ∧ z ≠ y := ⟨hTz, hz⟩
                        simp only [eq_true htzne, ite_true]
                        simp only [eq_true hTz, eq_true h1, ite_true]
                        exact Nat.le_refl 2
                      · have htzne : T z ∧ z ≠ y := ⟨hTz, hz⟩
                        simp only [eq_true htzne, ite_true]
                        simp only [eq_true hTz, eq_false h1, ite_true, ite_false]
                        split <;> omega
                    · simp only [eq_false hTz, ite_false]; exact Nat.zero_le _
                rw [sumFin_add] at hle_k
                have h1s : sumFin (fun z : Fin r0 => if z = y1 then 1 else 0) = 1 := by
                  rw [sumFin_eq_single _ y1 (fun z hz => by simp [hz])]; simp
                have hTm1 : sumFin (fun z : Fin r0 => if T z ∧ z ≠ y then 1 else 0) + 1 = cardPred r0 T := by
                  have hupd := sumFin_update (fun z : Fin r0 => if T z then 1 else 0) y 0
                  simp only [hTy, ite_true, Nat.add_zero] at hupd
                  unfold cardPred; rw [← hupd]; apply congrArg (· + 1); apply sumFin_congr; intro z
                  by_cases hz : z = y <;> simp [hz]
                omega
              -- Therefore `U ⊆ {u | exc (piS u) > 0} ⊆ U1 ∪ {u_m}`!
              have hU_in_U1m : ∀ u, U u → U1 u ∨ u = u_m := fun u hU =>
                hexc_in_U1m u (hT_pos_exc (piS u) (hU_sub u hU))
              -- Now apply submodularity between `S` (`|S| = k + 1`) and `S1` (`|S1| = k + 2`)!
              let a := cardPred r0 (fun x => S x ∧ S1 x)
              let b := cardPred r0 (fun x => S x ∨ S1 x)
              have hab : a + b = 2 * k + 3 := by
                have hinc : b + a = s + cardPred r0 S1 := by
                  dsimp [a, b, s]; unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro x
                  by_cases h1 : S x <;> by_cases h2 : S1 x <;> simp [h1, h2]
                omega
              have ha_le : a ≤ k := by
                -- Could `a = k + 1` (i.e. `S ⊆ S1`)? Then `U ⊆ U1`, so `u_m ∉ U`, contradicting `|U| = k^2 + k + 1`!
                -- Wait: `U ⊆ {u | exc (piS u) > 0}` AND `{u | exc (piS u) > 0}` has size `k * k + (k + 1) = k^2 + k + 1 = |U|`,
                -- so `U = {u | exc (piS u) > 0}`, hence `u_m ∈ U` (since `exc (piS u_m) = exc y1 = 2 > 0`)!
                -- Since `u_m ∉ U1`, `U ⊄ U1`, so `S ⊄ S1`, hence `a < k + 1`!
                have hpos_card : cardPred r1 (fun u => 0 < exc (piS u)) = k * (k + 1) + 1 := by
                  have h1 := sumFin_cardPred_fiber piS (fun u => 0 < exc (piS u))
                  have h2 : sumFin (fun y : Fin r0 => cardPred r1 (fun u => 0 < exc (piS u) ∧ piS u = y)) =
                      sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => piS u = y) else 0) := by
                    -- Every `y` with `exc y > 0` MUST be in `T` (else `sum_T exc < sum exc = k + 1`)!
                    have hpos_in_T : ∀ y, 0 < exc y → T y := by
                      intro y hpy; apply Classical.byContradiction; intro hnT
                      have hlt' : sumFin (fun z => if T z then exc z else 0) < sumFin exc := by
                        have hupd := sumFin_update (fun z => if T z then exc z else 0) y (exc y)
                        have h0 : (if T y then exc y else 0) = 0 := by simp [hnT]
                        rw [h0, Nat.add_zero] at hupd
                        have hle_sum : sumFin (fun z => if z = y then exc y else if T z then exc z else 0) ≤ sumFin exc :=
                          sumFin_le _ _ (fun z => by
                            by_cases hz : z = y
                            · subst hz; simp
                            · simp only [hz, ite_false]; split <;> omega)
                        omega
                      omega
                    apply sumFin_congr; intro y
                    by_cases hTy : T y
                    · have hpy := hT_pos_exc y hTy
                      simp only [hTy, ite_true]; unfold cardPred; apply sumFin_congr; intro u
                      by_cases hp : piS u = y
                      · subst hp; simp [hpy]
                      · simp [hp]
                    · have h0 : ¬ 0 < exc y := fun h => hTy (hpos_in_T y h)
                      simp only [hTy, ite_false]
                      exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hp, heq⟩ => h0 (heq ▸ hp))
                  have h3 : sumFin (fun y : Fin r0 => if T y then cardPred r1 (fun u => piS u = y) else 0) =
                      k * cardPred r0 T + sumFin (fun y => if T y then exc y else 0) := by
                    have hpt : ∀ y : Fin r0, (if T y then cardPred r1 (fun u => piS u = y) else 0) =
                        (if T y then k else 0) + (if T y then exc y else 0) := by
                      intro y; rw [hfib_exc y]; by_cases hTy : T y <;> simp [hTy]
                    rw [sumFin_congr _ _ hpt, sumFin_add]
                    have hkT : sumFin (fun y : Fin r0 => if T y then k else 0) = k * cardPred r0 T := by
                      have : sumFin (fun y : Fin r0 => if T y then k else 0) =
                          sumFin (fun y : Fin r0 => k * (if T y then 1 else 0)) :=
                        sumFin_congr _ _ (fun y => by by_cases h : T y <;> simp [h])
                      rw [this, sumFin_mul_left]; rfl
                    rw [hkT]
                  have : k * k + (k + 1) = k * (k + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
                  rw [← h1, h2, h3, hT_eq, hexc_T_eq]; omega
                have hum_in_U : U u_m := by
                  apply Classical.byContradiction; intro hnm
                  have hpos_m : 0 < exc (piS u_m) := by rw [hpiS_um, hexc_eq y1]; simp
                  have hlt' := cardPred_lt_of_strict_sub U (fun u => 0 < exc (piS u))
                    (fun u hu => hT_pos_exc (piS u) (hU_sub u hu)) u_m hpos_m hnm
                  dsimp [rank3Vec] at hlt'
                  rw [hU_eq, hpos_card] at hlt'; exact Nat.lt_irrefl _ hlt'
                rcases hum_in_U with ⟨xm, hxmS, hxm_edge⟩
                have hxm_nS1 : ¬ S1 xm := fun h => hum_nU ⟨xm, h, hxm_edge⟩
                have hlt' := cardPred_lt_of_strict_sub (fun x => S x ∧ S1 x) S (fun _ h => h.1)
                  xm hxmS (fun h => hxm_nS1 h.2)
                omega
              by_cases ha0 : a = 0
              · -- Disjoint `a = 0`: `b = 2*k + 3`, `|U ∪ U1| ≤ |U1 ∪ {u_m}| = (k+1)^2 + 1`, contradicting `thm2_s_eq_k_plus_1_submod_a_zero`!
                have hgap0 := GriggsBalancedFlow.thm2_s_eq_k_plus_1_submod_a_zero r0 k hk hlo hhi
                dsimp only at hgap0
                have hB_le : ((k * r0 + (k + 1)) * (2 * k + 3) + r0 - 1) / r0 ≤
                    cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) := by
                  have hb_eq : cardPred r0 (fun x => S x ∨ S1 x) = 2 * k + 3 := by omega
                  rw [← hr1, ← hb_eq]; exact hceil_S (fun x => S x ∨ S1 x)
                have hU_or_le : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) ≤ (k + 1) * (k + 1) + 1 := by
                  have hsub : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) ≤
                      cardPred r1 (fun u => U1 u ∨ u = u_m) :=
                    cardPred_mono _ _ (fun u ⟨x, h12, hxu⟩ =>
                      h12.elim (fun h1 => hU_in_U1m u ⟨x, h1, hxu⟩) (fun h2 => Or.inl ⟨x, h2, hxu⟩))
                  have hinc : cardPred r1 (fun u => U1 u ∨ u = u_m) ≤ cardPred r1 U1 + cardPred r1 (fun u => u = u_m) := by
                    unfold cardPred; rw [← sumFin_add]; apply sumFin_le; intro u
                    by_cases h1 : U1 u <;> by_cases h2 : u = u_m <;> simp [h1, h2]
                  have h1m : cardPred r1 (fun u => u = u_m) = 1 := cardPred_singleton u_m
                  omega
                omega
              · -- `1 ≤ a ≤ k`: contradicts `thm2_s_eq_k_plus_1_submod_a_pos`!
                have hgap1 := GriggsBalancedFlow.thm2_s_eq_k_plus_1_submod_a_pos r0 k a hk hlo hhi (by omega) ha_le
                dsimp only at hgap1
                have hA_le : ((k * r0 + (k + 1)) * a + r0 - 1) / r0 ≤
                    cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∧ S1 x)) := by
                  rw [← hr1]; exact hceil_S (fun x => S x ∧ S1 x)
                have hB_le : ((k * r0 + (k + 1)) * (2 * k + 3 - a) + r0 - 1) / r0 ≤
                    cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) := by
                  have hb_eq : cardPred r0 (fun x => S x ∨ S1 x) = 2 * k + 3 - a := by omega
                  rw [← hr1, ← hb_eq]; exact hceil_S (fun x => S x ∨ S1 x)
                have hsubmod : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∧ S1 x)) +
                    cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) ≤
                    cardPred r1 U + cardPred r1 U1 := by
                  have h1 : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∧ S1 x)) ≤
                      cardPred r1 (fun u => U u ∧ U1 u) :=
                    cardPred_mono _ _ (fun u ⟨x, ⟨hx1, hx2⟩, hxu⟩ => ⟨⟨x, hx1, hxu⟩, ⟨x, hx2, hxu⟩⟩)
                  have h2 : cardPred r1 (bipNbhd (P.layer 0 1) (fun x => S x ∨ S1 x)) =
                      cardPred r1 (fun u => U u ∨ U1 u) :=
                    cardPred_congr _ _ (fun u => ⟨fun ⟨x, h12, hxu⟩ => h12.imp (fun h1 => ⟨x, h1, hxu⟩) (fun h2 => ⟨x, h2, hxu⟩),
                      fun h => h.elim (fun ⟨x, h1, hxu⟩ => ⟨x, Or.inl h1, hxu⟩) (fun ⟨x, h2, hxu⟩ => ⟨x, Or.inr h2, hxu⟩)⟩)
                  have hincU : cardPred r1 (fun u => U u ∨ U1 u) + cardPred r1 (fun u => U u ∧ U1 u) =
                      cardPred r1 U + cardPred r1 U1 := by
                    unfold cardPred; rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro u
                    by_cases h1 : U u <;> by_cases h2 : U1 u <;> simp [h1, h2]
                  omega
                have hsq : k * (k + 2) + 1 = (k + 1) * (k + 1) := by
                  rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                omega
            · -- **Subcase (4): `s = k + 2`**!
              have hs_eq : s = k + 2 := by omega
              -- `|T| ≤ k + 1`, so `|U| ≤ k*(k + 1) + (k + 1) = (k + 1)^2`, and NMP gives `|U| ≥ (k + 1)^2`, so `S` is critical!
              have hU_ge : (k + 1) * (k + 1) ≤ cardPred r1 U := by
                have hlt1 : r0 * (k * (k + 2)) < r1 * (k + 2) := by
                  rw [hr1, Nat.add_mul]
                  have : k * r0 * (k + 2) = r0 * (k * (k + 2)) := by
                    calc k * r0 * (k + 2) = r0 * k * (k + 2) := by rw [Nat.mul_comm k r0]
                      _ = r0 * (k * (k + 2)) := Nat.mul_assoc r0 k (k + 2)
                  have hpos : 0 < (k + 1) * (k + 2) := Nat.mul_pos (by omega) (by omega)
                  omega
                have hsq : k * (k + 2) + 1 = (k + 1) * (k + 1) := by
                  rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                apply Classical.byContradiction; intro hlt'
                have hmul := Nat.mul_le_mul_left r0 (show cardPred r1 U ≤ k * (k + 2) by omega)
                rw [hs_eq] at hU_nmp; omega
              have hU_ub : cardPred r1 U ≤ (k + 1) * (k + 1) := by
                have : k * cardPred r0 T ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
                have hsq : k * (k + 1) + (k + 1) = (k + 1) * (k + 1) := by rw [Nat.add_mul, Nat.one_mul]
                omega
              have hU_eq : cardPred r1 U = (k + 1) * (k + 1) := by omega
              rcases twoflow_critical_disjoint P hNMP hk hr1 hlo hhi S S1 hs_eq hU_eq hS1_card hU1_card with
                heq | ⟨_, hdisjU⟩
              · -- `S = S1` (`U = U1`): show `B0 ∪ {F0.pi u_ip1} ⊆ T`, giving `|T| ≥ k + 2`!
                have hU_eq_U1 : ∀ u, U u ↔ U1 u := fun u =>
                  ⟨fun ⟨x, hx, hxu⟩ => ⟨x, (heq x).mp hx, hxu⟩,
                   fun ⟨x, hx, hxu⟩ => ⟨x, (heq x).mpr hx, hxu⟩⟩
                have hB0_in_T : ∀ y, F0.bigSet y → T y := by
                  intro y hyB0
                  -- Pick `u ∈ F0.pi⁻¹(y)` with `u ≠ u_i` (exists since `|F0.pi⁻¹(y)| = k + 1 ≥ 2`)!
                  have hex_u : ∃ u : Fin r1, F0.pi u = y ∧ u ≠ u_i := by
                    apply Classical.byContradiction; intro hno
                    have hle : cardPred r1 (fun u => F0.pi u = y) ≤ cardPred r1 (fun u => u = u_i) :=
                      cardPred_mono _ _ (fun u hu => Classical.byContradiction (fun hne => hno ⟨u, hu, hne⟩))
                    have h1 : cardPred r1 (fun u => u = u_i) = 1 := cardPred_singleton u_i
                    have hb := (hF0_big_iff y).mp hyB0; omega
                  rcases hex_u with ⟨u, hu_pi, hu_ne⟩
                  have hu_U1 : U1 u := (hU1_F0 u).mpr (hu_pi.symm ▸ hyB0)
                  have hu_nsuf : ¬ inSuf u := by
                    rintro ⟨j, hji, hj⟩
                    by_cases hje : j = i
                    · subst hje; exact hu_ne (Option.some.inj (hj.symm.trans hui_fwd))
                    · exact hinSuf_after_i j u (by omega) hj hu_U1
                  have hu_nem : u ≠ u_m := fun h => hu_nsuf (h ▸ hum_inSuf)
                  have hpi_u : piS u = y := by dsimp [piS, nextMap]; simp [hu_nem, hu_nsuf, hu_pi]
                  exact hpi_u ▸ hU_sub u ((hU_eq_U1 u).mpr hu_U1)
                have hynew_in_T : T (F0.pi u_ip1) := hpiS_ui ▸ hU_sub u_i ((hU_eq_U1 u_i).mpr hui_U)
                have hlt_T := cardPred_lt_of_strict_sub F0.bigSet T hB0_in_T (F0.pi u_ip1) hynew_in_T hynew_nB0
                omega
              · -- `S ≠ S1` (`U ∩ U1 = ∅`): inside `U`, EVERY `y ∈ T` has at most `k` elements of `U`!
                have hfib_U_le : ∀ y : Fin r0, cardPred r1 (fun u => U u ∧ piS u = y) ≤ k := by
                  intro y
                  by_cases he : 0 < exc y
                  · -- Every `u` with `piS u = y` has `u ∈ U1 ∨ u = u_m`, so `U u ∧ piS u = y` implies `u = u_m`!
                    have hle1 : cardPred r1 (fun u => U u ∧ piS u = y) ≤ cardPred r1 (fun u => u = u_m) :=
                      cardPred_mono _ _ (fun u ⟨hUu, hpu⟩ =>
                        (hexc_in_U1m u (hpu.symm ▸ he)).resolve_left (fun hU1 => hdisjU u ⟨hUu, hU1⟩))
                    have h1 : cardPred r1 (fun u => u = u_m) = 1 := cardPred_singleton u_m
                    omega
                  · have hle_f : cardPred r1 (fun u => U u ∧ piS u = y) ≤ cardPred r1 (fun u => piS u = y) :=
                      cardPred_mono _ _ (fun _ h => h.2)
                    have := hfib_exc y; omega
                have hU_le_kT : cardPred r1 U ≤ k * cardPred r0 T := by
                  have h1 := sumFin_cardPred_fiber piS U
                  have h2 : sumFin (fun y : Fin r0 => cardPred r1 (fun u => U u ∧ piS u = y)) ≤
                      sumFin (fun y : Fin r0 => if T y then k else 0) := by
                    apply sumFin_le; intro y
                    by_cases hTy : T y
                    · simp only [hTy, ite_true]; exact hfib_U_le y
                    · simp only [hTy, ite_false]
                      have hz : cardPred r1 (fun u => U u ∧ piS u = y) = 0 :=
                        (cardPred_eq_zero_iff _).mpr (fun u ⟨hUu, hp⟩ => hTy (hp ▸ hU_sub u hUu))
                      omega
                  have h3 : sumFin (fun y : Fin r0 => if T y then k else 0) = k * cardPred r0 T := by
                    have : sumFin (fun y : Fin r0 => if T y then k else 0) =
                        sumFin (fun y : Fin r0 => k * (if T y then 1 else 0)) :=
                      sumFin_congr _ _ (fun y => by by_cases h : T y <;> simp [h])
                    rw [this, sumFin_mul_left]; rfl
                  omega
                have hle_kk : k * cardPred r0 T ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
                have hlt_sq : k * (k + 1) < (k + 1) * (k + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
                omega

end Griggs
