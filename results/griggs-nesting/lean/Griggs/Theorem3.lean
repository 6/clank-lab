import Griggs.Hall
import GriggsBalancedFlow

/-!
# Theorem 3 (`thm:higher`): Higher-Rank Coupled Flows

Proves all three parts (a), (b), (c) of **Theorem 3 (`thm:higher`)** (and their poset duals)
for rank-unimodal NMP posets `P ∈ NM(r_0, r_1, ..., r_{h-1}, r_0)` (`h ≥ 3`) from first
principles with **zero external hypotheses**:
1. `bipartite_star_partition`: if `E : BipGraph a b` has NMP and `a ∣ b`, `B` partitions into
   `a` disjoint stars of size `b / a`.
2. `divisibility_forest`: iterates `bipartite_star_partition` across levels `1..L` to build a
   spanning forest `T` of `r_1` rooted trees, each with `r_L / r_1` leaves, plus a canonical
   nested suffix-chain peeling `leafOf` realizing any designated leaf `choice(u) ∈ Leaves(u)`.
3. `thm_higher_a`, `thm_higher_b`, `thm_higher_c`, and combined `thm_higher`.
-/

namespace Griggs

open Classical

/-! ## Part 1: Bipartite Equal-Star Partition (`a ∣ b`) -/

private inductive StarNode (a b : Nat) where
  | s | t
  | left (u : Fin a)
  | right (v : Fin b)
  deriving DecidableEq

private def starSize (a b : Nat) : Nat := 2 + a + b

private def starEnc {a b : Nat} : StarNode a b → Fin (starSize a b)
  | .s => ⟨0, by unfold starSize; omega⟩
  | .t => ⟨1, by unfold starSize; omega⟩
  | .left u => ⟨2 + u.val, by unfold starSize; omega⟩
  | .right v => ⟨2 + a + v.val, by unfold starSize; omega⟩

private def starDec {a b : Nat} (x : Fin (starSize a b)) : StarNode a b :=
  if h0 : x.val = 0 then .s
  else if h1 : x.val = 1 then .t
  else if h2 : x.val < 2 + a then .left ⟨x.val - 2, by omega⟩
  else .right ⟨x.val - (2 + a), by have hx := x.isLt; unfold starSize at hx; omega⟩

private theorem starDec_enc {a b : Nat} (n : StarNode a b) : starDec (starEnc n) = n := by
  cases n with
  | s => rfl
  | t => rfl
  | left u =>
    unfold starEnc starDec
    have h0 : ¬ (2 + u.val = 0) := by omega
    have h1 : ¬ (2 + u.val = 1) := by omega
    have h2 : 2 + u.val < 2 + a := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | right v =>
    unfold starEnc starDec
    have h0 : ¬ (2 + a + v.val = 0) := by omega
    have h1 : ¬ (2 + a + v.val = 1) := by omega
    have h2 : ¬ (2 + a + v.val < 2 + a) := by omega
    simp only [h0, h1, h2, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem starEnc_dec {a b : Nat} (x : Fin (starSize a b)) : starEnc (starDec x) = x := by
  unfold starDec
  split
  · next h => exact Fin.ext (by dsimp [starEnc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [starEnc]; omega)
    · split
      · exact Fin.ext (by dsimp [starEnc]; omega)
      · exact Fin.ext (by dsimp [starEnc]; omega)

private theorem starSum_single {a b : Nat} (g : Fin (starSize a b) → Nat)
    (node : StarNode a b) (hzero : ∀ y, starDec y ≠ node → g y = 0) :
    sumFin g = g (starEnc node) :=
  sumFin_eq_single g (starEnc node) (fun y hy => hzero y (fun h => hy (by rw [← starEnc_dec y, h])))

private theorem starSum_layer {a b len : Nat} (g : Fin (starSize a b) → Nat)
    (ctor : Fin len → StarNode a b) (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ y, (∀ i, starDec y ≠ ctor i) → g y = 0) :
    sumFin g = sumFin (fun i => g (starEnc (ctor i))) := by
  let emb : Fin len → Fin (starSize a b) := fun i => starEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg starDec h; simp only [emb, starDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro y
  by_cases hex : ∃ i, emb i = y
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero y (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, starEnc_dec]⟩)

/-- If `E : BipGraph a b` has NMP and `a ∣ b` (`0 < a`, `0 < b`), then `Fin b` partitions into
    `a` disjoint stars of equal size `b / a`. -/
theorem bipartite_star_partition {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (E : BipGraph a b) (hNMP : BipHasNMP E) (hdvd : a ∣ b) :
    ∃ par : Fin b → Fin a, (∀ v, E (par v) v) ∧ (∀ u, cardPred b (fun v => par v = u) = b / a) := by
  rcases hdvd with ⟨c, hbc⟩
  have hc_eq : b / a = c := by rw [hbc, Nat.mul_div_cancel_left c ha]
  rcases uniform_nmp_flow ha hb E hNMP with ⟨w, hw_supp, hw_row, hw_col⟩
  let loN : StarNode a b → StarNode a b → Nat
    | .s, .left _ => c
    | .right _, .t => 1
    | .t, .s => b
    | _, _ => 0
  let hiN : StarNode a b → StarNode a b → Nat
    | .s, .left _ => c
    | .left u, .right v => if E u v then 1 else 0
    | .right _, .t => 1
    | .t, .s => b
    | _, _ => 0
  let fN : StarNode a b → StarNode a b → Nat
    | .s, .left _ => b
    | .left u, .right v => w u v
    | .right _, .t => a
    | .t, .s => a * b
    | _, _ => 0
  let lo : Fin (starSize a b) → Fin (starSize a b) → Nat := fun x y => loN (starDec x) (starDec y)
  let hi : Fin (starSize a b) → Fin (starSize a b) → Nat := fun x y => hiN (starDec x) (starDec y)
  let f : Fin (starSize a b) → Fin (starSize a b) → Nat := fun x y => fN (starDec x) (starDec y)
  have hlo : ∀ x y, a * lo x y ≤ f x y := by
    intro x y; dsimp [lo, f]
    cases starDec x <;> cases starDec y <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
    · omega
    · exact Nat.le_refl _
    · rw [Nat.mul_one]; exact Nat.le_refl _
  have hhi : ∀ x y, f x y ≤ a * hi x y := by
    intro x y; dsimp [hi, f]
    cases starDec x <;> cases starDec y <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
    · omega
    · exact Nat.le_refl _
    · rename_i u v
      by_cases he : E u v
      · simp only [he, ite_true, Nat.mul_one]
        have := sumFin_single_le (fun u' => w u' v) u; rw [hw_col v] at this; exact this
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w u v = 0 := Classical.byContradiction (fun hnz => he (hw_supp u v (Nat.pos_of_ne_zero hnz)))
        rw [hw0]; exact Nat.le_refl 0
    · rw [Nat.mul_one]; exact Nat.le_refl _
  have hcons : ∀ x : Fin (starSize a b), sumFin (fun y => f x y) = sumFin (fun y => f y x) := by
    intro x
    cases hx : starDec x with
    | s =>
      have hout : sumFin (fun y => f x y) = a * b := by
        rw [starSum_layer _ StarNode.left (fun _ _ h => by cases h; rfl) (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          rename_i u; exact (hy u hdy).elim)]
        simp only [f, hx, starDec_enc, fN]; exact sumFin_const a b
      have hin : sumFin (fun y => f y x) = a * b := by
        rw [starSum_single _ .t (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          exact (hy hdy).elim)]
        simp only [f, hx, starDec_enc, fN]
      rw [hout, hin]
    | t =>
      have hout : sumFin (fun y => f x y) = a * b := by
        rw [starSum_single _ .s (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          exact (hy hdy).elim)]
        simp only [f, hx, starDec_enc, fN]
      have hin : sumFin (fun y => f y x) = b * a := by
        rw [starSum_layer _ StarNode.right (fun _ _ h => by cases h; rfl) (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          rename_i v; exact (hy v hdy).elim)]
        simp only [f, hx, starDec_enc, fN]; exact sumFin_const b a
      rw [hout, hin, Nat.mul_comm]
    | left u =>
      have hout : sumFin (fun y => f x y) = b := by
        rw [starSum_layer _ StarNode.right (fun _ _ h => by cases h; rfl) (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          rename_i v; exact (hy v hdy).elim)]
        simp only [f, hx, starDec_enc, fN]; exact hw_row u
      have hin : sumFin (fun y => f y x) = b := by
        rw [starSum_single _ .s (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          exact (hy hdy).elim)]
        simp only [f, hx, starDec_enc, fN]
      rw [hout, hin]
    | right v =>
      have hout : sumFin (fun y => f x y) = a := by
        rw [starSum_single _ .t (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          exact (hy hdy).elim)]
        simp only [f, hx, starDec_enc, fN]
      have hin : sumFin (fun y => f y x) = a := by
        rw [starSum_layer _ StarNode.left (fun _ _ h => by cases h; rfl) (fun y hy => by
          dsimp [f]; rw [hx]; cases hdy : starDec y <;> try rfl
          rename_i u; exact (hy u hdy).elim)]
        simp only [f, hx, starDec_enc, fN]; exact hw_col v
      rw [hout, hin]
  rcases hoffman_circulation ha (by unfold starSize; omega) ⟨f, hlo, hhi, hcons⟩ with ⟨ic⟩
  let F : StarNode a b → StarNode a b → Nat := fun x y => ic.F (starEnc x) (starEnc y)
  have hF_zero : ∀ x y, hiN (starDec x) (starDec y) = 0 → ic.F x y = 0 := fun x y h => by
    have := ic.hi x y; dsimp [hi] at this; omega
  have hF_sl : ∀ u, F .s (.left u) = c := fun u => by
    have h1 := ic.lo (starEnc .s) (starEnc (.left u)); have h2 := ic.hi (starEnc .s) (starEnc (.left u))
    simp only [lo, hi, starDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_rt : ∀ v, F (.right v) .t = 1 := fun v => by
    have h1 := ic.lo (starEnc (.right v)) (starEnc .t); have h2 := ic.hi (starEnc (.right v)) (starEnc .t)
    simp only [lo, hi, starDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hcons_l : ∀ u, sumFin (fun v => F (.left u) (.right v)) = c := fun u => by
    have hc := ic.cons (starEnc (.left u))
    rw [starSum_layer _ StarNode.right (fun _ _ h => by cases h; rfl) (fun y hy => hF_zero _ _ (by
      rw [starDec_enc]; cases hdy : starDec y <;> try rfl
      rename_i v; exact (hy v hdy).elim))] at hc
    rw [starSum_single _ .s (fun y hy => hF_zero _ _ (by
      rw [starDec_enc]; cases hdy : starDec y <;> try rfl
      exact (hy hdy).elim))] at hc
    have := hF_sl u; dsimp [F] at this ⊢; omega
  have hcons_r : ∀ v, sumFin (fun u => F (.left u) (.right v)) = 1 := fun v => by
    have hc := ic.cons (starEnc (.right v))
    rw [starSum_single _ .t (fun y hy => hF_zero _ _ (by
      rw [starDec_enc]; cases hdy : starDec y <;> try rfl
      exact (hy hdy).elim))] at hc
    rw [starSum_layer _ StarNode.left (fun _ _ h => by cases h; rfl) (fun y hy => hF_zero _ _ (by
      rw [starDec_enc]; cases hdy : starDec y <;> try rfl
      rename_i u; exact (hy u hdy).elim))] at hc
    have := hF_rt v; dsimp [F] at this ⊢; omega
  have hex_par : ∀ v : Fin b, ∃ u : Fin a, F (.left u) (.right v) = 1 ∧ ∀ u', u' ≠ u → F (.left u') (.right v) = 0 :=
    fun v => exists_unique_of_sumFin_eq_one _ (hcons_r v)
  let par : Fin b → Fin a := fun v => Classical.choose (hex_par v)
  have hpar_spec : ∀ v, F (.left (par v)) (.right v) = 1 ∧ ∀ u', u' ≠ par v → F (.left u') (.right v) = 0 :=
    fun v => Classical.choose_spec (hex_par v)
  refine ⟨par, ?_, ?_⟩
  · intro v
    have h2 := ic.hi (starEnc (.left (par v))) (starEnc (.right v))
    simp only [hi, starDec_enc, hiN] at h2
    have h1 := (hpar_spec v).1; dsimp [F] at h1
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; omega
  · intro u
    rw [hc_eq, ← hcons_l u]; unfold cardPred; apply sumFin_congr; intro v
    by_cases hv : par v = u
    · simp only [hv, ite_true]; exact (hv ▸ (hpar_spec v).1).symm
    · simp only [hv, ite_false]; exact ((hpar_spec v).2 u (fun h => hv h.symm)).symm

/-! ## Part 2: Divisibility Forest and Canonical Suffix-Chain Peeling -/

/-- A divisibility forest on levels `1 .. L` of `P : GradedPoset h r`:
    - `anc j v` gives the ancestor at level `j` (`1 ≤ j ≤ L`) of leaf `v ∈ L_L`,
    - `anc L v = v`, `anc j₁ v ≤ anc j₂ v` in `P` for `j₁ ≤ j₂`,
    - every root `u ∈ L_1` has `r L / r 1` leaves `v` with `anc 1 v = u`,
    - for any designated leaf function `choice : L_1 → L_L` with `anc 1 (choice u) = u`,
      we can peel `L_1 ∪ ... ∪ L_L` into `r L` chains (one per leaf `v ∈ L_L`) whose
      rank sets are suffix intervals `{start(v), ..., L}`, with `choice u` starting at `1`. -/
structure DivForest {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) (L : Nat) (hL : L < h) where
  anc : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hj2 : j ≤ L), Fin (r ⟨L, by omega⟩) → Fin (r ⟨j, by omega⟩)
  anc_top : ∀ (h1 : 1 ≤ L) (v : Fin (r ⟨L, by omega⟩)), anc L h1 (Nat.le_refl L) v = v
  anc_le : ∀ (j₁ j₂ : Nat) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ L) (v : Fin (r ⟨L, by omega⟩)),
    P.le ⟨⟨j₁, by omega⟩, anc j₁ h1 (Nat.le_trans h12 h2) v⟩ ⟨⟨j₂, by omega⟩, anc j₂ (Nat.le_trans h1 h12) h2 v⟩
  root_card : ∀ (h1 : 1 ≤ L) (u : Fin (r ⟨1, by omega⟩)),
    cardPred (r ⟨L, by omega⟩) (fun v => anc 1 (Nat.le_refl 1) h1 v = u) = r ⟨L, by omega⟩ / r ⟨1, by omega⟩
  peel : ∀ (h1 : 1 ≤ L) (choice : Fin (r ⟨1, by omega⟩) → Fin (r ⟨L, by omega⟩)),
    (∀ u, anc 1 (Nat.le_refl 1) h1 (choice u) = u) →
    ∃ (leafOf : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hj2 : j ≤ L), Fin (r ⟨j, by omega⟩) → Fin (r ⟨L, by omega⟩)),
      (∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ L) (x : Fin (r ⟨j, by omega⟩)),
        anc j hj1 hj2 (leafOf j hj1 hj2 x) = x) ∧
      (∀ (j₁ j₂ : Nat) (h1a : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ L) (x : Fin (r ⟨j₁, by omega⟩)),
        ∃ y : Fin (r ⟨j₂, by omega⟩), leafOf j₂ (Nat.le_trans h1a h12) h2 y = leafOf j₁ h1a (Nat.le_trans h12 h2) x) ∧
      (∀ u, leafOf 1 (Nat.le_refl 1) h1 u = choice u) ∧
      (∀ v, leafOf L h1 (Nat.le_refl L) v = v)

/-- Build a `DivForest P L hL` by induction on `L ≥ 1` whenever `r j ∣ r (j + 1)` for `1 ≤ j < L`. -/
theorem build_divForest {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r) (hNMP : HasNMP P) :
    ∀ (L : Nat) (hL1 : 1 ≤ L) (hL : L < h),
      (∀ (j : Nat) (_hj1 : 1 ≤ j) (_hj2 : j < L), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩) →
      Nonempty (DivForest P L hL) := by
  intro L
  induction L with
  | zero => intro hL1; omega
  | succ k ih =>
    intro hL1 hL hdvd
    by_cases hk0 : k = 0
    · -- Base case `L = 1`: trivial forest of isolated roots
      subst hk0
      refine ⟨{
        anc := fun j hj1 hj2 v => by
          have hj : j = 1 := by omega
          subst hj; exact v
        anc_top := fun _ _ => rfl
        anc_le := fun j₁ j₂ h1 h12 h2 v => by
          have h1' : j₁ = 1 := by omega
          have h2' : j₂ = 1 := by omega
          subst h1'; subst h2'; exact P.le_refl _
        root_card := fun _ u => by
          rw [Nat.div_self (P.pos ⟨1, by omega⟩)]
          exact cardPred_singleton u
        peel := fun _ choice hch => by
          have hch_id : ∀ u, choice u = u := hch
          refine ⟨fun j hj1 hj2 x => by
              have hj : j = 1 := by omega
              subst hj; exact x,
            fun j hj1 hj2 x => by
              have hj : j = 1 := by omega
              subst hj; rfl,
            fun j₁ j₂ h1a h12 h2 x => by
              have h1' : j₁ = 1 := by omega
              have h2' : j₂ = 1 := by omega
              subst h1'; subst h2'; exact ⟨x, rfl⟩,
            fun u => (hch_id u).symm,
            fun _ => rfl⟩
      }⟩
    · -- Inductive step `L = k + 1` with `k ≥ 1`
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < h := by omega
      rcases ih hk1 hk_lt (fun j hj1 hj2 => hdvd j hj1 (by omega)) with ⟨Fk⟩
      -- Star-partition `L_{k+1}` over `L_k`
      have hdvd_k : r ⟨k, by omega⟩ ∣ r ⟨k + 1, by omega⟩ := hdvd k hk1 (by omega)
      rcases bipartite_star_partition (P.pos ⟨k, by omega⟩) (P.pos ⟨k + 1, by omega⟩)
        (P.layer ⟨k, by omega⟩ ⟨k + 1, by omega⟩)
        (hNMP.layer_nmp (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) (by dsimp [Fin.lt_def]; omega))
        hdvd_k with ⟨par, hpar_edge, hpar_card⟩
      have hc_pos : 0 < r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩ := by
        rcases hdvd_k with ⟨c, hc⟩
        have hpos_kp1 := P.pos ⟨k + 1, by omega⟩
        rw [hc, Nat.mul_div_cancel_left c (P.pos ⟨k, by omega⟩)]
        cases c with | zero => rw [Nat.mul_zero] at hc; omega | succ _ => omega
      have hpar_nonempty : ∀ w : Fin (r ⟨k, by omega⟩), ∃ v : Fin (r ⟨k + 1, by omega⟩), par v = w := fun w =>
        (cardPred_pos_iff _).mp (by rw [hpar_card w]; exact hc_pos)
      -- Define `anc` on `1 .. k + 1`
      let anc' : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hj2 : j ≤ k + 1), Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨j, by omega⟩) :=
        fun j hj1 hj2 v =>
          if hjk : j ≤ k then Fk.anc j hj1 hjk (par v)
          else (by
            have heq : j = k + 1 := by omega
            subst heq; exact v)
      have hanc'_le_k : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) (v : Fin (r ⟨k + 1, by omega⟩)),
          anc' j hj1 (by omega) v = Fk.anc j hj1 hjk (par v) := fun j hj1 hjk v => by
        simp only [anc', hjk, dite_true]
      have hanc'_top : ∀ (v : Fin (r ⟨k + 1, by omega⟩)), anc' (k + 1) hL1 (Nat.le_refl _) v = v := fun v => by
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [anc', hnot, dite_false]
      -- Prove `root_card` at `k + 1`
      have hroot_card : ∀ u : Fin (r ⟨1, by omega⟩),
          cardPred (r ⟨k + 1, by omega⟩) (fun v => anc' 1 (Nat.le_refl 1) hL1 v = u) =
          r ⟨k + 1, by omega⟩ / r ⟨1, by omega⟩ := fun u => by
        have hfib := sumFin_cardPred_fiber par (fun v => anc' 1 (Nat.le_refl 1) hL1 v = u)
        rw [← hfib]
        have hsum_eq : sumFin (fun w : Fin (r ⟨k, by omega⟩) =>
            cardPred (r ⟨k + 1, by omega⟩) (fun v => anc' 1 (Nat.le_refl 1) hL1 v = u ∧ par v = w)) =
            sumFin (fun w : Fin (r ⟨k, by omega⟩) =>
              if Fk.anc 1 (Nat.le_refl 1) hk1 w = u then r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩ else 0) := by
          apply sumFin_congr; intro w
          by_cases hw : Fk.anc 1 (Nat.le_refl 1) hk1 w = u
          · simp only [hw, ite_true, ← hpar_card w]
            apply cardPred_congr; intro v; constructor
            · rintro ⟨_, hp⟩; exact hp
            · intro hp; refine ⟨?_, hp⟩; rw [hanc'_le_k 1 (Nat.le_refl 1) hk1 v, hp]; exact hw
          · simp only [hw, ite_false]
            exact (cardPred_eq_zero_iff _).mpr (fun v ⟨ha, hp⟩ => by
              rw [hanc'_le_k 1 (Nat.le_refl 1) hk1 v, hp] at ha; exact hw ha)
        rw [hsum_eq]
        have hmul : sumFin (fun w : Fin (r ⟨k, by omega⟩) =>
            if Fk.anc 1 (Nat.le_refl 1) hk1 w = u then r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩ else 0) =
            (r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩) *
              cardPred (r ⟨k, by omega⟩) (fun w => Fk.anc 1 (Nat.le_refl 1) hk1 w = u) := by
          have h1 : sumFin (fun w : Fin (r ⟨k, by omega⟩) =>
              if Fk.anc 1 (Nat.le_refl 1) hk1 w = u then r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩ else 0) =
              sumFin (fun w : Fin (r ⟨k, by omega⟩) =>
                (r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩) * (if Fk.anc 1 (Nat.le_refl 1) hk1 w = u then 1 else 0)) := by
            apply sumFin_congr; intro w; split <;> simp
          rw [h1, sumFin_mul_left]
          exact congrArg ((r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩) * ·) (by
            unfold cardPred; apply sumFin_congr; intro w
            by_cases hw : Fk.anc 1 (Nat.le_refl 1) hk1 w = u <;> simp [hw])
        rw [hmul, Fk.root_card hk1 u]
        -- Divisibility chain: `(r_{k+1}/r_k) * (r_k/r_1) = r_{k+1}/r_1`
        have hdvd_1k : r ⟨1, by omega⟩ ∣ r ⟨k, by omega⟩ := by
          have hchain : ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ k), r ⟨1, by omega⟩ ∣ r ⟨m, by omega⟩ := by
            intro m; induction m with
            | zero => intro h; omega
            | succ m' ihm =>
              intro hm1 hmk
              by_cases hm0 : m' = 0
              · subst hm0; exact Nat.dvd_refl _
              · exact Nat.dvd_trans (ihm (by omega) (by omega)) (hdvd m' (by omega) (by omega))
          exact hchain k hk1 (Nat.le_refl k)
        rcases hdvd_1k with ⟨c1, hc1⟩
        rcases hdvd_k with ⟨c2, hc2⟩
        have h1 : r ⟨k, by omega⟩ / r ⟨1, by omega⟩ = c1 := by
          rw [hc1, Nat.mul_div_cancel_left c1 (P.pos ⟨1, by omega⟩)]
        have h2 : r ⟨k + 1, by omega⟩ / r ⟨k, by omega⟩ = c2 := by
          rw [hc2, Nat.mul_div_cancel_left c2 (P.pos ⟨k, by omega⟩)]
        have h3 : r ⟨k + 1, by omega⟩ / r ⟨1, by omega⟩ = c1 * c2 := by
          rw [hc2, hc1, Nat.mul_assoc, Nat.mul_div_cancel_left (c1 * c2) (P.pos ⟨1, by omega⟩)]
        rw [h1, h2, h3, Nat.mul_comm]
      refine ⟨{
        anc := anc'
        anc_top := fun _ v => hanc'_top v
        anc_le := fun j₁ j₂ h1 h12 h2 v => by
          by_cases hj2k : j₂ ≤ k
          · have hj1k : j₁ ≤ k := Nat.le_trans h12 hj2k
            rw [hanc'_le_k j₁ h1 hj1k v, hanc'_le_k j₂ (Nat.le_trans h1 h12) hj2k v]
            exact Fk.anc_le j₁ j₂ h1 h12 hj2k (par v)
          · have hj2_eq : j₂ = k + 1 := by omega
            subst hj2_eq; rw [hanc'_top v]
            by_cases hj1k : j₁ ≤ k
            · rw [hanc'_le_k j₁ h1 hj1k v]
              have hstep1 := Fk.anc_le j₁ k h1 hj1k (Nat.le_refl k) (par v)
              rw [Fk.anc_top hk1 (par v)] at hstep1
              exact P.le_trans _ _ _ hstep1 (hpar_edge v)
            · have hj1_eq : j₁ = k + 1 := by omega
              subst hj1_eq; rw [hanc'_top v]; exact P.le_refl _
        root_card := fun _ u => hroot_card u
        peel := fun _ choice hch => by
          -- Peel levels `1 .. k` with `choice_k u := par (choice u)`, then extend `k → k + 1` via `fav`!
          let choice_k : Fin (r ⟨1, by omega⟩) → Fin (r ⟨k, by omega⟩) := fun u => par (choice u)
          have hch_k : ∀ u, Fk.anc 1 (Nat.le_refl 1) hk1 (choice_k u) = u := fun u => by
            have := hch u; rw [hanc'_le_k 1 (Nat.le_refl 1) hk1 (choice u)] at this; exact this
          rcases Fk.peel hk1 choice_k hch_k with ⟨leafK, hK_anc, hK_mono, hK_root, hK_top⟩
          -- For each `w ∈ L_k`, pick favorite child `fav w ∈ L_{k+1}` (`par (fav w) = w`):
          -- if `w = choice_k u` for some `u ∈ L_1` (unique since `Fk.anc 1 w = u`!), pick `choice u`!
          let fav : Fin (r ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) := fun w =>
            if hu : ∃ u : Fin (r ⟨1, by omega⟩), choice_k u = w then choice (Classical.choose hu)
            else Classical.choose (hpar_nonempty w)
          have hfav_par : ∀ w, par (fav w) = w := fun w => by
            dsimp [fav]
            by_cases hu : ∃ u : Fin (r ⟨1, by omega⟩), choice_k u = w
            · simp only [hu, dite_true]; exact Classical.choose_spec hu
            · simp only [hu, dite_false]; exact Classical.choose_spec (hpar_nonempty w)
          have hfav_ch : ∀ u, fav (choice_k u) = choice u := fun u => by
            have hu : ∃ u' : Fin (r ⟨1, by omega⟩), choice_k u' = choice_k u := ⟨u, rfl⟩
            have huniq : Classical.choose hu = u := by
              have h1 := congrArg (Fk.anc 1 (Nat.le_refl 1) hk1) (Classical.choose_spec hu)
              rw [hch_k, hch_k] at h1; exact h1
            simp only [fav, hu, dite_true, huniq]
          let leaf' : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hj2 : j ≤ k + 1), Fin (r ⟨j, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) :=
            fun j hj1 hj2 x =>
              if hjk : j ≤ k then fav (leafK j hj1 hjk x)
              else (by
                have heq : j = k + 1 := by omega
                subst heq; exact x)
          have hleaf'_le_k : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) (x : Fin (r ⟨j, by omega⟩)),
              leaf' j hj1 (by omega) x = fav (leafK j hj1 hjk x) := fun j hj1 hjk x => by
            simp only [leaf', hjk, dite_true]
          have hleaf'_top : ∀ v, leaf' (k + 1) hL1 (Nat.le_refl _) v = v := fun v => by
            have hnot : ¬ (k + 1 ≤ k) := by omega
            simp only [leaf', hnot, dite_false]
          refine ⟨leaf', ?_, ?_, ?_, hleaf'_top⟩
          · intro j hj1 hj2 x
            by_cases hjk : j ≤ k
            · rw [hleaf'_le_k j hj1 hjk x, hanc'_le_k j hj1 hjk _, hfav_par, hK_anc j hj1 hjk x]
            · have heq : j = k + 1 := by omega
              subst heq; rw [hleaf'_top, hanc'_top]
          · intro j₁ j₂ h1a h12 h2 x
            by_cases hj2k : j₂ ≤ k
            · have hj1k : j₁ ≤ k := Nat.le_trans h12 hj2k
              rcases hK_mono j₁ j₂ h1a h12 hj2k x with ⟨y, hy⟩
              exact ⟨y, by rw [hleaf'_le_k j₂ _ hj2k y, hleaf'_le_k j₁ h1a hj1k x, hy]⟩
            · have hj2_eq : j₂ = k + 1 := by omega
              subst hj2_eq
              exact ⟨leaf' j₁ h1a (Nat.le_trans h12 h2) x, hleaf'_top _⟩
          · intro u
            rw [hleaf'_le_k 1 (Nat.le_refl 1) hk1 u, hK_root u, hfav_ch u]
      }⟩

/-! ## Part 3: Contracted Network `H` Helper (Shared by Parts (a), (b), (c)) -/

private inductive HrHNode (r0 r1 : Nat) where
  | s | t
  | h0 (x : Fin r0)
  | h1i (u : Fin r1)
  | h1o (u : Fin r1)
  | h3 (y : Fin r0)
  deriving DecidableEq

private def hrHSize (r0 r1 : Nat) : Nat := 2 + r0 + r1 + r1 + r0

private def hrHEnc {r0 r1 : Nat} : HrHNode r0 r1 → Fin (hrHSize r0 r1)
  | .s => ⟨0, by unfold hrHSize; omega⟩
  | .t => ⟨1, by unfold hrHSize; omega⟩
  | .h0 x => ⟨2 + x.val, by unfold hrHSize; omega⟩
  | .h1i u => ⟨2 + r0 + u.val, by unfold hrHSize; omega⟩
  | .h1o u => ⟨2 + r0 + r1 + u.val, by unfold hrHSize; omega⟩
  | .h3 y => ⟨2 + r0 + r1 + r1 + y.val, by unfold hrHSize; omega⟩

private def hrHDec {r0 r1 : Nat} (a : Fin (hrHSize r0 r1)) : HrHNode r0 r1 :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h0 : a.val < 2 + r0 then .h0 ⟨a.val - 2, by omega⟩
  else if h1i : a.val < 2 + r0 + r1 then .h1i ⟨a.val - (2 + r0), by omega⟩
  else if h1o : a.val < 2 + r0 + r1 + r1 then .h1o ⟨a.val - (2 + r0 + r1), by omega⟩
  else .h3 ⟨a.val - (2 + r0 + r1 + r1), by have ha := a.isLt; unfold hrHSize at ha; omega⟩

private theorem hrHDec_enc {r0 r1 : Nat} (x : HrHNode r0 r1) : hrHDec (hrHEnc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | h0 i =>
    unfold hrHEnc hrHDec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h1i i =>
    unfold hrHEnc hrHDec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h1o i =>
    unfold hrHEnc hrHDec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h3 i =>
    unfold hrHEnc hrHDec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    simp only [h0, h1, h2, h3, h4, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem hrHEnc_dec {r0 r1 : Nat} (a : Fin (hrHSize r0 r1)) : hrHEnc (hrHDec a) = a := by
  unfold hrHDec
  split
  · next h => exact Fin.ext (by dsimp [hrHEnc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [hrHEnc]; omega)
    · split
      · exact Fin.ext (by dsimp [hrHEnc]; omega)
      · split
        · exact Fin.ext (by dsimp [hrHEnc]; omega)
        · split
          · exact Fin.ext (by dsimp [hrHEnc]; omega)
          · exact Fin.ext (by dsimp [hrHEnc]; omega)

private theorem hrHSum_single {r0 r1 : Nat} (g : Fin (hrHSize r0 r1) → Nat)
    (node : HrHNode r0 r1) (hzero : ∀ b, hrHDec b ≠ node → g b = 0) :
    sumFin g = g (hrHEnc node) :=
  sumFin_eq_single g (hrHEnc node) (fun b hb => hzero b (fun h => hb (by rw [← hrHEnc_dec b, h])))

private theorem hrHSum_layer {r0 r1 len : Nat} (g : Fin (hrHSize r0 r1) → Nat)
    (ctor : Fin len → HrHNode r0 r1) (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, hrHDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (hrHEnc (ctor i))) := by
  let emb : Fin len → Fin (hrHSize r0 r1) := fun i => hrHEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg hrHDec h; simp only [emb, hrHDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, hrHEnc_dec]⟩)

/-- Reusable contracted `H`-network extraction: given a `q`-flow `(f01, f13)` through `L_1`
    with `∑_u f01 x u = q`, `∑_x f01 x u = ∑_y f13 u y ≤ q`, and `∑_u f13 u y = q`,
    extracts `r0` vertex-disjoint paths `(x, uOf x, yOf x)` with `f01 x (uOf x) > 0`
    and `f13 (uOf x) (yOf x) > 0`. -/
theorem extract_disjoint_three_paths {r0 r1 q : Nat} (hq : 0 < q)
    (f01 : Fin r0 → Fin r1 → Nat) (f13 : Fin r1 → Fin r0 → Nat)
    (h0 : ∀ x, sumFin (fun u => f01 x u) = q)
    (h1 : ∀ u, sumFin (fun x => f01 x u) = sumFin (fun y => f13 u y))
    (h1_le : ∀ u, sumFin (fun x => f01 x u) ≤ q)
    (h3 : ∀ y, sumFin (fun u => f13 u y) = q) :
    ∃ (uOf : Fin r0 → Fin r1) (yOf : Fin r0 → Fin r0),
      (∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂) ∧
      (∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂) ∧
      (∀ x, 0 < f01 x (uOf x)) ∧
      (∀ x, 0 < f13 (uOf x) (yOf x)) := by
  let loHN : HrHNode r0 r1 → HrHNode r0 r1 → Nat
    | .s, .h0 _ => 1
    | .h3 _, .t => 1
    | .t, .s => r0
    | _, _ => 0
  let hiHN : HrHNode r0 r1 → HrHNode r0 r1 → Nat
    | .s, .h0 _ => 1
    | .h0 x, .h1i u => if 0 < f01 x u then 1 else 0
    | .h1i u, .h1o u' => if u = u' then 1 else 0
    | .h1o u, .h3 y => if 0 < f13 u y then 1 else 0
    | .h3 _, .t => 1
    | .t, .s => r0
    | _, _ => 0
  let fHN : HrHNode r0 r1 → HrHNode r0 r1 → Nat
    | .s, .h0 _ => q
    | .h0 x, .h1i u => f01 x u
    | .h1i u, .h1o u' => if u = u' then sumFin (fun x => f01 x u) else 0
    | .h1o u, .h3 y => f13 u y
    | .h3 _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let loH : Fin (hrHSize r0 r1) → Fin (hrHSize r0 r1) → Nat := fun a b => loHN (hrHDec a) (hrHDec b)
  let hiH : Fin (hrHSize r0 r1) → Fin (hrHSize r0 r1) → Nat := fun a b => hiHN (hrHDec a) (hrHDec b)
  let fH : Fin (hrHSize r0 r1) → Fin (hrHSize r0 r1) → Nat := fun a b => fHN (hrHDec a) (hrHDec b)
  have hloH : ∀ a b, q * loH a b ≤ fH a b := by
    intro a b; dsimp [loH, fH]; cases hrHDec a <;> cases hrHDec b <;> dsimp [loHN, fHN] <;> omega
  have hhiH : ∀ a b, fH a b ≤ q * hiH a b := by
    intro a b; dsimp [hiH, fH]
    cases hrHDec a <;> cases hrHDec b <;> dsimp [hiHN, fHN] <;> try exact Nat.zero_le _
    · omega
    · omega
    · rename_i x u
      have hle : f01 x u ≤ q := Nat.le_trans (sumFin_single_le (fun x' => f01 x' u) x) (h1_le u)
      split
      · rw [Nat.mul_one]; exact hle
      · omega
    · rename_i u u'
      split
      · rw [Nat.mul_one]; exact h1_le u
      · exact Nat.le_refl 0
    · rename_i u y
      have hle : f13 u y ≤ q := Nat.le_trans (sumFin_single_le (fun y' => f13 u y') y) (by rw [← h1 u]; exact h1_le u)
      split
      · rw [Nat.mul_one]; exact hle
      · omega
    · omega
  have hconsH : ∀ a : Fin (hrHSize r0 r1), sumFin (fun b => fH a b) = sumFin (fun b => fH b a) := by
    intro a
    cases ha : hrHDec a with
    | s =>
      have hout : sumFin (fun b => fH a b) = r0 * q := by
        rw [hrHSum_layer _ HrHNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]; exact sumFin_const r0 q
      have hin : sumFin (fun b => fH b a) = q * r0 := by
        rw [hrHSum_single _ .t (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      rw [hout, hin, Nat.mul_comm]
    | t =>
      have hout : sumFin (fun b => fH a b) = q * r0 := by
        rw [hrHSum_single _ .s (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      have hin : sumFin (fun b => fH b a) = r0 * q := by
        rw [hrHSum_layer _ HrHNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]; exact sumFin_const r0 q
      rw [hout, hin, Nat.mul_comm]
    | h0 x =>
      have hout : sumFin (fun b => fH a b) = q := by
        rw [hrHSum_layer _ HrHNode.h1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]; exact h0 x
      have hin : sumFin (fun b => fH b a) = q := by
        rw [hrHSum_single _ .s (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      rw [hout, hin]
    | h1i u =>
      have hout : sumFin (fun b => fH a b) = sumFin (fun x => f01 x u) := by
        rw [hrHSum_single _ (.h1o u) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i u'; dsimp [fHN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [fH, ha, hrHDec_enc, fHN, ite_true]
      have hin : sumFin (fun b => fH b a) = sumFin (fun x => f01 x u) := by
        rw [hrHSum_layer _ HrHNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      rw [hout, hin]
    | h1o u =>
      have hout : sumFin (fun b => fH a b) = sumFin (fun y => f13 u y) := by
        rw [hrHSum_layer _ HrHNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      have hin : sumFin (fun b => fH b a) = sumFin (fun x => f01 x u) := by
        rw [hrHSum_single _ (.h1i u) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i u'; dsimp [fHN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [fH, ha, hrHDec_enc, fHN, ite_true]
      rw [hout, hin, h1 u]
    | h3 y =>
      have hout : sumFin (fun b => fH a b) = q := by
        rw [hrHSum_single _ .t (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]
      have hin : sumFin (fun b => fH b a) = q := by
        rw [hrHSum_layer _ HrHNode.h1o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hrHDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [fH, ha, hrHDec_enc, fHN]; exact h3 y
      rw [hout, hin]
  rcases hoffman_circulation hq (by unfold hrHSize; omega) ⟨fH, hloH, hhiH, hconsH⟩ with ⟨icH⟩
  let G : HrHNode r0 r1 → HrHNode r0 r1 → Nat := fun a b => icH.F (hrHEnc a) (hrHEnc b)
  have hG_zero : ∀ a b, hiHN (hrHDec a) (hrHDec b) = 0 → icH.F a b = 0 := fun a b h => by
    have := icH.hi a b; dsimp [hiH] at this; omega
  have hG_s0 : ∀ x, G .s (.h0 x) = 1 := fun x => by
    have h1 := icH.lo (hrHEnc .s) (hrHEnc (.h0 x)); have h2 := icH.hi (hrHEnc .s) (hrHEnc (.h0 x))
    simp only [loH, hiH, hrHDec_enc, loHN, hiHN] at h1 h2; dsimp [G]; omega
  have hG_3t : ∀ y, G (.h3 y) .t = 1 := fun y => by
    have h1 := icH.lo (hrHEnc (.h3 y)) (hrHEnc .t); have h2 := icH.hi (hrHEnc (.h3 y)) (hrHEnc .t)
    simp only [loH, hiH, hrHDec_enc, loHN, hiHN] at h1 h2; dsimp [G]; omega
  have hG_1io_le1 : ∀ u, G (.h1i u) (.h1o u) ≤ 1 := fun u => by
    have h2 := icH.hi (hrHEnc (.h1i u)) (hrHEnc (.h1o u))
    simp only [hiH, hrHDec_enc, hiHN, ite_true] at h2; exact h2
  have hex_u : ∀ x : Fin r0, ∃ u : Fin r1, G (.h0 x) (.h1i u) = 1 ∧ 0 < f01 x u := fun x => by
    have hc := icH.cons (hrHEnc (.h0 x))
    rw [hrHSum_layer _ HrHNode.h1i (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [hrHSum_single _ .s (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have hsum1 : sumFin (fun u => G (.h0 x) (.h1i u)) = 1 := by
      have := hG_s0 x; dsimp [G] at this ⊢; omega
    rcases exists_unique_of_sumFin_eq_one _ hsum1 with ⟨u, hu1, _⟩
    have hpos : 0 < f01 x u := by
      have h2 := icH.hi (hrHEnc (.h0 x)) (hrHEnc (.h1i u))
      simp only [hiH, hrHDec_enc, hiHN] at h2
      apply Classical.byContradiction; intro hnp; simp only [hnp, ite_false] at h2; dsimp [G] at hu1; omega
    exact ⟨u, hu1, hpos⟩
  let uOf : Fin r0 → Fin r1 := fun x => Classical.choose (hex_u x)
  have hu_spec : ∀ x, G (.h0 x) (.h1i (uOf x)) = 1 ∧ 0 < f01 x (uOf x) := fun x => Classical.choose_spec (hex_u x)
  have hG_H1i_in : ∀ u, sumFin (fun x => G (.h0 x) (.h1i u)) = G (.h1i u) (.h1o u) := fun u => by
    have hc := icH.cons (hrHEnc (.h1i u))
    rw [hrHSum_single _ (.h1o u) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i u'; dsimp [hiHN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hrHSum_layer _ HrHNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    exact hc.symm
  have hu_inj : ∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction; intro hne
    have hsum_le : sumFin (fun x => G (.h0 x) (.h1i (uOf x₁))) ≤ 1 := by
      rw [hG_H1i_in]; exact hG_1io_le1 (uOf x₁)
    have hu := sumFin_update (fun x => G (.h0 x) (.h1i (uOf x₁))) x₁ 0
    have h2 := sumFin_single_le (fun x => if x = x₁ then 0 else G (.h0 x) (.h1i (uOf x₁))) x₂
    have hne2 : x₂ ≠ x₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at h2
    have hf1 := (hu_spec x₁).1
    have hf2 : G (.h0 x₂) (.h1i (uOf x₁)) = 1 := heq ▸ (hu_spec x₂).1
    omega
  have hex_y : ∀ x : Fin r0, ∃ y : Fin r0, G (.h1o (uOf x)) (.h3 y) = 1 ∧ 0 < f13 (uOf x) y := fun x => by
    have hio1 : G (.h1i (uOf x)) (.h1o (uOf x)) = 1 := by
      have h1 := sumFin_single_le (fun x' => G (.h0 x') (.h1i (uOf x))) x
      rw [(hu_spec x).1, hG_H1i_in] at h1
      have h2 := hG_1io_le1 (uOf x); omega
    have hc := icH.cons (hrHEnc (.h1o (uOf x)))
    rw [hrHSum_layer _ HrHNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [hrHSum_single _ (.h1i (uOf x)) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i u'; dsimp [hiHN]; have hne : u' ≠ uOf x := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    have hsum1 : sumFin (fun y => G (.h1o (uOf x)) (.h3 y)) = 1 := by dsimp [G] at hio1 ⊢; omega
    rcases exists_unique_of_sumFin_eq_one _ hsum1 with ⟨y, hy1, _⟩
    have hpos : 0 < f13 (uOf x) y := by
      have h2 := icH.hi (hrHEnc (.h1o (uOf x))) (hrHEnc (.h3 y))
      simp only [hiH, hrHDec_enc, hiHN] at h2
      apply Classical.byContradiction; intro hnp; simp only [hnp, ite_false] at h2; dsimp [G] at hy1; omega
    exact ⟨y, hy1, hpos⟩
  let yOf : Fin r0 → Fin r0 := fun x => Classical.choose (hex_y x)
  have hy_spec : ∀ x, G (.h1o (uOf x)) (.h3 (yOf x)) = 1 ∧ 0 < f13 (uOf x) (yOf x) :=
    fun x => Classical.choose_spec (hex_y x)
  have hy_inj : ∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction; intro hne
    have hune : uOf x₁ ≠ uOf x₂ := fun h => hne (hu_inj _ _ h)
    have hc := icH.cons (hrHEnc (.h3 (yOf x₁)))
    rw [hrHSum_single _ .t (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [hrHSum_layer _ HrHNode.h1o (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hrHDec_enc]; cases hdb : hrHDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    have hsum1 : sumFin (fun u => G (.h1o u) (.h3 (yOf x₁))) = 1 := by
      have := hG_3t (yOf x₁); dsimp [G] at this ⊢; omega
    have hu := sumFin_update (fun u => G (.h1o u) (.h3 (yOf x₁))) (uOf x₁) 0
    have h2 := sumFin_single_le (fun u => if u = uOf x₁ then 0 else G (.h1o u) (.h3 (yOf x₁))) (uOf x₂)
    have hune2 : uOf x₂ ≠ uOf x₁ := fun h => hune h.symm
    simp only [hune2, ite_false] at h2
    have hf1 := (hy_spec x₁).1
    have hf2 : G (.h1o (uOf x₂)) (.h3 (yOf x₁)) = 1 := heq ▸ (hy_spec x₂).1
    omega
  exact ⟨uOf, yOf, hu_inj, hy_inj, fun x => (hu_spec x).2, fun x => (hy_spec x).2⟩

/-! ## Part 4: Theorem 3(a) (`thm_higher_a`) -/

private inductive HaNode (r0 r1 rL rT : Nat) where
  | s | t
  | v0 (x : Fin r0)
  | v1i (u : Fin r1)
  | v1o (u : Fin r1)
  | vLi (v : Fin rL)
  | vLo (v : Fin rL)
  | vTi (w : Fin rT)
  | vTo (w : Fin rT)
  | vh (y : Fin r0)
  deriving DecidableEq

private def haSize (r0 r1 rL rT : Nat) : Nat := 2 + r0 + r1 + r1 + rL + rL + rT + rT + r0

private def haEnc {r0 r1 rL rT : Nat} : HaNode r0 r1 rL rT → Fin (haSize r0 r1 rL rT)
  | .s => ⟨0, by unfold haSize; omega⟩
  | .t => ⟨1, by unfold haSize; omega⟩
  | .v0 x => ⟨2 + x.val, by unfold haSize; omega⟩
  | .v1i u => ⟨2 + r0 + u.val, by unfold haSize; omega⟩
  | .v1o u => ⟨2 + r0 + r1 + u.val, by unfold haSize; omega⟩
  | .vLi v => ⟨2 + r0 + r1 + r1 + v.val, by unfold haSize; omega⟩
  | .vLo v => ⟨2 + r0 + r1 + r1 + rL + v.val, by unfold haSize; omega⟩
  | .vTi w => ⟨2 + r0 + r1 + r1 + rL + rL + w.val, by unfold haSize; omega⟩
  | .vTo w => ⟨2 + r0 + r1 + r1 + rL + rL + rT + w.val, by unfold haSize; omega⟩
  | .vh y => ⟨2 + r0 + r1 + r1 + rL + rL + rT + rT + y.val, by unfold haSize; omega⟩

private def haDec {r0 r1 rL rT : Nat} (a : Fin (haSize r0 r1 rL rT)) : HaNode r0 r1 rL rT :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h0 : a.val < 2 + r0 then .v0 ⟨a.val - 2, by omega⟩
  else if h1i : a.val < 2 + r0 + r1 then .v1i ⟨a.val - (2 + r0), by omega⟩
  else if h1o : a.val < 2 + r0 + r1 + r1 then .v1o ⟨a.val - (2 + r0 + r1), by omega⟩
  else if hLi : a.val < 2 + r0 + r1 + r1 + rL then .vLi ⟨a.val - (2 + r0 + r1 + r1), by omega⟩
  else if hLo : a.val < 2 + r0 + r1 + r1 + rL + rL then .vLo ⟨a.val - (2 + r0 + r1 + r1 + rL), by omega⟩
  else if hTi : a.val < 2 + r0 + r1 + r1 + rL + rL + rT then .vTi ⟨a.val - (2 + r0 + r1 + r1 + rL + rL), by omega⟩
  else if hTo : a.val < 2 + r0 + r1 + r1 + rL + rL + rT + rT then .vTo ⟨a.val - (2 + r0 + r1 + r1 + rL + rL + rT), by omega⟩
  else .vh ⟨a.val - (2 + r0 + r1 + r1 + rL + rL + rT + rT), by have ha := a.isLt; unfold haSize at ha; omega⟩

private theorem haDec_enc {r0 r1 rL rT : Nat} (x : HaNode r0 r1 rL rT) : haDec (haEnc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | v0 i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1i i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1o i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vLi i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : 2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1 + rL := by omega
    simp only [h0, h1, h2, h3, h4, h5, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vLo i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : 2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1 + rL + rL := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vTi i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : 2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL + rL + rT := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vTo i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1 + r1 + rL + rL + rT) := by omega
    have h8 : 2 + r0 + r1 + r1 + rL + rL + rT + i.val < 2 + r0 + r1 + r1 + rL + rL + rT + rT := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vh i =>
    unfold haEnc haDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1 + r1 + rL + rL + rT) := by omega
    have h8 : ¬ (2 + r0 + r1 + r1 + rL + rL + rT + rT + i.val < 2 + r0 + r1 + r1 + rL + rL + rT + rT) := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem haEnc_dec {r0 r1 rL rT : Nat} (a : Fin (haSize r0 r1 rL rT)) : haEnc (haDec a) = a := by
  unfold haDec
  split
  · next h => exact Fin.ext (by dsimp [haEnc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [haEnc]; omega)
    · split
      · exact Fin.ext (by dsimp [haEnc]; omega)
      · split
        · exact Fin.ext (by dsimp [haEnc]; omega)
        · split
          · exact Fin.ext (by dsimp [haEnc]; omega)
          · split
            · exact Fin.ext (by dsimp [haEnc]; omega)
            · split
              · exact Fin.ext (by dsimp [haEnc]; omega)
              · split
                · exact Fin.ext (by dsimp [haEnc]; omega)
                · split
                  · exact Fin.ext (by dsimp [haEnc]; omega)
                  · exact Fin.ext (by dsimp [haEnc]; omega)

private theorem haSum_single {r0 r1 rL rT : Nat} (g : Fin (haSize r0 r1 rL rT) → Nat)
    (node : HaNode r0 r1 rL rT) (hzero : ∀ b, haDec b ≠ node → g b = 0) :
    sumFin g = g (haEnc node) :=
  sumFin_eq_single g (haEnc node) (fun b hb => hzero b (fun h => hb (by rw [← haEnc_dec b, h])))

private theorem haSum_layer {r0 r1 rL rT len : Nat} (g : Fin (haSize r0 r1 rL rT) → Nat)
    (ctor : Fin len → HaNode r0 r1 rL rT) (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, haDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (haEnc (ctor i))) := by
  let emb : Fin len → Fin (haSize r0 r1 rL rT) := fun i => haEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg haDec h; simp only [emb, haDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, haEnc_dec]⟩)

/-- **Theorem 3(a):** `h ≥ 3`, `r 0 = r h`, `r 0 < r 1`, `r 1 ∣ r 2 ∣ ... ∣ r (h - 2)`,
    and `r (h - 2) ≤ q * r 0 ≤ r (h - 1)` implies `HasNesting P`. Zero external hypotheses. -/
theorem thm_higher_a {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hh : 3 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (hr01 : r 0 < r ⟨1, by omega⟩)
    (hdvd : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hj2 : j < h - 2), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩)
    (q : Nat) (hq_lo : r ⟨h - 2, by omega⟩ ≤ q * r 0) (hq_hi : q * r 0 ≤ r ⟨h - 1, by omega⟩) :
    HasNesting P := by
  let L := h - 2
  have hL1 : 1 ≤ L := by omega
  have hLh : L < h := by omega
  let r0 := r 0
  let r1 := r ⟨1, by omega⟩
  let rL := r ⟨L, by omega⟩
  let rT := r ⟨h - 1, by omega⟩
  have hr0 : 0 < r0 := P.pos 0
  have hr1 : 0 < r1 := P.pos ⟨1, by omega⟩
  have hrL : 0 < rL := P.pos ⟨L, by omega⟩
  have hrT : 0 < rT := P.pos ⟨h - 1, by omega⟩
  have hq_pos : 0 < q := by
    apply Classical.byContradiction; intro h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.zero_mul] at hq_lo; dsimp [rL, L] at hrL; omega
  rcases build_divForest P hNMP L hL1 hLh hdvd with ⟨FT⟩
  let leafRoot : Fin rL → Fin r1 := fun v => FT.anc 1 (Nat.le_refl 1) hL1 v
  have hroot_card : ∀ u : Fin r1, cardPred rL (fun v => leafRoot v = u) = rL / r1 :=
    fun u => FT.root_card hL1 u
  -- Divisibility `r1 ∣ rL`
  have hdvd_1L : r1 ∣ rL := by
    have hch : ∀ m (hm1 : 1 ≤ m) (hmL : m ≤ L), r1 ∣ r ⟨m, by omega⟩ := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m' ihm =>
        intro hm1 hmL
        by_cases hm0 : m' = 0
        · subst hm0; exact Nat.dvd_refl _
        · exact Nat.dvd_trans (ihm (by omega) (by omega)) (hdvd m' (by omega) (by omega))
    exact hch L hL1 (Nat.le_refl L)
  rcases hdvd_1L with ⟨cL, hcL⟩
  have hcL_eq : rL / r1 = cL := by rw [hcL, Nat.mul_div_cancel_left cL hr1]
  have hcL_pos : 1 ≤ cL := by
    cases cL with | zero => rw [Nat.mul_zero] at hcL; omega | succ _ => omega
  -- Uniform NMP flows on `(0, 1)`, `(L, h-1)`, `(h-1, h)` (cast `r h = r0`)
  let E01 : BipGraph r0 r1 := P.layer 0 ⟨1, by omega⟩
  let ELT : BipGraph rL rT := P.layer ⟨L, by omega⟩ ⟨h - 1, by omega⟩
  let ETh : BipGraph rT r0 := fun w y => P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩ w (y.cast h0h)
  have hNMP_Th : BipHasNMP ETh := by
    intro S
    have hn := hNMP.layer_nmp (i := ⟨h - 1, by omega⟩) (j := ⟨h, by omega⟩) (by dsimp [Fin.lt_def]; omega) S
    have heq_nb : cardPred r0 (bipNbhd ETh S) = cardPred (r ⟨h, by omega⟩) (bipNbhd (P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩) S) := by
      have hbi := sumFin_bijection (fun y : Fin r0 => y.cast h0h) (fun y : Fin (r ⟨h, by omega⟩) => y.cast h0h.symm)
        (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
        (fun y => if bipNbhd (P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩) S y then 1 else 0)
      refine Eq.trans ?_ hbi
      unfold cardPred; apply sumFin_congr; intro y; rfl
    rw [← heq_nb] at hn; rw [← h0h] at hn; exact hn
  rcases uniform_nmp_flow hr0 hr1 E01 (hNMP.layer_nmp (i := 0) (j := ⟨1, by omega⟩) (by dsimp [Fin.lt_def]; omega)) with
    ⟨w01, hw01_supp, hw01_row, hw01_col⟩
  rcases uniform_nmp_flow hrL hrT ELT (hNMP.layer_nmp (i := ⟨L, by omega⟩) (j := ⟨h - 1, by omega⟩) (by dsimp [Fin.lt_def]; omega)) with
    ⟨wLT, hwLT_supp, hwLT_row, hwLT_col⟩
  rcases uniform_nmp_flow hrT hr0 ETh hNMP_Th with ⟨wTh, hwTh_supp, hwTh_row, hwTh_col⟩
  -- Build coupled network `N_q` with `M = rL * rT`
  let D1 := (q * r0 + r1 - 1) / r1
  let DL := (q * r0 + rL - 1) / rL
  have hD1_le_q : D1 ≤ q := GriggsBalancedFlow.stageB_thm1_D_le_q r0 r1 q hr01
  have hD1_mul : q * r0 ≤ D1 * r1 := nat_ceil_mul_ge (q * r0) r1 hr1
  have hDL_mul : q * r0 ≤ DL * rL := nat_ceil_mul_ge (q * r0) rL hrL
  let M := rL * rT
  have hM : 0 < M := Nat.mul_pos hrL hrT
  let loN : HaNode r0 r1 rL rT → HaNode r0 r1 rL rT → Nat
    | .s, .v0 _ => q
    | .v1i u, .v1o u' => if u = u' then cL else 0
    | .v1o u, .vLi v => if leafRoot v = u then 1 else 0
    | .vLi v, .vLo v' => if v = v' then 1 else 0
    | .vh _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let hiN : HaNode r0 r1 rL rT → HaNode r0 r1 rL rT → Nat
    | .s, .v0 _ => q
    | .v0 x, .v1i u => if E01 x u then D1 else 0
    | .v1i u, .v1o u' => if u = u' then D1 else 0
    | .v1o u, .vLi v => if leafRoot v = u then DL else 0
    | .vLi v, .vLo v' => if v = v' then DL else 0
    | .vLo v, .vTi w => if ELT v w then 1 else 0
    | .vTi w, .vTo w' => if w = w' then 1 else 0
    | .vTo w, .vh y => if ETh w y then 1 else 0
    | .vh _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let fN : HaNode r0 r1 rL rT → HaNode r0 r1 rL rT → Nat
    | .s, .v0 _ => M * q
    | .v0 x, .v1i u => q * cL * rT * w01 x u
    | .v1i u, .v1o u' => if u = u' then q * r0 * cL * rT else 0
    | .v1o u, .vLi v => if leafRoot v = u then q * r0 * rT else 0
    | .vLi v, .vLo v' => if v = v' then q * r0 * rT else 0
    | .vLo v, .vTi w => q * r0 * wLT v w
    | .vTi w, .vTo w' => if w = w' then q * r0 * rL else 0
    | .vTo w, .vh y => q * rL * wTh w y
    | .vh _, .t => M * q
    | .t, .s => M * (q * r0)
    | _, _ => 0
  let lo : Fin (haSize r0 r1 rL rT) → Fin (haSize r0 r1 rL rT) → Nat := fun a b => loN (haDec a) (haDec b)
  let hi : Fin (haSize r0 r1 rL rT) → Fin (haSize r0 r1 rL rT) → Nat := fun a b => hiN (haDec a) (haDec b)
  let f : Fin (haSize r0 r1 rL rT) → Fin (haSize r0 r1 rL rT) → Nat := fun a b => fN (haDec a) (haDec b)
  have hlo : ∀ a b, M * lo a b ≤ f a b := by
    intro a b; dsimp [lo, f]
    cases haDec a <;> cases haDec b <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · have h1 : rL * cL * rT ≤ (q * r0) * cL * rT :=
          Nat.mul_le_mul_right rT (Nat.mul_le_mul_right cL hq_lo)
        dsimp [M]
        have h2 : rL * rT * cL = rL * cL * rT := by rw [Nat.mul_assoc, Nat.mul_comm rT cL, ← Nat.mul_assoc]
        omega
      · exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]; exact Nat.mul_le_mul_right rT hq_lo
      · exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]; exact Nat.mul_le_mul_right rT hq_lo
      · exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hhi : ∀ a b, f a b ≤ M * hi a b := by
    intro a b; dsimp [hi, f]
    cases haDec a <;> cases haDec b <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · rename_i x u
      by_cases he : E01 x u
      · simp only [he, ite_true]
        have hwle : w01 x u ≤ r0 := by
          have := sumFin_single_le (fun x' => w01 x' u) x; rw [hw01_col u] at this; exact this
        have h1 : q * cL * rT * w01 x u ≤ q * cL * rT * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * cL * rT * r0 = (q * r0) * cL * rT := by
          have : q * cL * rT * r0 = q * r0 * (cL * rT) := by
            rw [Nat.mul_assoc q cL, Nat.mul_assoc q (cL * rT), Nat.mul_comm (cL * rT) r0, ← Nat.mul_assoc q r0]
          rw [this, ← Nat.mul_assoc]
        have h3 : (q * r0) * cL * rT ≤ (D1 * r1) * cL * rT :=
          Nat.mul_le_mul_right rT (Nat.mul_le_mul_right cL hD1_mul)
        have h4 : (D1 * r1) * cL * rT = M * D1 := by
          dsimp [M]; rw [Nat.mul_assoc D1 r1 cL, ← hcL, Nat.mul_assoc D1 rL rT, Nat.mul_comm D1 (rL * rT)]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w01 x u = 0 := Classical.byContradiction (fun hnz => he (hw01_supp x u (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * cL * rT ≤ (D1 * r1) * cL * rT :=
          Nat.mul_le_mul_right rT (Nat.mul_le_mul_right cL hD1_mul)
        have h2 : (D1 * r1) * cL * rT = M * D1 := by
          dsimp [M]; rw [Nat.mul_assoc D1 r1 cL, ← hcL, Nat.mul_assoc D1 rL rT, Nat.mul_comm D1 (rL * rT)]
        omega
      · exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * rT ≤ (DL * rL) * rT := Nat.mul_le_mul_right rT hDL_mul
        have h2 : (DL * rL) * rT = M * DL := by dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm DL (rL * rT)]
        omega
      · exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * rT ≤ (DL * rL) * rT := Nat.mul_le_mul_right rT hDL_mul
        have h2 : (DL * rL) * rT = M * DL := by dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm DL (rL * rT)]
        omega
      · exact Nat.le_refl 0
    · rename_i v w
      by_cases he : ELT v w
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : wLT v w ≤ rL := by
          have := sumFin_single_le (fun v' => wLT v' w) v; rw [hwLT_col w] at this; exact this
        have h1 : q * r0 * wLT v w ≤ rT * rL := Nat.mul_le_mul hq_hi hwle
        dsimp [M]; rw [Nat.mul_comm rL rT]; exact h1
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : wLT v w = 0 := Classical.byContradiction (fun hnz => he (hwLT_supp v w (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]; rw [Nat.mul_comm rL rT]; exact Nat.mul_le_mul_right rL hq_hi
      · exact Nat.le_refl 0
    · rename_i w y
      by_cases he : ETh w y
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : wTh w y ≤ r0 := by
          have := sumFin_single_le (fun y' => wTh w y') y; rw [hwTh_row w] at this; exact this
        have h1 : q * rL * wTh w y ≤ q * rL * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * rL * r0 = (q * r0) * rL := by rw [Nat.mul_assoc, Nat.mul_comm rL r0, ← Nat.mul_assoc]
        have h3 : (q * r0) * rL ≤ rT * rL := Nat.mul_le_mul_right rL hq_hi
        dsimp [M]; rw [Nat.mul_comm rL rT]; omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : wTh w y = 0 := Classical.byContradiction (fun hnz => he (hwTh_supp w y (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hcons : ∀ a : Fin (haSize r0 r1 rL rT), sumFin (fun b => f a b) = sumFin (fun b => f b a) := by
    intro a
    cases ha : haDec a with
    | s =>
      have hout : sumFin (fun b => f a b) = r0 * (M * q) := by
        rw [haSum_layer _ HaNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; exact sumFin_const r0 (M * q)
      have hin : sumFin (fun b => f b a) = M * (q * r0) := by
        rw [haSum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, haDec_enc, fN]
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | t =>
      have hout : sumFin (fun b => f a b) = M * (q * r0) := by
        rw [haSum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, haDec_enc, fN]
      have hin : sumFin (fun b => f b a) = r0 * (M * q) := by
        rw [haSum_layer _ HaNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; exact sumFin_const r0 (M * q)
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | v0 x =>
      have hout : sumFin (fun b => f a b) = q * cL * rT * r1 := by
        rw [haSum_layer _ HaNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hw01_row x]
      have hin : sumFin (fun b => f b a) = M * q := by
        rw [haSum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, haDec_enc, fN]
      rw [hout, hin]; dsimp [M]
      calc q * cL * rT * r1 = q * (cL * r1) * rT := by
            rw [Nat.mul_assoc q cL rT, Nat.mul_assoc q (cL * rT) r1, Nat.mul_assoc cL rT r1,
                Nat.mul_comm rT r1, ← Nat.mul_assoc cL r1 rT, ← Nat.mul_assoc q (cL * r1) rT]
        _ = q * rL * rT := by rw [Nat.mul_comm cL r1, ← hcL]
        _ = rL * rT * q := by rw [Nat.mul_assoc q rL rT, Nat.mul_comm q (rL * rT)]
    | v1i u =>
      have hout : sumFin (fun b => f a b) = q * r0 * cL * rT := by
        rw [haSum_single _ (.v1o u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = q * cL * rT * r0 := by
        rw [haSum_layer _ HaNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hw01_col u]
      rw [hout, hin]
      rw [Nat.mul_assoc q cL rT, Nat.mul_assoc q (cL * rT) r0, Nat.mul_comm (cL * rT) r0,
          ← Nat.mul_assoc q r0 (cL * rT), ← Nat.mul_assoc (q * r0) cL rT]
    | v1o u =>
      have hout : sumFin (fun b => f a b) = cL * (q * r0 * rT) := by
        rw [haSum_layer _ HaNode.vLi (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, haDec_enc, fN]
        have h1 : sumFin (fun v : Fin rL => if leafRoot v = u then q * r0 * rT else 0) =
            (q * r0 * rT) * cardPred rL (fun v => leafRoot v = u) := by
          unfold cardPred
          rw [← sumFin_mul_left]; apply sumFin_congr; intro v; split <;> simp
        rw [h1, hroot_card u, hcL_eq, Nat.mul_comm]
      have hin : sumFin (fun b => f b a) = q * r0 * cL * rT := by
        rw [haSum_single _ (.v1i u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      rw [hout, hin]
      rw [← Nat.mul_assoc cL (q * r0) rT, Nat.mul_comm cL (q * r0)]
    | vLi v =>
      have hout : sumFin (fun b => f a b) = q * r0 * rT := by
        rw [haSum_single _ (.vLo v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = q * r0 * rT := by
        rw [haSum_single _ (.v1o (leafRoot v)) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i u; dsimp [fN]; have hne : leafRoot v ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      rw [hout, hin]
    | vLo v =>
      have hout : sumFin (fun b => f a b) = q * r0 * rT := by
        rw [haSum_layer _ HaNode.vTi (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i w; exact (hb w hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hwLT_row v]
      have hin : sumFin (fun b => f b a) = q * r0 * rT := by
        rw [haSum_single _ (.vLi v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      rw [hout, hin]
    | vTi w =>
      have hout : sumFin (fun b => f a b) = q * r0 * rL := by
        rw [haSum_single _ (.vTo w) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i w'; dsimp [fN]; have hne : w ≠ w' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = q * r0 * rL := by
        rw [haSum_layer _ HaNode.vLo (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hwLT_col w]
      rw [hout, hin]
    | vTo w =>
      have hout : sumFin (fun b => f a b) = q * rL * r0 := by
        rw [haSum_layer _ HaNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hwTh_row w]
      have hin : sumFin (fun b => f b a) = q * r0 * rL := by
        rw [haSum_single _ (.vTi w) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i w'; dsimp [fN]; have hne : w' ≠ w := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, haDec_enc, fN, ite_true]
      rw [hout, hin, Nat.mul_assoc, Nat.mul_comm rL r0, ← Nat.mul_assoc]
    | vh y =>
      have hout : sumFin (fun b => f a b) = M * q := by
        rw [haSum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, haDec_enc, fN]
      have hin : sumFin (fun b => f b a) = q * rL * rT := by
        rw [haSum_layer _ HaNode.vTo (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : haDec b <;> try rfl
          rename_i w; exact (hb w hdb).elim)]
        simp only [f, ha, haDec_enc, fN]; rw [sumFin_mul_left, hwTh_col y]
      rw [hout, hin]; dsimp [M]; rw [Nat.mul_comm (rL * rT) q, ← Nat.mul_assoc q rL rT]
  -- Apply Hoffman integrality
  rcases hoffman_circulation hM (by unfold haSize; omega) ⟨f, hlo, hhi, hcons⟩ with ⟨ic⟩
  let F : HaNode r0 r1 rL rT → HaNode r0 r1 rL rT → Nat := fun a b => ic.F (haEnc a) (haEnc b)
  have hF_zero : ∀ a b, hiN (haDec a) (haDec b) = 0 → ic.F a b = 0 := fun a b h => by
    have := ic.hi a b; dsimp [hi] at this; omega
  have hF_s0 : ∀ x, F .s (.v0 x) = q := fun x => by
    have h1 := ic.lo (haEnc .s) (haEnc (.v0 x)); have h2 := ic.hi (haEnc .s) (haEnc (.v0 x))
    simp only [lo, hi, haDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_ht : ∀ y, F (.vh y) .t = q := fun y => by
    have h1 := ic.lo (haEnc (.vh y)) (haEnc .t); have h2 := ic.hi (haEnc (.vh y)) (haEnc .t)
    simp only [lo, hi, haDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_01_supp : ∀ x u, 0 < F (.v0 x) (.v1i u) → E01 x u := fun x u hp => by
    have h2 := ic.hi (haEnc (.v0 x)) (haEnc (.v1i u))
    simp only [hi, haDec_enc, hiN] at h2
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; dsimp [F] at hp; omega
  have hF_1io_le : ∀ u, F (.v1i u) (.v1o u) ≤ D1 := fun u => by
    have h2 := ic.hi (haEnc (.v1i u)) (haEnc (.v1o u))
    simp only [hi, haDec_enc, hiN, ite_true] at h2; exact h2
  have hF_Lio_ge : ∀ v, 1 ≤ F (.vLi v) (.vLo v) := fun v => by
    have h1 := ic.lo (haEnc (.vLi v)) (haEnc (.vLo v))
    simp only [lo, haDec_enc, loN, ite_true] at h1; exact h1
  have hF_LT : ∀ v w, F (.vLo v) (.vTi w) ≤ 1 ∧ (0 < F (.vLo v) (.vTi w) → ELT v w) := fun v w => by
    have h2 := ic.hi (haEnc (.vLo v)) (haEnc (.vTi w))
    simp only [hi, haDec_enc, hiN] at h2
    by_cases he : ELT v w
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  have hF_Tio_le1 : ∀ w, F (.vTi w) (.vTo w) ≤ 1 := fun w => by
    have h2 := ic.hi (haEnc (.vTi w)) (haEnc (.vTo w))
    simp only [hi, haDec_enc, hiN, ite_true] at h2; exact h2
  have hF_Th : ∀ w y, F (.vTo w) (.vh y) ≤ 1 ∧ (0 < F (.vTo w) (.vh y) → ETh w y) := fun w y => by
    have h2 := ic.hi (haEnc (.vTo w)) (haEnc (.vh y))
    simp only [hi, haDec_enc, hiN] at h2
    by_cases he : ETh w y
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  -- Conservation equations
  have hcons_v0 : ∀ x, sumFin (fun u => F (.v0 x) (.v1i u)) = q := fun x => by
    have hc := ic.cons (haEnc (.v0 x))
    rw [haSum_layer _ HaNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [haSum_single _ .s (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have := hF_s0 x; dsimp [F] at this ⊢; omega
  have hcons_v1i : ∀ u, F (.v1i u) (.v1o u) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    have hc := ic.cons (haEnc (.v1i u))
    rw [haSum_single _ (.v1o u) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [haSum_layer _ HaNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    exact hc
  have hcons_v1o : ∀ u, sumFin (fun v => F (.v1o u) (.vLi v)) = F (.v1i u) (.v1o u) := fun u => by
    have hc := ic.cons (haEnc (.v1o u))
    rw [haSum_layer _ HaNode.vLi (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    rw [haSum_single _ (.v1i u) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vLi : ∀ v, F (.vLi v) (.vLo v) = F (.v1o (leafRoot v)) (.vLi v) := fun v => by
    have hc := ic.cons (haEnc (.vLi v))
    rw [haSum_single _ (.vLo v) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [haSum_single _ (.v1o (leafRoot v)) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i u; dsimp [hiN]; have hne : leafRoot v ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vLo : ∀ v, sumFin (fun w => F (.vLo v) (.vTi w)) = F (.vLi v) (.vLo v) := fun v => by
    have hc := ic.cons (haEnc (.vLo v))
    rw [haSum_layer _ HaNode.vTi (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i w; exact (hb w hdb).elim))] at hc
    rw [haSum_single _ (.vLi v) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vTi : ∀ w, F (.vTi w) (.vTo w) = sumFin (fun v => F (.vLo v) (.vTi w)) := fun w => by
    have hc := ic.cons (haEnc (.vTi w))
    rw [haSum_single _ (.vTo w) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i w'; dsimp [hiN]; have hne : w ≠ w' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [haSum_layer _ HaNode.vLo (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    exact hc
  have hcons_vTo : ∀ w, sumFin (fun y => F (.vTo w) (.vh y)) = F (.vTi w) (.vTo w) := fun w => by
    have hc := ic.cons (haEnc (.vTo w))
    rw [haSum_layer _ HaNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [haSum_single _ (.vTi w) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i w'; dsimp [hiN]; have hne : w' ≠ w := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vh : ∀ y, sumFin (fun w => F (.vTo w) (.vh y)) = q := fun y => by
    have hc := ic.cons (haEnc (.vh y))
    rw [haSum_single _ .t (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [haSum_layer _ HaNode.vTo (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [haDec_enc]; cases hdb : haDec b <;> try rfl
      rename_i w; exact (hb w hdb).elim))] at hc
    have := hF_ht y; dsimp [F] at this ⊢; omega
  -- Stars `inStar v w := F (.vLo v) (.vTi w) = 1`, pairwise disjoint across `v ∈ L_L`, non-empty!
  let inStar : Fin rL → Fin rT → Prop := fun v w => F (.vLo v) (.vTi w) = 1
  have hstar_disj : ∀ v₁ v₂ w, inStar v₁ w → inStar v₂ w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    have hsum_le : sumFin (fun v => F (.vLo v) (.vTi w)) ≤ 1 := by rw [← hcons_vTi w]; exact hF_Tio_le1 w
    apply Classical.byContradiction; intro hne
    have hu := sumFin_update (fun v => F (.vLo v) (.vTi w)) v₁ 0
    have hge := sumFin_single_le (fun v => if v = v₁ then 0 else F (.vLo v) (.vTi w)) v₂
    have hne2 : v₂ ≠ v₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at hge
    dsimp [inStar] at h1 h2; omega
  have hstar_nonempty : ∀ v : Fin rL, ∃ w : Fin rT, inStar v w := fun v => by
    have hpos : 0 < sumFin (fun w => F (.vLo v) (.vTi w)) := by
      have := hcons_vLo v; have := hF_Lio_ge v; omega
    rcases (sumFin_pos_iff _).mp hpos with ⟨w, hw⟩
    have := (hF_LT v w).1; exact ⟨w, by dsimp [inStar]; omega⟩
  have hstar_unique_y : ∀ v w, inStar v w → ∃ y : Fin r0, F (.vTo w) (.vh y) = 1 ∧
      ∀ y', y' ≠ y → F (.vTo w) (.vh y') = 0 := fun v w hvw => by
    have hti : F (.vTi w) (.vTo w) = 1 := by
      have h1 := sumFin_single_le (fun v' => F (.vLo v') (.vTi w)) v
      have h2 := hcons_vTi w; have h3 := hF_Tio_le1 w; dsimp [inStar] at hvw; omega
    exact exists_unique_of_sumFin_eq_one _ (by rw [hcons_vTo w, hti])
  -- Define `mUY u y = ∑_{v : leafRoot v = u} ∑_{w ∈ S_v} F (.vTo w) (.vh y)`
  let mVY : Fin rL → Fin r0 → Nat := fun v y => sumFin (fun w => if inStar v w then F (.vTo w) (.vh y) else 0)
  have hmVY_row : ∀ v, sumFin (fun y => mVY v y) = F (.vLi v) (.vLo v) := fun v => by
    dsimp [mVY]; rw [sumFin_swap, ← hcons_vLo v]
    apply sumFin_congr; intro w
    by_cases hw : inStar v w
    · simp only [hw, ite_true]
      rcases hstar_unique_y v w hw with ⟨y, hy1, hy0⟩
      rw [sumFin_eq_single _ y hy0, hy1]; exact hw.symm
    · simp only [hw, ite_false]
      have h0 : F (.vLo v) (.vTi w) = 0 := by have := (hF_LT v w).1; dsimp [inStar] at hw; omega
      rw [h0]; exact sumFin_zero r0
  have hmVY_col : ∀ y, sumFin (fun v => mVY v y) = q := fun y => by
    dsimp [mVY]; rw [sumFin_swap, ← hcons_vh y]
    apply sumFin_congr; intro w
    by_cases hw : ∃ v, inStar v w
    · rcases hw with ⟨v₀, hv₀⟩
      rw [sumFin_eq_single _ v₀ (fun v hv => by
        have hnv : ¬ inStar v w := fun h => hv (hstar_disj v v₀ w h hv₀)
        simp only [hnv, ite_false])]
      simp only [hv₀, ite_true]
    · rw [(sumFin_eq_zero_iff _).mpr (fun v => by
        have hnv : ¬ inStar v w := fun h => hw ⟨v, h⟩; simp only [hnv, ite_false])]
      have hsumLT : sumFin (fun v => F (.vLo v) (.vTi w)) = 0 :=
        (sumFin_eq_zero_iff _).mpr (fun v => by
          have := (hF_LT v w).1; have : F (.vLo v) (.vTi w) ≠ 1 := fun h => hw ⟨v, h⟩; omega)
      have hti : F (.vTi w) (.vTo w) = 0 := by rw [hcons_vTi w, hsumLT]
      have hto : sumFin (fun y' => F (.vTo w) (.vh y')) = 0 := by rw [hcons_vTo w, hti]
      exact ((sumFin_eq_zero_iff _).mp hto y).symm
  let mUY : Fin r1 → Fin r0 → Nat := fun u y => sumFin (fun v => if leafRoot v = u then mVY v y else 0)
  have hmUY_row : ∀ u, sumFin (fun y => mUY u y) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    dsimp [mUY]; rw [sumFin_swap, ← hcons_v1i u, ← hcons_v1o u]
    apply sumFin_congr; intro v
    by_cases hv : leafRoot v = u
    · simp only [hv, ite_true, hmVY_row v, hcons_vLi v]
    · simp only [hv, ite_false, sumFin_zero]
      exact (hF_zero (haEnc (.v1o u)) (haEnc (.vLi v)) (by
        rw [haDec_enc, haDec_enc]; dsimp [hiN]; simp only [hv, ite_false])).symm
  have hmUY_col : ∀ y, sumFin (fun u => mUY u y) = q := fun y => by
    dsimp [mUY]; rw [sumFin_swap, ← hmVY_col y]
    apply sumFin_congr; intro v
    rw [sumFin_eq_single _ (leafRoot v) (fun u hu => by
      have hne : leafRoot v ≠ u := fun h => hu h.symm; simp only [hne, ite_false])]
    simp only [ite_true]
  -- Extract `r0` disjoint paths `(x, uOf x, yOf x)` via `extract_disjoint_three_paths`
  rcases extract_disjoint_three_paths hq_pos (fun x u => F (.v0 x) (.v1i u)) mUY
    hcons_v0 (fun u => (hmUY_row u).symm)
    (fun u => Nat.le_trans (by rw [← hcons_v1i u]; exact hF_1io_le u) hD1_le_q)
    hmUY_col with ⟨uOf, yOf, hu_inj, hy_inj, h01_pos, hmUY_pos⟩
  -- For each `x`, pick leaf `vOf x` with `leafRoot (vOf x) = uOf x` and `wOf x ∈ S_{vOf x}` with `ETh (wOf x) (yOf x)`
  have hex_vw : ∀ x : Fin r0, ∃ v : Fin rL, leafRoot v = uOf x ∧ ∃ w : Fin rT, inStar v w ∧ 0 < F (.vTo w) (.vh (yOf x)) := fun x => by
    have hp := hmUY_pos x; dsimp [mUY] at hp
    rcases (sumFin_pos_iff _).mp hp with ⟨v, hv⟩
    by_cases hr : leafRoot v = uOf x
    · simp only [hr, ite_true] at hv
      dsimp [mVY] at hv
      rcases (sumFin_pos_iff _).mp hv with ⟨w, hw⟩
      by_cases hs : inStar v w
      · simp only [hs, ite_true] at hw; exact ⟨v, hr, w, hs, hw⟩
      · simp only [hs, ite_false] at hw; omega
    · simp only [hr, ite_false] at hv; omega
  let vOf : Fin r0 → Fin rL := fun x => Classical.choose (hex_vw x)
  have hvOf_spec : ∀ x, leafRoot (vOf x) = uOf x ∧ ∃ w : Fin rT, inStar (vOf x) w ∧ 0 < F (.vTo w) (.vh (yOf x)) :=
    fun x => Classical.choose_spec (hex_vw x)
  have hvOf_anc : ∀ x, FT.anc 1 (Nat.le_refl 1) hL1 (vOf x) = uOf x := fun x => (hvOf_spec x).1
  have hvOf_inj : ∀ x₁ x₂, vOf x₁ = vOf x₂ → x₁ = x₂ := fun x₁ x₂ heq =>
    hu_inj x₁ x₂ (by rw [← (hvOf_spec x₁).1, ← (hvOf_spec x₂).1, heq])
  -- Define `topMatch : Fin rL → Fin rT` (injective!) matching `vOf x ↦ wOf x` and other `v ↦ any w ∈ S_v`
  let topMatch : Fin rL → Fin rT := fun v =>
    if hx : ∃ x : Fin r0, vOf x = v then Classical.choose (hvOf_spec (Classical.choose hx)).2
    else Classical.choose (hstar_nonempty v)
  have htop_star : ∀ v, inStar v (topMatch v) := fun v => by
    dsimp [topMatch]
    by_cases hx : ∃ x : Fin r0, vOf x = v
    · simp only [hx, dite_true]
      have h1 := (Classical.choose_spec (hvOf_spec (Classical.choose hx)).2).1
      have heq := Classical.choose_spec hx
      exact @Eq.subst _ (fun z => inStar z _) _ _ heq h1
    · simp only [hx, dite_false]; exact Classical.choose_spec (hstar_nonempty v)
  have htop_inj : ∀ v₁ v₂, topMatch v₁ = topMatch v₂ → v₁ = v₂ := fun v₁ v₂ heq =>
    hstar_disj v₁ v₂ (topMatch v₁) (htop_star v₁) (heq ▸ htop_star v₂)
  have htop_edge : ∀ v, ELT v (topMatch v) := fun v =>
    (hF_LT v (topMatch v)).2 (by have h := htop_star v; dsimp [inStar] at h; omega)
  have htop_at_vOf : ∀ x, ETh (topMatch (vOf x)) (yOf x) := fun x => by
    have hx : ∃ x' : Fin r0, vOf x' = vOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hvOf_inj _ _ (Classical.choose_spec hx)
    have hteq : topMatch (vOf x) = Classical.choose (hvOf_spec (Classical.choose hx)).2 := by
      simp only [topMatch, hx, dite_true]
    have hpos : 0 < F (.vTo (topMatch (vOf x))) (.vh (yOf x)) := by
      rw [hteq, hch]; exact (Classical.choose_spec (hvOf_spec x).2).2
    exact (hF_Th (topMatch (vOf x)) (yOf x)).2 hpos
  -- Peel `FT` with `choice u := vOf x` if `u = uOf x`, else any leaf of `u`
  have hroot_nonempty : ∀ u : Fin r1, ∃ v : Fin rL, leafRoot v = u := fun u =>
    (cardPred_pos_iff _).mp (by rw [hroot_card u, hcL_eq]; exact hcL_pos)
  let choice : Fin r1 → Fin rL := fun u =>
    if hx : ∃ x : Fin r0, uOf x = u then vOf (Classical.choose hx)
    else Classical.choose (hroot_nonempty u)
  have hchoice_root : ∀ u, leafRoot (choice u) = u := fun u => by
    dsimp [choice]
    by_cases hx : ∃ x : Fin r0, uOf x = u
    · simp only [hx, dite_true]; exact (hvOf_spec _).1.trans (Classical.choose_spec hx)
    · simp only [hx, dite_false]; exact Classical.choose_spec (hroot_nonempty u)
  have hchoice_uOf : ∀ x, choice (uOf x) = vOf x := fun x => by
    have hx : ∃ x' : Fin r0, uOf x' = uOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hu_inj _ _ (Classical.choose_spec hx)
    simp only [choice, hx, dite_true, hch]
  rcases FT.peel hL1 choice hchoice_root with ⟨leafOf, hleaf_anc, hleaf_mono, hleaf_root, hleaf_top⟩
  -- Bijective inverse of `yOf : Fin r0 → Fin r0`
  have hy_surj := inj_imp_surj_fin yOf hy_inj
  let yInv : Fin r0 → Fin r0 := fun y => Classical.choose (hy_surj y)
  have hyInv_spec : ∀ y, yOf (yInv y) = y := fun y => Classical.choose_spec (hy_surj y)
  have hyInv_left : ∀ x, yInv (yOf x) = x := fun x => hy_inj _ _ (hyInv_spec (yOf x))
  -- Build chain decomposition `cid : Elem r → Fin rT`!
  let cid : Elem r → Fin rT := fun ⟨⟨j, hj⟩, a⟩ =>
    if hj0 : j = 0 then topMatch (vOf (a.cast (by subst hj0; rfl)))
    else if hjL : j ≤ L then topMatch (leafOf j (by omega) hjL a)
    else if hjT : j = h - 1 then a.cast (by subst hjT; rfl)
    else topMatch (vOf (yInv (a.cast (by
      have hjh : j = h := by omega
      subst j; exact h0h.symm))))
  -- Helper lemmas evaluating `cid` on each level
  have hcid_0 : ∀ x : Fin r0, cid ⟨0, x⟩ = topMatch (vOf x) := fun x => by rfl
  have hcid_mid : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjL : j ≤ L) (a : Fin (r ⟨j, by omega⟩)),
      cid ⟨⟨j, by omega⟩, a⟩ = topMatch (leafOf j hj1 hjL a) := fun j hj1 hjL a => by
    have h0 : ¬ (j = 0) := by omega
    simp only [cid, h0, hjL, dite_false, dite_true]
  have hcid_T : ∀ w : Fin rT, cid ⟨⟨h - 1, by omega⟩, w⟩ = w := fun w => by
    have h0 : ¬ (h - 1 = 0) := by omega
    have hL : ¬ (h - 1 ≤ L) := by omega
    simp only [cid, h0, hL, dite_false, dite_true]; rfl
  have hcid_h : ∀ y : Fin (r ⟨h, by omega⟩), cid ⟨⟨h, by omega⟩, y⟩ = topMatch (vOf (yInv (y.cast h0h.symm))) := fun y => by
    have h0 : ¬ (h = 0) := by omega
    have hL : ¬ (h ≤ L) := by omega
    have hT : ¬ (h = h - 1) := by omega
    simp only [cid, h0, hL, hT, dite_false]
  -- Prove `HasNesting P`!
  refine ⟨rT, cid, ?_, ?_, ?_⟩
  · -- Non-empty chains: every `w : Fin rT` hits level `h - 1`
    intro w; exact ⟨⟨⟨h - 1, by omega⟩, w⟩, hcid_T w⟩
  · -- Comparability of elements sharing a chain ID
    -- Helper: for any `e = ⟨⟨j, hj⟩, a⟩` with `cid e = w`:
    -- If `j = 0`, `a = x`, `w = topMatch (vOf x)`.
    -- If `1 ≤ j ≤ L`, `w = topMatch v` where `v = leafOf j a` and `FT.anc j v = a`.
    -- If `j = h - 1`, `a = w`.
    -- If `j = h`, `a = (yOf x).cast h0h`, `w = topMatch (vOf x)`.
    have hle_of_le_rank : ∀ (a b : Elem r), cid a = cid b → a.1.val ≤ b.1.val → P.le a b := by
      rintro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hcab hle
      dsimp at hle
      by_cases ha0 : ia = 0
      · subst ha0
        have hxa_eq : cid ⟨0, xa⟩ = topMatch (vOf xa) := hcid_0 xa
        by_cases hb0 : ib = 0
        · subst hb0
          have hxb_eq : cid ⟨0, xb⟩ = topMatch (vOf xb) := hcid_0 xb
          have hveq : vOf xa = vOf xb := htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
          have hx : xa = xb := hvOf_inj _ _ hveq
          subst hx; exact P.le_refl _
        · by_cases hbL : ib ≤ L
          · have hxb_eq := hcid_mid ib (by omega) hbL xb
            have hveq : vOf xa = leafOf ib (by omega) hbL xb :=
              htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
            have h01 : P.le ⟨0, xa⟩ ⟨⟨1, by omega⟩, uOf xa⟩ := hF_01_supp xa (uOf xa) (h01_pos xa)
            have h1b : P.le ⟨⟨1, by omega⟩, uOf xa⟩ ⟨⟨ib, hib⟩, xb⟩ := by
              have h1 := FT.anc_le 1 ib (Nat.le_refl 1) (by omega) hbL (vOf xa)
              rw [hvOf_anc xa] at h1
              have hanc_b : FT.anc ib (by omega) hbL (vOf xa) = xb := by
                rw [hveq]; exact hleaf_anc ib (by omega) hbL xb
              rw [hanc_b] at h1; exact h1
            exact P.le_trans _ _ _ h01 h1b
          · by_cases hbT : ib = h - 1
            · subst hbT
              have hxb_eq := hcid_T xb
              have hweq : topMatch (vOf xa) = xb := hxa_eq.symm.trans (hcab.trans hxb_eq)
              have h01 : P.le ⟨0, xa⟩ ⟨⟨1, by omega⟩, uOf xa⟩ := hF_01_supp xa (uOf xa) (h01_pos xa)
              have h1L : P.le ⟨⟨1, by omega⟩, uOf xa⟩ ⟨⟨L, by omega⟩, vOf xa⟩ := by
                have h1 := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 (vOf xa)] at h1; exact h1
              have hLT : P.le ⟨⟨L, by omega⟩, vOf xa⟩ ⟨⟨h - 1, hib⟩, xb⟩ := hweq ▸ htop_edge (vOf xa)
              exact P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) hLT
            · have hbh : ib = h := by omega
              subst ib
              have hxb_eq := hcid_h xb
              have hveq : vOf xa = vOf (yInv (xb.cast h0h.symm)) :=
                htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
              have hxe : xa = yInv (xb.cast h0h.symm) := hvOf_inj _ _ hveq
              have hyb : (yOf xa).cast h0h = xb := by
                rw [hxe, hyInv_spec]; exact Fin.ext rfl
              have h01 : P.le ⟨0, xa⟩ ⟨⟨1, by omega⟩, uOf xa⟩ := hF_01_supp xa (uOf xa) (h01_pos xa)
              have h1L : P.le ⟨⟨1, by omega⟩, uOf xa⟩ ⟨⟨L, by omega⟩, vOf xa⟩ := by
                have h1 := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 (vOf xa)] at h1; exact h1
              have hLT : P.le ⟨⟨L, by omega⟩, vOf xa⟩ ⟨⟨h - 1, by omega⟩, topMatch (vOf xa)⟩ := htop_edge (vOf xa)
              have hTh : P.le ⟨⟨h - 1, by omega⟩, topMatch (vOf xa)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ htop_at_vOf xa
              exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) hLT) hTh
      · by_cases haL : ia ≤ L
        · have hxa_eq := hcid_mid ia (by omega) haL xa
          by_cases hbL : ib ≤ L
          · have hxb_eq := hcid_mid ib (by omega) hbL xb
            have hveq : leafOf ia (by omega) haL xa = leafOf ib (by omega) hbL xb :=
              htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
            have h1 := FT.anc_le ia ib (by omega) hle hbL (leafOf ia (by omega) haL xa)
            rw [hleaf_anc ia (by omega) haL xa, hveq, hleaf_anc ib (by omega) hbL xb] at h1
            exact h1
          · by_cases hbT : ib = h - 1
            · subst hbT
              have hxb_eq := hcid_T xb
              have hweq : topMatch (leafOf ia (by omega) haL xa) = xb := hxa_eq.symm.trans (hcab.trans hxb_eq)
              have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (leafOf ia (by omega) haL xa)
              rw [hleaf_anc ia (by omega) haL xa, FT.anc_top hL1 _] at h1
              exact P.le_trans _ _ _ h1 (hweq ▸ htop_edge _)
            · have hbh : ib = h := by omega
              subst ib
              have hxb_eq := hcid_h xb
              have hveq : leafOf ia (by omega) haL xa = vOf (yInv (xb.cast h0h.symm)) :=
                htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
              let x0 := yInv (xb.cast h0h.symm)
              have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
              have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (vOf x0)
              have hanc_a : FT.anc ia (by omega) haL (vOf x0) = xa := by
                rw [← hveq]; exact hleaf_anc ia (by omega) haL xa
              rw [hanc_a, FT.anc_top hL1 _] at h1
              have hLT := htop_edge (vOf x0)
              have hTh : P.le ⟨⟨h - 1, by omega⟩, topMatch (vOf x0)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ htop_at_vOf x0
              exact P.le_trans _ _ _ (P.le_trans _ _ _ h1 hLT) hTh
        · by_cases haT : ia = h - 1
          · subst haT
            have hxa_eq := hcid_T xa
            by_cases hbT : ib = h - 1
            · subst hbT
              have hxb_eq := hcid_T xb
              have hx : xa = xb := hxa_eq.symm.trans (hcab.trans hxb_eq)
              subst hx; exact P.le_refl _
            · have hbh : ib = h := by omega
              subst ib
              have hxb_eq := hcid_h xb
              let x0 := yInv (xb.cast h0h.symm)
              have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
              have hwa : xa = topMatch (vOf x0) := hxa_eq.symm.trans (hcab.trans hxb_eq)
              rw [hwa]; exact hyb ▸ htop_at_vOf x0
          · have hah : ia = h := by omega
            have hbh : ib = h := by omega
            subst ia; subst ib
            have hxa_eq := hcid_h xa; have hxb_eq := hcid_h xb
            have hveq : vOf (yInv (xa.cast h0h.symm)) = vOf (yInv (xb.cast h0h.symm)) :=
              htop_inj _ _ (hxa_eq.symm.trans (hcab.trans hxb_eq))
            have hyeq : yInv (xa.cast h0h.symm) = yInv (xb.cast h0h.symm) := hvOf_inj _ _ hveq
            have hcast : xa.cast h0h.symm = xb.cast h0h.symm := by
              rw [← hyInv_spec (xa.cast h0h.symm), ← hyInv_spec (xb.cast h0h.symm), hyeq]
            have hx : xa = xb := Fin.ext (congrArg (Fin.val (n := r0)) hcast)
            subst hx; exact P.le_refl _
    intro a b hcab
    by_cases hle : a.1.val ≤ b.1.val
    · exact Or.inl (hle_of_le_rank a b hcab hle)
    · exact Or.inr (hle_of_le_rank b a hcab.symm (by omega))
  · -- Nesting: every chain `w` either has full rank set `{0..h}` (iff `w = topMatch (vOf x)`),
    -- or `{h - 1}` (iff `w ∉ range topMatch`), or a suffix `{s..h-1}` (`1 ≤ s ≤ L`)!
    have hfull_iff : ∀ w : Fin rT, (∃ x : Fin r0, topMatch (vOf x) = w) →
        (∀ i : Fin (h + 1), chainRanks cid w i) := by
      rintro w ⟨x, rfl⟩ ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨x, hcid_0 x⟩
      · by_cases hjL : j ≤ L
        · -- `uOf x` at level 1 has `leafOf 1 (uOf x) = choice (uOf x) = vOf x`, and `hleaf_mono` propagates to `j`!
          rcases hleaf_mono 1 j (Nat.le_refl 1) (by omega) hjL (uOf x) with ⟨y, hy⟩
          rw [hleaf_root (uOf x), hchoice_uOf x] at hy
          exact ⟨y, by rw [hcid_mid j (by omega) hjL y, hy]⟩
        · by_cases hjT : j = h - 1
          · subst hjT; exact ⟨topMatch (vOf x), hcid_T _⟩
          · have hjh : j = h := by omega
            subst hjh
            refine ⟨(yOf x).cast h0h, ?_⟩
            rw [hcid_h]
            have hcc : ((yOf x).cast h0h).cast h0h.symm = yOf x := Fin.ext rfl
            rw [hcc, hyInv_left x]
    have hhit_ends : ∀ w : Fin rT, (chainRanks cid w 0 ∨ chainRanks cid w ⟨h, by omega⟩) →
        ∃ x : Fin r0, topMatch (vOf x) = w := by
      intro w h0orH
      rcases h0orH with ⟨x, hx⟩ | ⟨y, hy⟩
      · rw [hcid_0 x] at hx; exact ⟨x, hx⟩
      · rw [hcid_h y] at hy; exact ⟨yInv (y.cast h0h.symm), hy⟩
    have hmid_up : ∀ w : Fin rT, ∀ (j₁ j₂ : Nat) (h1a : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ h - 1),
        chainRanks cid w ⟨j₁, by omega⟩ → chainRanks cid w ⟨j₂, by omega⟩ := by
      intro w j₁ j₂ h1a h12 h2 ⟨a, ha⟩
      by_cases hj2T : j₂ = h - 1
      · subst hj2T; exact ⟨w, hcid_T w⟩
      · have hj2L : j₂ ≤ L := by omega
        have hj1L : j₁ ≤ L := Nat.le_trans h12 hj2L
        rw [hcid_mid j₁ h1a hj1L a] at ha
        rcases hleaf_mono j₁ j₂ h1a h12 hj2L a with ⟨b, hb⟩
        exact ⟨b, by rw [hcid_mid j₂ (Nat.le_trans h1a h12) hj2L b, hb, ha]⟩
    -- Any two chains `w₁, w₂` without full rank set have suffix rank sets in `{1 .. h - 1}`, hence nested!
    intro w₁ w₂ hcard ⟨j, hj⟩ hj1
    by_cases hfull2 : ∃ x : Fin r0, topMatch (vOf x) = w₂
    · exact hfull_iff w₂ hfull2 ⟨j, hj⟩
    · by_cases hfull1 : ∃ x : Fin r0, topMatch (vOf x) = w₁
      · -- `w₁` has `h + 1` ranks, `w₂` misses rank `0`, so `|w₂| ≤ h`, contradicting `|w₁| ≤ |w₂|`!
        have hc1 : cardPred (h + 1) (chainRanks cid w₁) = h + 1 :=
          (cardPred_eq_n_iff _).mpr (hfull_iff w₁ hfull1)
        have hnot0 : ¬ chainRanks cid w₂ 0 := fun h0 => hfull2 (hhit_ends w₂ (Or.inl h0))
        have hcompl := cardPred_compl (chainRanks cid w₂)
        have hpos : 0 < cardPred (h + 1) (fun i => ¬ chainRanks cid w₂ i) :=
          (cardPred_pos_iff _).mpr ⟨0, hnot0⟩
        omega
      · -- Neither `w₁` nor `w₂` hits `0` or `h`; both are upward-closed in `{1 .. h - 1}`!
        have h1_not0 : ¬ chainRanks cid w₁ 0 := fun h0 => hfull1 (hhit_ends w₁ (Or.inl h0))
        have h1_noth : ¬ chainRanks cid w₁ ⟨h, by omega⟩ := fun hh' => hfull1 (hhit_ends w₁ (Or.inr hh'))
        have hj_ge1 : 1 ≤ j := by
          apply Classical.byContradiction; intro h0
          have hj0 : j = 0 := by omega
          subst hj0; exact h1_not0 hj1
        have hj_leT : j ≤ h - 1 := by
          apply Classical.byContradiction; intro hh'
          have hjh : j = h := by omega
          subst j; exact h1_noth hj1
        apply Classical.byContradiction; intro hnj2
        -- Every rank `k` of `w₂` must have `j < k` (since `w₂` is upward-closed in `{1..h-1}` and misses `j`)!
        -- Therefore `chainRanks cid w₂` is a STRICT subset of `chainRanks cid w₁` (since `j ∈ w₁ \ w₂`)!
        have hsub : ∀ i : Fin (h + 1), chainRanks cid w₂ i → chainRanks cid w₁ i := by
          intro ⟨k, hk⟩ hk2
          have hk_ge1 : 1 ≤ k := by
            apply Classical.byContradiction; intro h0
            have hk0 : k = 0 := by omega
            subst k
            exact hfull2 (hhit_ends w₂ (Or.inl hk2))
          have hk_leT : k ≤ h - 1 := by
            apply Classical.byContradiction; intro hh'
            have hkh : k = h := by omega
            subst k
            exact hfull2 (hhit_ends w₂ (Or.inr hk2))
          by_cases hkj : k ≤ j
          · exfalso; exact hnj2 (hmid_up w₂ k j hk_ge1 hkj hj_leT hk2)
          · exact hmid_up w₁ j k hj_ge1 (by omega) hk_leT hj1
        have hlt := cardPred_lt_of_strict_sub _ _ hsub ⟨j, hj⟩ hj1 hnj2
        omega

/-! ## Part 5: Unified `N_q^{(bc)}` Network for Theorem 3(b) and 3(c) -/

private inductive HbcNode (r0 r1 rL rA rB : Nat) where
  | s | t
  | v0 (x : Fin r0)
  | v1i (u : Fin r1)
  | v1o (u : Fin r1)
  | vLi (v : Fin rL)
  | vLo (v : Fin rL)
  | vAi (a : Fin rA)
  | vAo (a : Fin rA)
  | vBi (b : Fin rB)
  | vBo (b : Fin rB)
  | vh (y : Fin r0)
  deriving DecidableEq

private def hbcSize (r0 r1 rL rA rB : Nat) : Nat :=
  2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + r0

private def hbcEnc {r0 r1 rL rA rB : Nat} : HbcNode r0 r1 rL rA rB → Fin (hbcSize r0 r1 rL rA rB)
  | .s => ⟨0, by unfold hbcSize; omega⟩
  | .t => ⟨1, by unfold hbcSize; omega⟩
  | .v0 x => ⟨2 + x.val, by unfold hbcSize; omega⟩
  | .v1i u => ⟨2 + r0 + u.val, by unfold hbcSize; omega⟩
  | .v1o u => ⟨2 + r0 + r1 + u.val, by unfold hbcSize; omega⟩
  | .vLi v => ⟨2 + r0 + r1 + r1 + v.val, by unfold hbcSize; omega⟩
  | .vLo v => ⟨2 + r0 + r1 + r1 + rL + v.val, by unfold hbcSize; omega⟩
  | .vAi a => ⟨2 + r0 + r1 + r1 + rL + rL + a.val, by unfold hbcSize; omega⟩
  | .vAo a => ⟨2 + r0 + r1 + r1 + rL + rL + rA + a.val, by unfold hbcSize; omega⟩
  | .vBi b => ⟨2 + r0 + r1 + r1 + rL + rL + rA + rA + b.val, by unfold hbcSize; omega⟩
  | .vBo b => ⟨2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + b.val, by unfold hbcSize; omega⟩
  | .vh y => ⟨2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + y.val, by unfold hbcSize; omega⟩

private def hbcDec {r0 r1 rL rA rB : Nat} (p : Fin (hbcSize r0 r1 rL rA rB)) : HbcNode r0 r1 rL rA rB :=
  if h00 : p.val = 0 then .s
  else if h01 : p.val = 1 then .t
  else if h0 : p.val < 2 + r0 then .v0 ⟨p.val - 2, by omega⟩
  else if h1i : p.val < 2 + r0 + r1 then .v1i ⟨p.val - (2 + r0), by omega⟩
  else if h1o : p.val < 2 + r0 + r1 + r1 then .v1o ⟨p.val - (2 + r0 + r1), by omega⟩
  else if hLi : p.val < 2 + r0 + r1 + r1 + rL then .vLi ⟨p.val - (2 + r0 + r1 + r1), by omega⟩
  else if hLo : p.val < 2 + r0 + r1 + r1 + rL + rL then .vLo ⟨p.val - (2 + r0 + r1 + r1 + rL), by omega⟩
  else if hAi : p.val < 2 + r0 + r1 + r1 + rL + rL + rA then .vAi ⟨p.val - (2 + r0 + r1 + r1 + rL + rL), by omega⟩
  else if hAo : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA then .vAo ⟨p.val - (2 + r0 + r1 + r1 + rL + rL + rA), by omega⟩
  else if hBi : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB then .vBi ⟨p.val - (2 + r0 + r1 + r1 + rL + rL + rA + rA), by omega⟩
  else if hBo : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB then .vBo ⟨p.val - (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB), by omega⟩
  else .vh ⟨p.val - (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB), by have hp := p.isLt; unfold hbcSize at hp; omega⟩

private theorem hbcDec_enc {r0 r1 rL rA rB : Nat} (x : HbcNode r0 r1 rL rA rB) : hbcDec (hbcEnc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | v0 i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1i i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1o i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vLi i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : 2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1 + rL := by omega
    simp only [h0, h1, h2, h3, h4, h5, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vLo i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : 2 + r0 + r1 + r1 + rL + i.val < 2 + r0 + r1 + r1 + rL + rL := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vAi i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : 2 + r0 + r1 + r1 + rL + rL + i.val < 2 + r0 + r1 + r1 + rL + rL + rA := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vAo i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1 + r1 + rL + rL + rA) := by omega
    have h8 : 2 + r0 + r1 + r1 + rL + rL + rA + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vBi i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1 + rL + rL + rA) := by omega
    have h8 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA) := by omega
    have h9 : 2 + r0 + r1 + r1 + rL + rL + rA + rA + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vBo i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA) := by omega
    have h8 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA) := by omega
    have h9 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB) := by omega
    have h10 : 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | vh i =>
    unfold hbcEnc hbcDec
    have h0 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL + rL) := by omega
    have h7 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA) := by omega
    have h8 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA) := by omega
    have h9 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB) := by omega
    have h10 : ¬ (2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB + i.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB) := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem hbcEnc_dec {r0 r1 rL rA rB : Nat} (p : Fin (hbcSize r0 r1 rL rA rB)) : hbcEnc (hbcDec p) = p := by
  unfold hbcDec
  by_cases h00 : p.val = 0
  · simp only [h00, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
  · simp only [h00, dite_false]
    by_cases h01 : p.val = 1
    · simp only [h01, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
    · simp only [h01, dite_false]
      by_cases h0 : p.val < 2 + r0
      · simp only [h0, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
      · simp only [h0, dite_false]
        by_cases h1i : p.val < 2 + r0 + r1
        · simp only [h1i, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
        · simp only [h1i, dite_false]
          by_cases h1o : p.val < 2 + r0 + r1 + r1
          · simp only [h1o, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
          · simp only [h1o, dite_false]
            by_cases hLi : p.val < 2 + r0 + r1 + r1 + rL
            · simp only [hLi, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
            · simp only [hLi, dite_false]
              by_cases hLo : p.val < 2 + r0 + r1 + r1 + rL + rL
              · simp only [hLo, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
              · simp only [hLo, dite_false]
                by_cases hAi : p.val < 2 + r0 + r1 + r1 + rL + rL + rA
                · simp only [hAi, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
                · simp only [hAi, dite_false]
                  by_cases hAo : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA
                  · simp only [hAo, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
                  · simp only [hAo, dite_false]
                    by_cases hBi : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB
                    · simp only [hBi, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
                    · simp only [hBi, dite_false]
                      by_cases hBo : p.val < 2 + r0 + r1 + r1 + rL + rL + rA + rA + rB + rB
                      · simp only [hBo, dite_true]; exact Fin.ext (by dsimp [hbcEnc]; omega)
                      · simp only [hBo, dite_false]; exact Fin.ext (by dsimp [hbcEnc]; omega)

private theorem hbcSum_single {r0 r1 rL rA rB : Nat} (g : Fin (hbcSize r0 r1 rL rA rB) → Nat)
    (node : HbcNode r0 r1 rL rA rB) (hzero : ∀ b, hbcDec b ≠ node → g b = 0) :
    sumFin g = g (hbcEnc node) :=
  sumFin_eq_single g (hbcEnc node) (fun b hb => hzero b (fun h => hb (by rw [← hbcEnc_dec b, h])))

private theorem hbcSum_layer {r0 r1 rL rA rB len : Nat} (g : Fin (hbcSize r0 r1 rL rA rB) → Nat)
    (ctor : Fin len → HbcNode r0 r1 rL rA rB) (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, hbcDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (hbcEnc (ctor i))) := by
  let emb : Fin len → Fin (hbcSize r0 r1 rL rA rB) := fun i => hbcEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg hbcDec h; simp only [emb, hbcDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, hbcEnc_dec]⟩)

/-- Factored Case (c) chain assembly from peeled `DivForest` + top matchings (avoids `whnf` blowup). -/
private theorem higher_c_nest_of_peel {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hh : 4 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (FT : DivForest P (h - 3) (by omega))
    (uOf : Fin (r 0) → Fin (r ⟨1, by omega⟩))
    (vOf : Fin (r 0) → Fin (r ⟨h - 3, by omega⟩))
    (yOf yInv : Fin (r 0) → Fin (r 0))
    (aMatch : Fin (r ⟨h - 3, by omega⟩) → Fin (r ⟨h - 2, by omega⟩))
    (bMatch : Fin (r ⟨h - 3, by omega⟩) → Fin (r ⟨h - 1, by omega⟩))
    (upA : Fin (r ⟨h - 2, by omega⟩) → Fin (r ⟨h - 1, by omega⟩))
    (leafOf : ∀ j (_hj1 : 1 ≤ j) (_hjL : j ≤ h - 3), Fin (r ⟨j, by omega⟩) → Fin (r ⟨h - 3, by omega⟩))
    (hleaf_anc : ∀ j hj1 hjL e, FT.anc j hj1 hjL (leafOf j hj1 hjL e) = e)
    (hleaf_mono : ∀ j₁ j₂ (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ h - 3) (a : Fin (r ⟨j₁, by omega⟩)),
      ∃ b : Fin (r ⟨j₂, by omega⟩), leafOf j₂ (Nat.le_trans h1 h12) h2 b = leafOf j₁ h1 (Nat.le_trans h12 h2) a)
    (hleaf_uOf : ∀ x, leafOf 1 (Nat.le_refl 1) (by omega) (uOf x) = vOf x)
    (hvOf_anc : ∀ x, FT.anc 1 (Nat.le_refl 1) (by omega) (vOf x) = uOf x)
    (hvOf_inj : ∀ x₁ x₂, vOf x₁ = vOf x₂ → x₁ = x₂)
    (hyInv_spec : ∀ y, yOf (yInv y) = y)
    (hyInv_left : ∀ x, yInv (yOf x) = x)
    (h01_edge : ∀ x, P.le ⟨0, x⟩ ⟨⟨1, by omega⟩, uOf x⟩)
    (haM_edge : ∀ v, P.le ⟨⟨h - 3, by omega⟩, v⟩ ⟨⟨h - 2, by omega⟩, aMatch v⟩)
    (hbM_inj : ∀ v₁ v₂, bMatch v₁ = bMatch v₂ → v₁ = v₂)
    (hbM_at_vOf : ∀ x, P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf x)⟩ ⟨⟨h, by omega⟩, (yOf x).cast h0h⟩)
    (hupA_inj : ∀ a₁ a₂, upA a₁ = upA a₂ → a₁ = a₂)
    (hupA_edge : ∀ a', P.le ⟨⟨h - 2, by omega⟩, a'⟩ ⟨⟨h - 1, by omega⟩, upA a'⟩)
    (hupA_bM : ∀ v, upA (aMatch v) = bMatch v) :
    HasNesting P := by
  let L := h - 3
  have hL1 : 1 ≤ L := by omega
  let r0 := r 0
  let rA := r ⟨h - 2, by omega⟩
  let rB := r ⟨h - 1, by omega⟩
  let cid : Elem r → Fin rB := fun ⟨⟨j, hj⟩, e⟩ =>
    if hj0 : j = 0 then bMatch (vOf (e.cast (by subst hj0; rfl)))
    else if hjL : j ≤ L then bMatch (leafOf j (by omega) hjL e)
    else if hjA : j = h - 2 then upA (e.cast (by subst hjA; rfl))
    else if hjB : j = h - 1 then e.cast (by subst hjB; rfl)
    else bMatch (vOf (yInv (e.cast (by
      have hjh : j = h := by omega
      subst j; exact h0h.symm))))
  have hcid_0 : ∀ x : Fin r0, cid ⟨0, x⟩ = bMatch (vOf x) := fun _ => rfl
  have hcid_mid : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjL : j ≤ L) (e : Fin (r ⟨j, by omega⟩)),
      cid ⟨⟨j, by omega⟩, e⟩ = bMatch (leafOf j hj1 hjL e) := fun j hj1 hjL e => by
    have h0 : ¬ (j = 0) := by omega
    simp only [cid, h0, hjL, dite_false, dite_true]
  have hcid_A : ∀ a' : Fin rA, cid ⟨⟨h - 2, by omega⟩, a'⟩ = upA a' := fun a' => by
    have h0 : ¬ (h - 2 = 0) := by omega
    have hL : ¬ (h - 2 ≤ L) := by omega
    simp only [cid, h0, hL, dite_false, dite_true]; rfl
  have hcid_B : ∀ b' : Fin rB, cid ⟨⟨h - 1, by omega⟩, b'⟩ = b' := fun b' => by
    have h0 : ¬ (h - 1 = 0) := by omega
    have hL : ¬ (h - 1 ≤ L) := by omega
    have hA : ¬ (h - 1 = h - 2) := by omega
    simp only [cid, h0, hL, hA, dite_false, dite_true]; rfl
  have hcid_h : ∀ y : Fin (r ⟨h, by omega⟩), cid ⟨⟨h, by omega⟩, y⟩ = bMatch (vOf (yInv (y.cast h0h.symm))) := fun y => by
    have h0 : ¬ (h = 0) := by omega
    have hL : ¬ (h ≤ L) := by omega
    have hA : ¬ (h = h - 2) := by omega
    have hB : ¬ (h = h - 1) := by omega
    simp only [cid, h0, hL, hA, hB, dite_false]
  refine ⟨rB, cid, fun b' => ⟨⟨⟨h - 1, by omega⟩, b'⟩, hcid_B b'⟩, ?_, ?_⟩
  · have hle_of_le_rank : ∀ (p q : Elem r), cid p = cid q → p.1.val ≤ q.1.val → P.le p q := by
      rintro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hcab hle
      dsimp at hle
      by_cases ha0 : ia = 0
      · subst ha0; have hxa := hcid_0 xa
        by_cases hb0 : ib = 0
        · subst hb0; have hxb := hcid_0 xb
          have hx : xa = xb := hvOf_inj _ _ (hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
          subst hx; exact P.le_refl _
        · by_cases hbL : ib ≤ L
          · have hxb := hcid_mid ib (by omega) hbL xb
            have hveq : vOf xa = leafOf ib (by omega) hbL xb := hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
            have h01 := h01_edge xa
            have h1b := FT.anc_le 1 ib (Nat.le_refl 1) (by omega) hbL (vOf xa)
            rw [hvOf_anc xa, hveq, hleaf_anc ib (by omega) hbL xb] at h1b
            exact P.le_trans _ _ _ h01 h1b
          · by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have haeq : aMatch (vOf xa) = xb := hupA_inj _ _ ((hupA_bM _).trans (hxa.symm.trans (hcab.trans hxb)))
              have h01 := h01_edge xa
              have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
              rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
              exact P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haeq ▸ haM_edge (vOf xa))
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hbeq : bMatch (vOf xa) = xb := hxa.symm.trans (hcab.trans hxb)
                have h01 := h01_edge xa
                have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf xa)⟩ ⟨⟨h - 1, hib⟩, xb⟩ :=
                  (hupA_bM (vOf xa) ▸ hbeq) ▸ hupA_edge (aMatch (vOf xa))
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haM_edge (vOf xa))) hAB
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                have hxe : xa = yInv (xb.cast h0h.symm) := hvOf_inj _ _ (hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
                have hyb : (yOf xa).cast h0h = xb := by rw [hxe, hyInv_spec]; exact Fin.ext rfl
                have h01 := h01_edge xa
                have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf xa)⟩ ⟨⟨h - 1, by omega⟩, bMatch (vOf xa)⟩ :=
                  hupA_bM (vOf xa) ▸ hupA_edge (aMatch (vOf xa))
                have hBh : P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf xa)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ hbM_at_vOf xa
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haM_edge (vOf xa))) hAB) hBh
      · by_cases haL : ia ≤ L
        · have hxa := hcid_mid ia (by omega) haL xa
          by_cases hbL : ib ≤ L
          · have hxb := hcid_mid ib (by omega) hbL xb
            have hveq := hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
            have h1 := FT.anc_le ia ib (by omega) hle hbL (leafOf ia (by omega) haL xa)
            rw [hleaf_anc ia (by omega) haL xa, hveq, hleaf_anc ib (by omega) hbL xb] at h1; exact h1
          · by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have haeq : aMatch (leafOf ia (by omega) haL xa) = xb :=
                hupA_inj _ _ ((hupA_bM _).trans (hxa.symm.trans (hcab.trans hxb)))
              have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (leafOf ia (by omega) haL xa)
              rw [hleaf_anc ia (by omega) haL xa, FT.anc_top hL1 _] at h1
              exact P.le_trans _ _ _ h1 (haeq ▸ haM_edge _)
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hbeq : bMatch (leafOf ia (by omega) haL xa) = xb := hxa.symm.trans (hcab.trans hxb)
                have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (leafOf ia (by omega) haL xa)
                rw [hleaf_anc ia (by omega) haL xa, FT.anc_top hL1 _] at h1
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (leafOf ia (by omega) haL xa)⟩ ⟨⟨h - 1, hib⟩, xb⟩ :=
                  (hupA_bM _ ▸ hbeq) ▸ hupA_edge _
                exact P.le_trans _ _ _ (P.le_trans _ _ _ h1 (haM_edge _)) hAB
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hveq : leafOf ia (by omega) haL xa = vOf x0 := hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (vOf x0)
                rw [← hveq, hleaf_anc ia (by omega) haL xa, hveq, FT.anc_top hL1 _] at h1
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf x0)⟩ ⟨⟨h - 1, by omega⟩, bMatch (vOf x0)⟩ :=
                  hupA_bM (vOf x0) ▸ hupA_edge (aMatch (vOf x0))
                have hBh : P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf x0)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ hbM_at_vOf x0
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h1 (haM_edge (vOf x0))) hAB) hBh
        · by_cases haA : ia = h - 2
          · subst haA; have hxa := hcid_A xa
            by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have hx : xa = xb := hupA_inj _ _ (hxa.symm.trans (hcab.trans hxb))
              subst hx; exact P.le_refl _
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hbeq : upA xa = xb := hxa.symm.trans (hcab.trans hxb)
                exact hbeq ▸ hupA_edge xa
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have hbeq : upA xa = bMatch (vOf x0) := hxa.symm.trans (hcab.trans hxb)
                exact P.le_trans _ _ _ (hbeq ▸ hupA_edge xa) (hyb ▸ hbM_at_vOf x0)
          · by_cases haB : ia = h - 1
            · subst haB; have hxa := hcid_B xa
              by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hx : xa = xb := hxa.symm.trans (hcab.trans hxb)
                subst hx; exact P.le_refl _
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have hbeq : xa = bMatch (vOf x0) := hxa.symm.trans (hcab.trans hxb)
                rw [hbeq]; exact hyb ▸ hbM_at_vOf x0
            · have hah : ia = h := by omega
              have hbh : ib = h := by omega
              subst ia; subst ib; have hxa := hcid_h xa; have hxb := hcid_h xb
              have hyeq : yInv (xa.cast h0h.symm) = yInv (xb.cast h0h.symm) :=
                hvOf_inj _ _ (hbM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
              have hcast : xa.cast h0h.symm = xb.cast h0h.symm := by
                rw [← hyInv_spec (xa.cast h0h.symm), ← hyInv_spec (xb.cast h0h.symm), hyeq]
              have hx : xa = xb := Fin.ext (congrArg (Fin.val (n := r0)) hcast)
              subst hx; exact P.le_refl _
    intro p q hcab
    by_cases hle : p.1.val ≤ q.1.val
    · exact Or.inl (hle_of_le_rank p q hcab hle)
    · exact Or.inr (hle_of_le_rank q p hcab.symm (by omega))
  · have hfull_iff : ∀ b' : Fin rB, (∃ x : Fin r0, bMatch (vOf x) = b') → ∀ i : Fin (h + 1), chainRanks cid b' i := by
      rintro b' ⟨x, rfl⟩ ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨x, hcid_0 x⟩
      · by_cases hjL : j ≤ L
        · rcases hleaf_mono 1 j (Nat.le_refl 1) (by omega) hjL (uOf x) with ⟨e, he⟩
          rw [hleaf_uOf x] at he
          exact ⟨e, by rw [hcid_mid j (by omega) hjL e, he]⟩
        · by_cases hjA : j = h - 2
          · subst hjA; exact ⟨aMatch (vOf x), by rw [hcid_A, hupA_bM]⟩
          · by_cases hjB : j = h - 1
            · subst hjB; exact ⟨bMatch (vOf x), hcid_B _⟩
            · have hjh : j = h := by omega
              subst hjh
              refine ⟨(yOf x).cast h0h, ?_⟩
              rw [hcid_h]; have hcc : ((yOf x).cast h0h).cast h0h.symm = yOf x := Fin.ext rfl
              rw [hcc, hyInv_left x]
    have hhit_ends : ∀ b' : Fin rB, (chainRanks cid b' 0 ∨ chainRanks cid b' ⟨h, by omega⟩) →
        ∃ x : Fin r0, bMatch (vOf x) = b' := by
      intro b' h0h'; rcases h0h' with ⟨x, hx⟩ | ⟨y, hy⟩
      · rw [hcid_0 x] at hx; exact ⟨x, hx⟩
      · rw [hcid_h y] at hy; exact ⟨yInv (y.cast h0h.symm), hy⟩
    have hmid_up : ∀ b' : Fin rB, ∀ (j₁ j₂ : Nat) (h1a : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ h - 1),
        chainRanks cid b' ⟨j₁, by omega⟩ → chainRanks cid b' ⟨j₂, by omega⟩ := by
      intro b' j₁ j₂ h1a h12 h2 ⟨e, he⟩
      by_cases hj2B : j₂ = h - 1
      · subst hj2B; exact ⟨b', hcid_B b'⟩
      · by_cases hj2A : j₂ = h - 2
        · subst hj2A
          by_cases hj1A : j₁ = h - 2
          · subst hj1A; exact ⟨e, he⟩
          · have hj1L : j₁ ≤ L := by omega
            rw [hcid_mid j₁ h1a hj1L e] at he
            exact ⟨aMatch (leafOf j₁ h1a hj1L e), by rw [hcid_A, hupA_bM, he]⟩
        · have hj2L : j₂ ≤ L := by omega
          have hj1L : j₁ ≤ L := Nat.le_trans h12 hj2L
          rw [hcid_mid j₁ h1a hj1L e] at he
          rcases hleaf_mono j₁ j₂ h1a h12 hj2L e with ⟨e', he'⟩
          exact ⟨e', by rw [hcid_mid j₂ (Nat.le_trans h1a h12) hj2L e', he', he]⟩
    intro w₁ w₂ hcard ⟨j, hj⟩ hj1
    by_cases hfull2 : ∃ x : Fin r0, bMatch (vOf x) = w₂
    · exact hfull_iff w₂ hfull2 ⟨j, hj⟩
    · by_cases hfull1 : ∃ x : Fin r0, bMatch (vOf x) = w₁
      · have hc1 : cardPred (h + 1) (chainRanks cid w₁) = h + 1 := (cardPred_eq_n_iff _).mpr (hfull_iff w₁ hfull1)
        have hnot0 : ¬ chainRanks cid w₂ 0 := fun h0 => hfull2 (hhit_ends w₂ (Or.inl h0))
        have hcompl := cardPred_compl (chainRanks cid w₂)
        have hpos : 0 < cardPred (h + 1) (fun i => ¬ chainRanks cid w₂ i) := (cardPred_pos_iff _).mpr ⟨0, hnot0⟩
        omega
      · have h1_not0 : ¬ chainRanks cid w₁ 0 := fun h0 => hfull1 (hhit_ends w₁ (Or.inl h0))
        have h1_noth : ¬ chainRanks cid w₁ ⟨h, by omega⟩ := fun hh' => hfull1 (hhit_ends w₁ (Or.inr hh'))
        have hj_ge1 : 1 ≤ j := by
          apply Classical.byContradiction; intro h0
          have hj0 : j = 0 := by omega
          subst hj0; exact h1_not0 hj1
        have hj_leB : j ≤ h - 1 := by
          apply Classical.byContradiction; intro hh'
          have hjh : j = h := by omega
          subst j; exact h1_noth hj1
        apply Classical.byContradiction; intro hnj2
        have hsub : ∀ i : Fin (h + 1), chainRanks cid w₂ i → chainRanks cid w₁ i := by
          intro ⟨k, hk⟩ hk2
          have hk_ge1 : 1 ≤ k := by
            apply Classical.byContradiction; intro h0
            have hk0 : k = 0 := by omega
            subst k; exact hfull2 (hhit_ends w₂ (Or.inl hk2))
          have hk_leB : k ≤ h - 1 := by
            apply Classical.byContradiction; intro hh'
            have hkh : k = h := by omega
            subst k; exact hfull2 (hhit_ends w₂ (Or.inr hk2))
          by_cases hkj : k ≤ j
          · exfalso; exact hnj2 (hmid_up w₂ k j hk_ge1 hkj hj_leB hk2)
          · exact hmid_up w₁ j k hj_ge1 (by omega) hk_leB hj1
        have hlt := cardPred_lt_of_strict_sub _ _ hsub ⟨j, hj⟩ hj1 hnj2
        omega

/-- Factored Case (b) chain assembly from peeled `DivForest` + top matchings (avoids `whnf` blowup). -/
private theorem higher_b_nest_of_peel {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hh : 4 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (FT : DivForest P (h - 3) (by omega))
    (uOf : Fin (r 0) → Fin (r ⟨1, by omega⟩))
    (vOf : Fin (r 0) → Fin (r ⟨h - 3, by omega⟩))
    (yOf yInv : Fin (r 0) → Fin (r 0))
    (aMatch : Fin (r ⟨h - 3, by omega⟩) → Fin (r ⟨h - 2, by omega⟩))
    (bMatch : Fin (r ⟨h - 3, by omega⟩) → Fin (r ⟨h - 1, by omega⟩))
    (dnB : Fin (r ⟨h - 1, by omega⟩) → Fin (r ⟨h - 2, by omega⟩))
    (leafOf : ∀ j (_hj1 : 1 ≤ j) (_hjL : j ≤ h - 3), Fin (r ⟨j, by omega⟩) → Fin (r ⟨h - 3, by omega⟩))
    (hleaf_anc : ∀ j hj1 hjL e, FT.anc j hj1 hjL (leafOf j hj1 hjL e) = e)
    (hleaf_mono : ∀ j₁ j₂ (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ h - 3) (a : Fin (r ⟨j₁, by omega⟩)),
      ∃ b : Fin (r ⟨j₂, by omega⟩), leafOf j₂ (Nat.le_trans h1 h12) h2 b = leafOf j₁ h1 (Nat.le_trans h12 h2) a)
    (hleaf_uOf : ∀ x, leafOf 1 (Nat.le_refl 1) (by omega) (uOf x) = vOf x)
    (hvOf_anc : ∀ x, FT.anc 1 (Nat.le_refl 1) (by omega) (vOf x) = uOf x)
    (hvOf_inj : ∀ x₁ x₂, vOf x₁ = vOf x₂ → x₁ = x₂)
    (hyInv_spec : ∀ y, yOf (yInv y) = y)
    (hyInv_left : ∀ x, yInv (yOf x) = x)
    (h01_edge : ∀ x, P.le ⟨0, x⟩ ⟨⟨1, by omega⟩, uOf x⟩)
    (haM_inj : ∀ v₁ v₂, aMatch v₁ = aMatch v₂ → v₁ = v₂)
    (haM_edge : ∀ v, P.le ⟨⟨h - 3, by omega⟩, v⟩ ⟨⟨h - 2, by omega⟩, aMatch v⟩)
    (hbM_at_vOf : ∀ x, P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf x)⟩ ⟨⟨h, by omega⟩, (yOf x).cast h0h⟩)
    (hdnB_inj : ∀ b₁ b₂, dnB b₁ = dnB b₂ → b₁ = b₂)
    (hdnB_edge : ∀ b', P.le ⟨⟨h - 2, by omega⟩, dnB b'⟩ ⟨⟨h - 1, by omega⟩, b'⟩)
    (hdnB_aM : ∀ v, dnB (bMatch v) = aMatch v) :
    HasNesting P := by
  let L := h - 3
  have hL1 : 1 ≤ L := by omega
  let r0 := r 0
  let rA := r ⟨h - 2, by omega⟩
  let rB := r ⟨h - 1, by omega⟩
  let cid : Elem r → Fin rA := fun ⟨⟨j, hj⟩, e⟩ =>
    if hj0 : j = 0 then aMatch (vOf (e.cast (by subst hj0; rfl)))
    else if hjL : j ≤ L then aMatch (leafOf j (by omega) hjL e)
    else if hjA : j = h - 2 then e.cast (by subst hjA; rfl)
    else if hjB : j = h - 1 then dnB (e.cast (by subst hjB; rfl))
    else aMatch (vOf (yInv (e.cast (by
      have hjh : j = h := by omega
      subst j; exact h0h.symm))))
  have hcid_0 : ∀ x : Fin r0, cid ⟨0, x⟩ = aMatch (vOf x) := fun _ => rfl
  have hcid_mid : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjL : j ≤ L) (e : Fin (r ⟨j, by omega⟩)),
      cid ⟨⟨j, by omega⟩, e⟩ = aMatch (leafOf j hj1 hjL e) := fun j hj1 hjL e => by
    have h0 : ¬ (j = 0) := by omega
    simp only [cid, h0, hjL, dite_false, dite_true]
  have hcid_A : ∀ a' : Fin rA, cid ⟨⟨h - 2, by omega⟩, a'⟩ = a' := fun a' => by
    have h0 : ¬ (h - 2 = 0) := by omega
    have hL : ¬ (h - 2 ≤ L) := by omega
    simp only [cid, h0, hL, dite_false, dite_true]; rfl
  have hcid_B : ∀ b' : Fin rB, cid ⟨⟨h - 1, by omega⟩, b'⟩ = dnB b' := fun b' => by
    have h0 : ¬ (h - 1 = 0) := by omega
    have hL : ¬ (h - 1 ≤ L) := by omega
    have hA : ¬ (h - 1 = h - 2) := by omega
    simp only [cid, h0, hL, hA, dite_false, dite_true]; rfl
  have hcid_h : ∀ y : Fin (r ⟨h, by omega⟩), cid ⟨⟨h, by omega⟩, y⟩ = aMatch (vOf (yInv (y.cast h0h.symm))) := fun y => by
    have h0 : ¬ (h = 0) := by omega
    have hL : ¬ (h ≤ L) := by omega
    have hA : ¬ (h = h - 2) := by omega
    have hB : ¬ (h = h - 1) := by omega
    simp only [cid, h0, hL, hA, hB, dite_false]
  refine ⟨rA, cid, fun a' => ⟨⟨⟨h - 2, by omega⟩, a'⟩, hcid_A a'⟩, ?_, ?_⟩
  · have hle_of_le_rank : ∀ (p q : Elem r), cid p = cid q → p.1.val ≤ q.1.val → P.le p q := by
      rintro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hcab hle
      dsimp at hle
      by_cases ha0 : ia = 0
      · subst ha0; have hxa := hcid_0 xa
        by_cases hb0 : ib = 0
        · subst hb0; have hxb := hcid_0 xb
          have hx : xa = xb := hvOf_inj _ _ (haM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
          subst hx; exact P.le_refl _
        · by_cases hbL : ib ≤ L
          · have hxb := hcid_mid ib (by omega) hbL xb
            have hveq : vOf xa = leafOf ib (by omega) hbL xb := haM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
            have h01 := h01_edge xa
            have h1b := FT.anc_le 1 ib (Nat.le_refl 1) (by omega) hbL (vOf xa)
            rw [hvOf_anc xa, hveq, hleaf_anc ib (by omega) hbL xb] at h1b
            exact P.le_trans _ _ _ h01 h1b
          · by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have haeq : aMatch (vOf xa) = xb := hxa.symm.trans (hcab.trans hxb)
              have h01 := h01_edge xa
              have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
              rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
              exact P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haeq ▸ haM_edge (vOf xa))
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hbeq : bMatch (vOf xa) = xb := hdnB_inj _ _ ((hdnB_aM _).trans (hxa.symm.trans (hcab.trans hxb)))
                have h01 := h01_edge xa
                have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf xa)⟩ ⟨⟨h - 1, hib⟩, xb⟩ :=
                  hdnB_aM (vOf xa) ▸ hbeq ▸ hdnB_edge xb
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haM_edge (vOf xa))) hAB
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                have hxe : xa = yInv (xb.cast h0h.symm) := hvOf_inj _ _ (haM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
                have hyb : (yOf xa).cast h0h = xb := by rw [hxe, hyInv_spec]; exact Fin.ext rfl
                have h01 := h01_edge xa
                have h1L := FT.anc_le 1 L (Nat.le_refl 1) hL1 (Nat.le_refl L) (vOf xa)
                rw [hvOf_anc xa, FT.anc_top hL1 _] at h1L
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf xa)⟩ ⟨⟨h - 1, by omega⟩, bMatch (vOf xa)⟩ :=
                  hdnB_aM (vOf xa) ▸ hdnB_edge (bMatch (vOf xa))
                have hBh : P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf xa)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ hbM_at_vOf xa
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h01 h1L) (haM_edge (vOf xa))) hAB) hBh
      · by_cases haL : ia ≤ L
        · have hxa := hcid_mid ia (by omega) haL xa
          by_cases hbL : ib ≤ L
          · have hxb := hcid_mid ib (by omega) hbL xb
            have hveq := haM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
            have h1 := FT.anc_le ia ib (by omega) hle hbL (leafOf ia (by omega) haL xa)
            rw [hleaf_anc ia (by omega) haL xa, hveq, hleaf_anc ib (by omega) hbL xb] at h1; exact h1
          · by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have haeq : aMatch (leafOf ia (by omega) haL xa) = xb := hxa.symm.trans (hcab.trans hxb)
              have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (leafOf ia (by omega) haL xa)
              rw [hleaf_anc ia (by omega) haL xa, FT.anc_top hL1 _] at h1
              exact P.le_trans _ _ _ h1 (haeq ▸ haM_edge _)
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hbeq : bMatch (leafOf ia (by omega) haL xa) = xb :=
                  hdnB_inj _ _ ((hdnB_aM _).trans (hxa.symm.trans (hcab.trans hxb)))
                have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (leafOf ia (by omega) haL xa)
                rw [hleaf_anc ia (by omega) haL xa, FT.anc_top hL1 _] at h1
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (leafOf ia (by omega) haL xa)⟩ ⟨⟨h - 1, hib⟩, xb⟩ :=
                  hdnB_aM _ ▸ hbeq ▸ hdnB_edge xb
                exact P.le_trans _ _ _ (P.le_trans _ _ _ h1 (haM_edge _)) hAB
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hveq : leafOf ia (by omega) haL xa = vOf x0 := haM_inj _ _ (hxa.symm.trans (hcab.trans hxb))
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have h1 := FT.anc_le ia L (by omega) haL (Nat.le_refl L) (vOf x0)
                rw [← hveq, hleaf_anc ia (by omega) haL xa, hveq, FT.anc_top hL1 _] at h1
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf x0)⟩ ⟨⟨h - 1, by omega⟩, bMatch (vOf x0)⟩ :=
                  hdnB_aM (vOf x0) ▸ hdnB_edge (bMatch (vOf x0))
                have hBh : P.le ⟨⟨h - 1, by omega⟩, bMatch (vOf x0)⟩ ⟨⟨h, hib⟩, xb⟩ := hyb ▸ hbM_at_vOf x0
                exact P.le_trans _ _ _ (P.le_trans _ _ _ (P.le_trans _ _ _ h1 (haM_edge (vOf x0))) hAB) hBh
        · by_cases haA : ia = h - 2
          · subst haA; have hxa := hcid_A xa
            by_cases hbA : ib = h - 2
            · subst hbA; have hxb := hcid_A xb
              have hx : xa = xb := hxa.symm.trans (hcab.trans hxb)
              subst hx; exact P.le_refl _
            · by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have haeq : xa = dnB xb := hxa.symm.trans (hcab.trans hxb)
                rw [haeq]; exact hdnB_edge xb
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have haeq : xa = aMatch (vOf x0) := hxa.symm.trans (hcab.trans hxb)
                rw [haeq]
                have hAB : P.le ⟨⟨h - 2, by omega⟩, aMatch (vOf x0)⟩ ⟨⟨h - 1, by omega⟩, bMatch (vOf x0)⟩ :=
                  hdnB_aM (vOf x0) ▸ hdnB_edge (bMatch (vOf x0))
                exact P.le_trans _ _ _ hAB (hyb ▸ hbM_at_vOf x0)
          · by_cases haB : ia = h - 1
            · subst haB; have hxa := hcid_B xa
              by_cases hbB : ib = h - 1
              · subst hbB; have hxb := hcid_B xb
                have hx : xa = xb := hdnB_inj _ _ (hxa.symm.trans (hcab.trans hxb))
                subst hx; exact P.le_refl _
              · have hbh : ib = h := by omega
                subst ib; have hxb := hcid_h xb
                let x0 := yInv (xb.cast h0h.symm)
                have hyb : (yOf x0).cast h0h = xb := by dsimp [x0]; rw [hyInv_spec]; exact Fin.ext rfl
                have hbeq : xa = bMatch (vOf x0) := hdnB_inj _ _ (hxa.symm.trans (hcab.trans (hxb.trans (hdnB_aM (vOf x0)).symm)))
                rw [hbeq]; exact hyb ▸ hbM_at_vOf x0
            · have hah : ia = h := by omega
              have hbh : ib = h := by omega
              subst ia; subst ib; have hxa := hcid_h xa; have hxb := hcid_h xb
              have hyeq : yInv (xa.cast h0h.symm) = yInv (xb.cast h0h.symm) :=
                hvOf_inj _ _ (haM_inj _ _ (hxa.symm.trans (hcab.trans hxb)))
              have hcast : xa.cast h0h.symm = xb.cast h0h.symm := by
                rw [← hyInv_spec (xa.cast h0h.symm), ← hyInv_spec (xb.cast h0h.symm), hyeq]
              have hx : xa = xb := Fin.ext (congrArg (Fin.val (n := r0)) hcast)
              subst hx; exact P.le_refl _
    intro p q hcab
    by_cases hle : p.1.val ≤ q.1.val
    · exact Or.inl (hle_of_le_rank p q hcab hle)
    · exact Or.inr (hle_of_le_rank q p hcab.symm (by omega))
  · have hfull_iff : ∀ a' : Fin rA, (∃ x : Fin r0, aMatch (vOf x) = a') → ∀ i : Fin (h + 1), chainRanks cid a' i := by
      rintro a' ⟨x, rfl⟩ ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨x, hcid_0 x⟩
      · by_cases hjL : j ≤ L
        · rcases hleaf_mono 1 j (Nat.le_refl 1) (by omega) hjL (uOf x) with ⟨e, he⟩
          rw [hleaf_uOf x] at he
          exact ⟨e, by rw [hcid_mid j (by omega) hjL e, he]⟩
        · by_cases hjA : j = h - 2
          · subst hjA; exact ⟨aMatch (vOf x), hcid_A _⟩
          · by_cases hjB : j = h - 1
            · subst hjB; exact ⟨bMatch (vOf x), by rw [hcid_B, hdnB_aM]⟩
            · have hjh : j = h := by omega
              subst hjh
              refine ⟨(yOf x).cast h0h, ?_⟩
              rw [hcid_h]; have hcc : ((yOf x).cast h0h).cast h0h.symm = yOf x := Fin.ext rfl
              rw [hcc, hyInv_left x]
    have hhit_ends : ∀ a' : Fin rA, (chainRanks cid a' 0 ∨ chainRanks cid a' ⟨h, by omega⟩) →
        ∃ x : Fin r0, aMatch (vOf x) = a' := by
      intro a' h0h'; rcases h0h' with ⟨x, hx⟩ | ⟨y, hy⟩
      · rw [hcid_0 x] at hx; exact ⟨x, hx⟩
      · rw [hcid_h y] at hy; exact ⟨yInv (y.cast h0h.symm), hy⟩
    have hhit_A : ∀ a' : Fin rA, chainRanks cid a' ⟨h - 2, by omega⟩ := fun a' => ⟨a', hcid_A a'⟩
    have hL_to_B : ∀ a' : Fin rA, ∀ (j : Nat) (hj1 : 1 ≤ j) (hjL : j ≤ L),
        chainRanks cid a' ⟨j, by omega⟩ → chainRanks cid a' ⟨h - 1, by omega⟩ := by
      intro a' j hj1 hjL ⟨e, he⟩
      rw [hcid_mid j hj1 hjL e] at he
      exact ⟨bMatch (leafOf j hj1 hjL e), by rw [hcid_B, hdnB_aM, he]⟩
    have hL_up : ∀ a' : Fin rA, ∀ (j₁ j₂ : Nat) (h1a : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ L),
        chainRanks cid a' ⟨j₁, by omega⟩ → chainRanks cid a' ⟨j₂, by omega⟩ := by
      intro a' j₁ j₂ h1a h12 h2 ⟨e, he⟩
      rw [hcid_mid j₁ h1a (Nat.le_trans h12 h2) e] at he
      rcases hleaf_mono j₁ j₂ h1a h12 h2 e with ⟨e', he'⟩
      exact ⟨e', by rw [hcid_mid j₂ (Nat.le_trans h1a h12) h2 e', he', he]⟩
    intro w₁ w₂ hcard ⟨j, hj⟩ hj1
    by_cases hfull2 : ∃ x : Fin r0, aMatch (vOf x) = w₂
    · exact hfull_iff w₂ hfull2 ⟨j, hj⟩
    · by_cases hfull1 : ∃ x : Fin r0, aMatch (vOf x) = w₁
      · have hc1 : cardPred (h + 1) (chainRanks cid w₁) = h + 1 := (cardPred_eq_n_iff _).mpr (hfull_iff w₁ hfull1)
        have hnot0 : ¬ chainRanks cid w₂ 0 := fun h0 => hfull2 (hhit_ends w₂ (Or.inl h0))
        have hcompl := cardPred_compl (chainRanks cid w₂)
        have hpos : 0 < cardPred (h + 1) (fun i => ¬ chainRanks cid w₂ i) := (cardPred_pos_iff _).mpr ⟨0, hnot0⟩
        omega
      · have h1_not0 : ¬ chainRanks cid w₁ 0 := fun h0 => hfull1 (hhit_ends w₁ (Or.inl h0))
        have h1_noth : ¬ chainRanks cid w₁ ⟨h, by omega⟩ := fun hh' => hfull1 (hhit_ends w₁ (Or.inr hh'))
        have hj_ge1 : 1 ≤ j := by
          apply Classical.byContradiction; intro h0
          have hj0 : j = 0 := by omega
          subst hj0; exact h1_not0 hj1
        have hj_leB : j ≤ h - 1 := by
          apply Classical.byContradiction; intro hh'
          have hjh : j = h := by omega
          subst j; exact h1_noth hj1
        by_cases hjA : j = h - 2
        · subst hjA; exact hhit_A w₂
        · apply Classical.byContradiction; intro hnj2
          have hsub : ∀ i : Fin (h + 1), chainRanks cid w₂ i → chainRanks cid w₁ i := by
            intro ⟨k, hk⟩ hk2
            have hk_ge1 : 1 ≤ k := by
              apply Classical.byContradiction; intro h0
              have hk0 : k = 0 := by omega
              subst k; exact hfull2 (hhit_ends w₂ (Or.inl hk2))
            have hk_leB : k ≤ h - 1 := by
              apply Classical.byContradiction; intro hh'
              have hkh : k = h := by omega
              subst k; exact hfull2 (hhit_ends w₂ (Or.inr hk2))
            by_cases hkA : k = h - 2
            · subst hkA; exact hhit_A w₁
            · by_cases hkB : k = h - 1
              · subst hkB
                by_cases hjB : j = h - 1
                · subst hjB; exact hj1
                · exact hL_to_B w₁ j hj_ge1 (by omega) hj1
              · have hjL : j ≤ L := by
                  by_cases hjB : j = h - 1
                  · exfalso; subst hjB; exact hnj2 (hL_to_B w₂ k hk_ge1 (by omega) hk2)
                  · omega
                by_cases hkj : k ≤ j
                · exfalso; exact hnj2 (hL_up w₂ k j hk_ge1 hkj hjL hk2)
                · exact hL_up w₁ j k hj_ge1 (by omega) (by omega) hj1
          have hlt := cardPred_lt_of_strict_sub _ _ hsub ⟨j, hj⟩ hj1 hnj2
          omega

/-- Unified core for **Theorem 3(b) and 3(c)** (`h ≥ 4`, `L = h - 3`):
    parameterized by `loA, loB ∈ {0, 1}` with total flow `Q = q * r0` satisfying
    `rL ≤ Q ≤ min rA rB`, `loA = 1 → Q = rA`, `loB = 1 → Q = rB`!
    Returns `F` and extracted disjoint `r0` chains + matching pairs `(a, b) ∈ L_{h-2} × L_{h-1}`! -/
private theorem thm_higher_bc_core {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hh : 4 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (hr01 : r 0 < r ⟨1, by omega⟩)
    (hdvd : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hj2 : j < h - 3), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩)
    (q : Nat) (loA loB : Nat) (hloA : loA ≤ 1) (hloB : loB ≤ 1)
    (hQ_lo : r ⟨h - 3, by omega⟩ ≤ q * r 0)
    (hQ_leA : q * r 0 ≤ r ⟨h - 2, by omega⟩) (hQ_leB : q * r 0 ≤ r ⟨h - 1, by omega⟩)
    (hloA_eq : loA = 1 → q * r 0 = r ⟨h - 2, by omega⟩)
    (hloB_eq : loB = 1 → q * r 0 = r ⟨h - 1, by omega⟩)
    (hone : loA = 1 ∨ loB = 1) :
    HasNesting P := by
  let L := h - 3
  have hL1 : 1 ≤ L := by omega
  have hLh : L < h := by omega
  let r0 := r 0
  let r1 := r ⟨1, by omega⟩
  let rL := r ⟨L, by omega⟩
  let rA := r ⟨h - 2, by omega⟩
  let rB := r ⟨h - 1, by omega⟩
  have hr0 : 0 < r0 := P.pos 0
  have hr1 : 0 < r1 := P.pos ⟨1, by omega⟩
  have hrL : 0 < rL := P.pos ⟨L, by omega⟩
  have hrA : 0 < rA := P.pos ⟨h - 2, by omega⟩
  have hrB : 0 < rB := P.pos ⟨h - 1, by omega⟩
  have hq_pos : 0 < q := by
    apply Classical.byContradiction; intro h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.zero_mul] at hQ_lo; dsimp [rL, L] at hrL; omega
  rcases build_divForest P hNMP L hL1 hLh hdvd with ⟨FT⟩
  let leafRoot : Fin rL → Fin r1 := fun v => FT.anc 1 (Nat.le_refl 1) hL1 v
  have hroot_card : ∀ u : Fin r1, cardPred rL (fun v => leafRoot v = u) = rL / r1 :=
    fun u => FT.root_card hL1 u
  have hdvd_1L : r1 ∣ rL := by
    have hch : ∀ m (hm1 : 1 ≤ m) (hmL : m ≤ L), r1 ∣ r ⟨m, by omega⟩ := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m' ihm =>
        intro hm1 hmL
        by_cases hm0 : m' = 0
        · subst hm0; exact Nat.dvd_refl _
        · exact Nat.dvd_trans (ihm (by omega) (by omega)) (hdvd m' (by omega) (by omega))
    exact hch L hL1 (Nat.le_refl L)
  rcases hdvd_1L with ⟨cL, hcL⟩
  have hcL_eq : rL / r1 = cL := by rw [hcL, Nat.mul_div_cancel_left cL hr1]
  have hcL_pos : 1 ≤ cL := by
    cases cL with | zero => rw [Nat.mul_zero] at hcL; omega | succ _ => omega
  -- Uniform NMP flows on the 4 edge layers `(0,1)`, `(L,h-2)`, `(h-2,h-1)`, `(h-1,h)`
  let E01 : BipGraph r0 r1 := P.layer 0 ⟨1, by omega⟩
  let ELA : BipGraph rL rA := P.layer ⟨L, by omega⟩ ⟨h - 2, by omega⟩
  let EAB : BipGraph rA rB := P.layer ⟨h - 2, by omega⟩ ⟨h - 1, by omega⟩
  let EBh : BipGraph rB r0 := fun b y => P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩ b (y.cast h0h)
  have hNMP_Bh : BipHasNMP EBh := by
    intro S
    have hn := hNMP.layer_nmp (i := ⟨h - 1, by omega⟩) (j := ⟨h, by omega⟩) (by dsimp [Fin.lt_def]; omega) S
    have heq_nb : cardPred r0 (bipNbhd EBh S) = cardPred (r ⟨h, by omega⟩) (bipNbhd (P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩) S) := by
      have hbi := sumFin_bijection (fun y : Fin r0 => y.cast h0h) (fun y : Fin (r ⟨h, by omega⟩) => y.cast h0h.symm)
        (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
        (fun y => if bipNbhd (P.layer ⟨h - 1, by omega⟩ ⟨h, by omega⟩) S y then 1 else 0)
      refine Eq.trans ?_ hbi
      unfold cardPred; apply sumFin_congr; intro y; rfl
    rw [← heq_nb] at hn; rw [← h0h] at hn; exact hn
  rcases uniform_nmp_flow hr0 hr1 E01 (hNMP.layer_nmp (i := 0) (j := ⟨1, by omega⟩) (by dsimp [Fin.lt_def]; omega)) with
    ⟨w01, hw01_supp, hw01_row, hw01_col⟩
  rcases uniform_nmp_flow hrL hrA ELA (hNMP.layer_nmp (i := ⟨L, by omega⟩) (j := ⟨h - 2, by omega⟩) (by dsimp [Fin.lt_def]; omega)) with
    ⟨wLA, hwLA_supp, hwLA_row, hwLA_col⟩
  rcases uniform_nmp_flow hrA hrB EAB (hNMP.layer_nmp (i := ⟨h - 2, by omega⟩) (j := ⟨h - 1, by omega⟩) (by dsimp [Fin.lt_def]; omega)) with
    ⟨wAB, hwAB_supp, hwAB_row, hwAB_col⟩
  rcases uniform_nmp_flow hrB hr0 EBh hNMP_Bh with ⟨wBh, hwBh_supp, hwBh_row, hwBh_col⟩
  -- Build network `N_q^{(bc)}` with `M = rL * rA * rB`
  let D1 := (q * r0 + r1 - 1) / r1
  let DL := (q * r0 + rL - 1) / rL
  have hD1_le_q : D1 ≤ q := GriggsBalancedFlow.stageB_thm1_D_le_q r0 r1 q hr01
  have hD1_mul : q * r0 ≤ D1 * r1 := nat_ceil_mul_ge (q * r0) r1 hr1
  have hDL_mul : q * r0 ≤ DL * rL := nat_ceil_mul_ge (q * r0) rL hrL
  let M := rL * rA * rB
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hrL hrA) hrB
  let loN : HbcNode r0 r1 rL rA rB → HbcNode r0 r1 rL rA rB → Nat
    | .s, .v0 _ => q
    | .v1i u, .v1o u' => if u = u' then cL else 0
    | .v1o u, .vLi v => if leafRoot v = u then 1 else 0
    | .vLi v, .vLo v' => if v = v' then 1 else 0
    | .vAi a, .vAo a' => if a = a' then loA else 0
    | .vBi b, .vBo b' => if b = b' then loB else 0
    | .vh _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let hiN : HbcNode r0 r1 rL rA rB → HbcNode r0 r1 rL rA rB → Nat
    | .s, .v0 _ => q
    | .v0 x, .v1i u => if E01 x u then D1 else 0
    | .v1i u, .v1o u' => if u = u' then D1 else 0
    | .v1o u, .vLi v => if leafRoot v = u then DL else 0
    | .vLi v, .vLo v' => if v = v' then DL else 0
    | .vLo v, .vAi a => if ELA v a then 1 else 0
    | .vAi a, .vAo a' => if a = a' then 1 else 0
    | .vAo a, .vBi b => if EAB a b then 1 else 0
    | .vBi b, .vBo b' => if b = b' then 1 else 0
    | .vBo b, .vh y => if EBh b y then 1 else 0
    | .vh _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let fN : HbcNode r0 r1 rL rA rB → HbcNode r0 r1 rL rA rB → Nat
    | .s, .v0 _ => M * q
    | .v0 x, .v1i u => q * cL * rA * rB * w01 x u
    | .v1i u, .v1o u' => if u = u' then q * r0 * cL * rA * rB else 0
    | .v1o u, .vLi v => if leafRoot v = u then q * r0 * rA * rB else 0
    | .vLi v, .vLo v' => if v = v' then q * r0 * rA * rB else 0
    | .vLo v, .vAi a => q * r0 * rB * wLA v a
    | .vAi a, .vAo a' => if a = a' then q * r0 * rL * rB else 0
    | .vAo a, .vBi b => q * r0 * rL * wAB a b
    | .vBi b, .vBo b' => if b = b' then q * r0 * rL * rA else 0
    | .vBo b, .vh y => q * rL * rA * wBh b y
    | .vh _, .t => M * q
    | .t, .s => M * (q * r0)
    | _, _ => 0
  let lo : Fin (hbcSize r0 r1 rL rA rB) → Fin (hbcSize r0 r1 rL rA rB) → Nat := fun a b => loN (hbcDec a) (hbcDec b)
  let hi : Fin (hbcSize r0 r1 rL rA rB) → Fin (hbcSize r0 r1 rL rA rB) → Nat := fun a b => hiN (hbcDec a) (hbcDec b)
  let f : Fin (hbcSize r0 r1 rL rA rB) → Fin (hbcSize r0 r1 rL rA rB) → Nat := fun a b => fN (hbcDec a) (hbcDec b)
  have hlo : ∀ a b, M * lo a b ≤ f a b := by
    intro a b; dsimp [lo, f]
    cases hbcDec a <;> cases hbcDec b <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · have h1 : rL * cL * rA * rB ≤ (q * r0) * cL * rA * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA (Nat.mul_le_mul_right cL hQ_lo))
        dsimp [M]
        have h2 : rL * rA * rB * cL = rL * cL * rA * rB := by
          rw [Nat.mul_assoc rL rA rB, Nat.mul_assoc rL (rA * rB) cL, Nat.mul_comm (rA * rB) cL,
              ← Nat.mul_assoc rL cL (rA * rB), ← Nat.mul_assoc (rL * cL) rA rB]
        omega
      · exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]
        exact Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA hQ_lo)
      · exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]
        exact Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA hQ_lo)
      · exact Nat.le_refl 0
    · split
      · by_cases hA0 : loA = 0
        · rw [hA0, Nat.mul_zero]; exact Nat.zero_le _
        · have hA1 : loA = 1 := by omega
          rw [hA1, Nat.mul_one, hloA_eq hA1]; dsimp [M]
          rw [Nat.mul_comm rA rL]; exact Nat.le_refl _
      · exact Nat.le_refl 0
    · split
      · by_cases hB0 : loB = 0
        · rw [hB0, Nat.mul_zero]; exact Nat.zero_le _
        · have hB1 : loB = 1 := by omega
          rw [hB1, Nat.mul_one, hloB_eq hB1]; dsimp [M]
          rw [Nat.mul_assoc rB rL rA, Nat.mul_comm rB (rL * rA)]; exact Nat.le_refl _
      · exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hhi : ∀ a b, f a b ≤ M * hi a b := by
    intro a b; dsimp [hi, f]
    cases hbcDec a <;> cases hbcDec b <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · rename_i x u
      by_cases he : E01 x u
      · simp only [he, ite_true]
        have hwle : w01 x u ≤ r0 := by
          have := sumFin_single_le (fun x' => w01 x' u) x; rw [hw01_col u] at this; exact this
        have h1 : q * cL * rA * rB * w01 x u ≤ q * cL * rA * rB * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * cL * rA * rB * r0 = (q * r0) * cL * rA * rB := by
          have : q * cL * rA * rB * r0 = q * r0 * (cL * rA * rB) := by
            rw [Nat.mul_assoc q cL rA, Nat.mul_assoc q (cL * rA) rB, Nat.mul_assoc q (cL * rA * rB) r0,
                Nat.mul_comm (cL * rA * rB) r0, ← Nat.mul_assoc q r0]
          rw [this, ← Nat.mul_assoc (q * r0) (cL * rA) rB, ← Nat.mul_assoc (q * r0) cL rA]
        have h3 : (q * r0) * cL * rA * rB ≤ (D1 * r1) * cL * rA * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA (Nat.mul_le_mul_right cL hD1_mul))
        have h4 : (D1 * r1) * cL * rA * rB = M * D1 := by
          dsimp [M]
          rw [Nat.mul_assoc D1 r1 cL, ← hcL, Nat.mul_assoc D1 rL rA, Nat.mul_assoc D1 (rL * rA) rB,
              Nat.mul_comm D1 (rL * rA * rB)]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w01 x u = 0 := Classical.byContradiction (fun hnz => he (hw01_supp x u (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * cL * rA * rB ≤ (D1 * r1) * cL * rA * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA (Nat.mul_le_mul_right cL hD1_mul))
        have h2 : (D1 * r1) * cL * rA * rB = M * D1 := by
          dsimp [M]
          rw [Nat.mul_assoc D1 r1 cL, ← hcL, Nat.mul_assoc D1 rL rA, Nat.mul_assoc D1 (rL * rA) rB,
              Nat.mul_comm D1 (rL * rA * rB)]
        omega
      · exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * rA * rB ≤ (DL * rL) * rA * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA hDL_mul)
        have h2 : (DL * rL) * rA * rB = M * DL := by
          dsimp [M]; rw [Nat.mul_assoc DL rL rA, Nat.mul_assoc DL (rL * rA) rB, Nat.mul_comm DL (rL * rA * rB)]
        omega
      · exact Nat.le_refl 0
    · split
      · have h1 : (q * r0) * rA * rB ≤ (DL * rL) * rA * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rA hDL_mul)
        have h2 : (DL * rL) * rA * rB = M * DL := by
          dsimp [M]; rw [Nat.mul_assoc DL rL rA, Nat.mul_assoc DL (rL * rA) rB, Nat.mul_comm DL (rL * rA * rB)]
        omega
      · exact Nat.le_refl 0
    · rename_i v a'
      by_cases he : ELA v a'
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : wLA v a' ≤ rL := by
          have := sumFin_single_le (fun v' => wLA v' a') v; rw [hwLA_col a'] at this; exact this
        have h1 : q * r0 * rB * wLA v a' ≤ rA * rB * rL :=
          Nat.mul_le_mul (Nat.mul_le_mul_right rB hQ_leA) hwle
        dsimp [M]
        have h2 : rA * rB * rL = rL * rA * rB := by
          rw [Nat.mul_comm (rA * rB) rL, ← Nat.mul_assoc]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : wLA v a' = 0 := Classical.byContradiction (fun hnz => he (hwLA_supp v a' (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]
        have h1 : (q * r0) * rL * rB ≤ rA * rL * rB :=
          Nat.mul_le_mul_right rB (Nat.mul_le_mul_right rL hQ_leA)
        rw [Nat.mul_comm rA rL] at h1; exact h1
      · exact Nat.le_refl 0
    · rename_i a' b'
      by_cases he : EAB a' b'
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : wAB a' b' ≤ rA := by
          have := sumFin_single_le (fun a'' => wAB a'' b') a'; rw [hwAB_col b'] at this; exact this
        have h1 : q * r0 * rL * wAB a' b' ≤ rB * rL * rA :=
          Nat.mul_le_mul (Nat.mul_le_mul_right rL hQ_leB) hwle
        dsimp [M]
        have h2 : rB * rL * rA = rL * rA * rB := by
          rw [Nat.mul_assoc rB rL rA, Nat.mul_comm rB (rL * rA)]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : wAB a' b' = 0 := Classical.byContradiction (fun hnz => he (hwAB_supp a' b' (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]
        have h1 : (q * r0) * rL * rA ≤ rB * rL * rA :=
          Nat.mul_le_mul_right rA (Nat.mul_le_mul_right rL hQ_leB)
        rw [Nat.mul_assoc rB rL rA, Nat.mul_comm rB (rL * rA)] at h1; exact h1
      · exact Nat.le_refl 0
    · rename_i b' y
      by_cases he : EBh b' y
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : wBh b' y ≤ r0 := by
          have := sumFin_single_le (fun y' => wBh b' y') y; rw [hwBh_row b'] at this; exact this
        have h1 : q * rL * rA * wBh b' y ≤ q * rL * rA * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * rL * rA * r0 = (q * r0) * rL * rA := by
          rw [Nat.mul_assoc q rL rA, Nat.mul_assoc q (rL * rA) r0, Nat.mul_comm (rL * rA) r0,
              ← Nat.mul_assoc q r0 (rL * rA), ← Nat.mul_assoc (q * r0) rL rA]
        have h3 : (q * r0) * rL * rA ≤ rB * rL * rA :=
          Nat.mul_le_mul_right rA (Nat.mul_le_mul_right rL hQ_leB)
        dsimp [M]
        have h4 : rB * rL * rA = rL * rA * rB := by
          rw [Nat.mul_assoc rB rL rA, Nat.mul_comm rB (rL * rA)]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : wBh b' y = 0 := Classical.byContradiction (fun hnz => he (hwBh_supp b' y (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hcons : ∀ p : Fin (hbcSize r0 r1 rL rA rB), sumFin (fun b => f p b) = sumFin (fun b => f b p) := by
    intro p
    cases hp : hbcDec p with
    | s =>
      have hout : sumFin (fun b => f p b) = r0 * (M * q) := by
        rw [hbcSum_layer _ HbcNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; exact sumFin_const r0 (M * q)
      have hin : sumFin (fun b => f b p) = M * (q * r0) := by
        rw [hbcSum_single _ .t (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | t =>
      have hout : sumFin (fun b => f p b) = M * (q * r0) := by
        rw [hbcSum_single _ .s (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]
      have hin : sumFin (fun b => f b p) = r0 * (M * q) := by
        rw [hbcSum_layer _ HbcNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; exact sumFin_const r0 (M * q)
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | v0 x =>
      have hout : sumFin (fun b => f p b) = q * cL * rA * rB * r1 := by
        rw [hbcSum_layer _ HbcNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hw01_row x]
      have hin : sumFin (fun b => f b p) = M * q := by
        rw [hbcSum_single _ .s (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]
      rw [hout, hin]; dsimp [M]
      calc q * cL * rA * rB * r1 = q * (cL * r1) * rA * rB := by
            rw [Nat.mul_assoc q cL rA, Nat.mul_assoc q (cL * rA) rB, Nat.mul_assoc q (cL * rA * rB) r1,
                Nat.mul_assoc cL rA rB, Nat.mul_assoc cL (rA * rB) r1, Nat.mul_comm (rA * rB) r1,
                ← Nat.mul_assoc cL r1 (rA * rB), ← Nat.mul_assoc q (cL * r1) (rA * rB),
                ← Nat.mul_assoc (q * (cL * r1)) rA rB]
        _ = q * rL * rA * rB := by rw [Nat.mul_comm cL r1, ← hcL]
        _ = rL * rA * rB * q := by
            rw [Nat.mul_assoc q rL rA, Nat.mul_assoc q (rL * rA) rB, Nat.mul_comm q (rL * rA * rB)]
    | v1i u =>
      have hout : sumFin (fun b => f p b) = q * r0 * cL * rA * rB := by
        rw [hbcSum_single _ (.v1o u) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b p) = q * cL * rA * rB * r0 := by
        rw [hbcSum_layer _ HbcNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hw01_col u]
      rw [hout, hin]
      rw [Nat.mul_assoc q cL rA, Nat.mul_assoc q (cL * rA) rB, Nat.mul_assoc q (cL * rA * rB) r0,
          Nat.mul_comm (cL * rA * rB) r0, ← Nat.mul_assoc q r0 (cL * rA * rB),
          ← Nat.mul_assoc (q * r0) (cL * rA) rB, ← Nat.mul_assoc (q * r0) cL rA]
    | v1o u =>
      have hout : sumFin (fun b => f p b) = cL * (q * r0 * rA * rB) := by
        rw [hbcSum_layer _ HbcNode.vLi (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]
        have h1 : sumFin (fun v : Fin rL => if leafRoot v = u then q * r0 * rA * rB else 0) =
            (q * r0 * rA * rB) * cardPred rL (fun v => leafRoot v = u) := by
          unfold cardPred; rw [← sumFin_mul_left]; apply sumFin_congr; intro v; split <;> simp
        rw [h1, hroot_card u, hcL_eq, Nat.mul_comm]
      have hin : sumFin (fun b => f b p) = q * r0 * cL * rA * rB := by
        rw [hbcSum_single _ (.v1i u) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      rw [hout, hin]
      rw [← Nat.mul_assoc cL (q * r0 * rA) rB, ← Nat.mul_assoc cL (q * r0) rA, Nat.mul_comm cL (q * r0)]
    | vLi v =>
      have hout : sumFin (fun b => f p b) = q * r0 * rA * rB := by
        rw [hbcSum_single _ (.vLo v) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b p) = q * r0 * rA * rB := by
        rw [hbcSum_single _ (.v1o (leafRoot v)) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i u; dsimp [fN]; have hne : leafRoot v ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      rw [hout, hin]
    | vLo v =>
      have hout : sumFin (fun b => f p b) = q * r0 * rB * rA := by
        rw [hbcSum_layer _ HbcNode.vAi (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i a'; exact (hb a' hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwLA_row v]
      have hin : sumFin (fun b => f b p) = q * r0 * rA * rB := by
        rw [hbcSum_single _ (.vLi v) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      rw [hout, hin, Nat.mul_assoc (q * r0) rB rA, Nat.mul_comm rB rA, ← Nat.mul_assoc]
    | vAi a' =>
      have hout : sumFin (fun b => f p b) = q * r0 * rL * rB := by
        rw [hbcSum_single _ (.vAo a') (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i a''; dsimp [fN]; have hne : a' ≠ a'' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b p) = q * r0 * rB * rL := by
        rw [hbcSum_layer _ HbcNode.vLo (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwLA_col a']
      rw [hout, hin, Nat.mul_assoc (q * r0) rL rB, Nat.mul_comm rL rB, ← Nat.mul_assoc]
    | vAo a' =>
      have hout : sumFin (fun b => f p b) = q * r0 * rL * rB := by
        rw [hbcSum_layer _ HbcNode.vBi (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i b'; exact (hb b' hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwAB_row a']
      have hin : sumFin (fun b => f b p) = q * r0 * rL * rB := by
        rw [hbcSum_single _ (.vAi a') (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i a''; dsimp [fN]; have hne : a'' ≠ a' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      rw [hout, hin]
    | vBi b' =>
      have hout : sumFin (fun b => f p b) = q * r0 * rL * rA := by
        rw [hbcSum_single _ (.vBo b') (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i b''; dsimp [fN]; have hne : b' ≠ b'' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b p) = q * r0 * rL * rA := by
        rw [hbcSum_layer _ HbcNode.vAo (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i a'; exact (hb a' hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwAB_col b']
      rw [hout, hin]
    | vBo b' =>
      have hout : sumFin (fun b => f p b) = q * rL * rA * r0 := by
        rw [hbcSum_layer _ HbcNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwBh_row b']
      have hin : sumFin (fun b => f b p) = q * r0 * rL * rA := by
        rw [hbcSum_single _ (.vBi b') (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i b''; dsimp [fN]; have hne : b'' ≠ b' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, hp, hbcDec_enc, fN, ite_true]
      rw [hout, hin]
      rw [Nat.mul_assoc q rL rA, Nat.mul_assoc q (rL * rA) r0, Nat.mul_comm (rL * rA) r0,
          ← Nat.mul_assoc q r0 (rL * rA), ← Nat.mul_assoc (q * r0) rL rA]
    | vh y =>
      have hout : sumFin (fun b => f p b) = M * q := by
        rw [hbcSum_single _ .t (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]
      have hin : sumFin (fun b => f b p) = q * rL * rA * rB := by
        rw [hbcSum_layer _ HbcNode.vBo (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [hp]; cases hdb : hbcDec b <;> try rfl
          rename_i b'; exact (hb b' hdb).elim)]
        simp only [f, hp, hbcDec_enc, fN]; rw [sumFin_mul_left, hwBh_col y]
      rw [hout, hin]; dsimp [M]
      rw [Nat.mul_comm (rL * rA * rB) q, ← Nat.mul_assoc q (rL * rA) rB, ← Nat.mul_assoc q rL rA]
  -- Apply Hoffman integrality
  rcases hoffman_circulation hM (by unfold hbcSize; omega) ⟨f, hlo, hhi, hcons⟩ with ⟨ic⟩
  let F : HbcNode r0 r1 rL rA rB → HbcNode r0 r1 rL rA rB → Nat := fun a b => ic.F (hbcEnc a) (hbcEnc b)
  have hF_zero : ∀ a b, hiN (hbcDec a) (hbcDec b) = 0 → ic.F a b = 0 := fun a b h => by
    have := ic.hi a b; dsimp [hi] at this; omega
  have hF_s0 : ∀ x, F .s (.v0 x) = q := fun x => by
    have h1 := ic.lo (hbcEnc .s) (hbcEnc (.v0 x)); have h2 := ic.hi (hbcEnc .s) (hbcEnc (.v0 x))
    simp only [lo, hi, hbcDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_ht : ∀ y, F (.vh y) .t = q := fun y => by
    have h1 := ic.lo (hbcEnc (.vh y)) (hbcEnc .t); have h2 := ic.hi (hbcEnc (.vh y)) (hbcEnc .t)
    simp only [lo, hi, hbcDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_01_supp : ∀ x u, 0 < F (.v0 x) (.v1i u) → E01 x u := fun x u hp => by
    have h2 := ic.hi (hbcEnc (.v0 x)) (hbcEnc (.v1i u))
    simp only [hi, hbcDec_enc, hiN] at h2
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; dsimp [F] at hp; omega
  have hF_1io_le : ∀ u, F (.v1i u) (.v1o u) ≤ D1 := fun u => by
    have h2 := ic.hi (hbcEnc (.v1i u)) (hbcEnc (.v1o u))
    simp only [hi, hbcDec_enc, hiN, ite_true] at h2; exact h2
  have hF_Lio_ge : ∀ v, 1 ≤ F (.vLi v) (.vLo v) := fun v => by
    have h1 := ic.lo (hbcEnc (.vLi v)) (hbcEnc (.vLo v))
    simp only [lo, hbcDec_enc, loN, ite_true] at h1; exact h1
  have hF_LA : ∀ v a', F (.vLo v) (.vAi a') ≤ 1 ∧ (0 < F (.vLo v) (.vAi a') → ELA v a') := fun v a' => by
    have h2 := ic.hi (hbcEnc (.vLo v)) (hbcEnc (.vAi a'))
    simp only [hi, hbcDec_enc, hiN] at h2
    by_cases he : ELA v a'
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  have hF_Aio : ∀ a', loA ≤ F (.vAi a') (.vAo a') ∧ F (.vAi a') (.vAo a') ≤ 1 := fun a' => by
    have h1 := ic.lo (hbcEnc (.vAi a')) (hbcEnc (.vAo a')); have h2 := ic.hi (hbcEnc (.vAi a')) (hbcEnc (.vAo a'))
    simp only [lo, hi, hbcDec_enc, loN, hiN, ite_true] at h1 h2; exact ⟨h1, h2⟩
  have hF_AB : ∀ a' b', F (.vAo a') (.vBi b') ≤ 1 ∧ (0 < F (.vAo a') (.vBi b') → EAB a' b') := fun a' b' => by
    have h2 := ic.hi (hbcEnc (.vAo a')) (hbcEnc (.vBi b'))
    simp only [hi, hbcDec_enc, hiN] at h2
    by_cases he : EAB a' b'
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  have hF_Bio : ∀ b', loB ≤ F (.vBi b') (.vBo b') ∧ F (.vBi b') (.vBo b') ≤ 1 := fun b' => by
    have h1 := ic.lo (hbcEnc (.vBi b')) (hbcEnc (.vBo b')); have h2 := ic.hi (hbcEnc (.vBi b')) (hbcEnc (.vBo b'))
    simp only [lo, hi, hbcDec_enc, loN, hiN, ite_true] at h1 h2; exact ⟨h1, h2⟩
  have hF_Bh : ∀ b' y, F (.vBo b') (.vh y) ≤ 1 ∧ (0 < F (.vBo b') (.vh y) → EBh b' y) := fun b' y => by
    have h2 := ic.hi (hbcEnc (.vBo b')) (hbcEnc (.vh y))
    simp only [hi, hbcDec_enc, hiN] at h2
    by_cases he : EBh b' y
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  -- Conservation equations
  have hcons_v0 : ∀ x, sumFin (fun u => F (.v0 x) (.v1i u)) = q := fun x => by
    have hc := ic.cons (hbcEnc (.v0 x))
    rw [hbcSum_layer _ HbcNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [hbcSum_single _ .s (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have := hF_s0 x; dsimp [F] at this ⊢; omega
  have hcons_v1i : ∀ u, F (.v1i u) (.v1o u) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    have hc := ic.cons (hbcEnc (.v1i u))
    rw [hbcSum_single _ (.v1o u) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hbcSum_layer _ HbcNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    exact hc
  have hcons_v1o : ∀ u, sumFin (fun v => F (.v1o u) (.vLi v)) = F (.v1i u) (.v1o u) := fun u => by
    have hc := ic.cons (hbcEnc (.v1o u))
    rw [hbcSum_layer _ HbcNode.vLi (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    rw [hbcSum_single _ (.v1i u) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vLi : ∀ v, F (.vLi v) (.vLo v) = F (.v1o (leafRoot v)) (.vLi v) := fun v => by
    have hc := ic.cons (hbcEnc (.vLi v))
    rw [hbcSum_single _ (.vLo v) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hbcSum_single _ (.v1o (leafRoot v)) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i u; dsimp [hiN]; have hne : leafRoot v ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vLo : ∀ v, sumFin (fun a' => F (.vLo v) (.vAi a')) = F (.vLi v) (.vLo v) := fun v => by
    have hc := ic.cons (hbcEnc (.vLo v))
    rw [hbcSum_layer _ HbcNode.vAi (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i a'; exact (hb a' hdb).elim))] at hc
    rw [hbcSum_single _ (.vLi v) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vAi : ∀ a', F (.vAi a') (.vAo a') = sumFin (fun v => F (.vLo v) (.vAi a')) := fun a' => by
    have hc := ic.cons (hbcEnc (.vAi a'))
    rw [hbcSum_single _ (.vAo a') (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i a''; dsimp [hiN]; have hne : a' ≠ a'' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hbcSum_layer _ HbcNode.vLo (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    exact hc
  have hcons_vAo : ∀ a', sumFin (fun b' => F (.vAo a') (.vBi b')) = F (.vAi a') (.vAo a') := fun a' => by
    have hc := ic.cons (hbcEnc (.vAo a'))
    rw [hbcSum_layer _ HbcNode.vBi (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i b'; exact (hb b' hdb).elim))] at hc
    rw [hbcSum_single _ (.vAi a') (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i a''; dsimp [hiN]; have hne : a'' ≠ a' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vBi : ∀ b', F (.vBi b') (.vBo b') = sumFin (fun a' => F (.vAo a') (.vBi b')) := fun b' => by
    have hc := ic.cons (hbcEnc (.vBi b'))
    rw [hbcSum_single _ (.vBo b') (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i b''; dsimp [hiN]; have hne : b' ≠ b'' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hbcSum_layer _ HbcNode.vAo (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i a'; exact (hb a' hdb).elim))] at hc
    exact hc
  have hcons_vBo : ∀ b', sumFin (fun y => F (.vBo b') (.vh y)) = F (.vBi b') (.vBo b') := fun b' => by
    have hc := ic.cons (hbcEnc (.vBo b'))
    rw [hbcSum_layer _ HbcNode.vh (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [hbcSum_single _ (.vBi b') (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i b''; dsimp [hiN]; have hne : b'' ≠ b' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_vh : ∀ y, sumFin (fun b' => F (.vBo b') (.vh y)) = q := fun y => by
    have hc := ic.cons (hbcEnc (.vh y))
    rw [hbcSum_single _ .t (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [hbcSum_layer _ HbcNode.vBo (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [hbcDec_enc]; cases hdb : hbcDec b <;> try rfl
      rename_i b'; exact (hb b' hdb).elim))] at hc
    have := hF_ht y; dsimp [F] at this ⊢; omega
  -- Active pairs `(a', b')` with `F (.vAo a') (.vBi b') = 1` form a partial bijection between `L_{h-2}` and `L_{h-1}`!
  let isPair : Fin rA → Fin rB → Prop := fun a' b' => F (.vAo a') (.vBi b') = 1
  have hpair_injA : ∀ a₁ a₂ b', isPair a₁ b' → isPair a₂ b' → a₁ = a₂ := by
    intro a₁ a₂ b' h1 h2
    have hsum_le : sumFin (fun a' => F (.vAo a') (.vBi b')) ≤ 1 := by rw [← hcons_vBi b']; exact (hF_Bio b').2
    apply Classical.byContradiction; intro hne
    have hu := sumFin_update (fun a' => F (.vAo a') (.vBi b')) a₁ 0
    have hge := sumFin_single_le (fun a' => if a' = a₁ then 0 else F (.vAo a') (.vBi b')) a₂
    have hne2 : a₂ ≠ a₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at hge
    dsimp [isPair] at h1 h2; omega
  have hpair_injB : ∀ a' b₁ b₂, isPair a' b₁ → isPair a' b₂ → b₁ = b₂ := by
    intro a' b₁ b₂ h1 h2
    have hsum_le : sumFin (fun b' => F (.vAo a') (.vBi b')) ≤ 1 := by rw [hcons_vAo a']; exact (hF_Aio a').2
    apply Classical.byContradiction; intro hne
    have hu := sumFin_update (fun b' => F (.vAo a') (.vBi b')) b₁ 0
    have hge := sumFin_single_le (fun b' => if b' = b₁ then 0 else F (.vAo a') (.vBi b')) b₂
    have hne2 : b₂ ≠ b₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at hge
    dsimp [isPair] at h1 h2; omega
  -- Stars `inStar v a' := F (.vLo v) (.vAi a') = 1`
  let inStar : Fin rL → Fin rA → Prop := fun v a' => F (.vLo v) (.vAi a') = 1
  have hstar_disj : ∀ v₁ v₂ a', inStar v₁ a' → inStar v₂ a' → v₁ = v₂ := by
    intro v₁ v₂ a' h1 h2
    have hsum_le : sumFin (fun v => F (.vLo v) (.vAi a')) ≤ 1 := by rw [← hcons_vAi a']; exact (hF_Aio a').2
    apply Classical.byContradiction; intro hne
    have hu := sumFin_update (fun v => F (.vLo v) (.vAi a')) v₁ 0
    have hge := sumFin_single_le (fun v => if v = v₁ then 0 else F (.vLo v) (.vAi a')) v₂
    have hne2 : v₂ ≠ v₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at hge
    dsimp [inStar] at h1 h2; omega
  have hstar_nonempty : ∀ v : Fin rL, ∃ a' : Fin rA, inStar v a' := fun v => by
    have hpos : 0 < sumFin (fun a' => F (.vLo v) (.vAi a')) := by
      have := hcons_vLo v; have := hF_Lio_ge v; omega
    rcases (sumFin_pos_iff _).mp hpos with ⟨a', ha'⟩
    have := (hF_LA v a').1; exact ⟨a', by dsimp [inStar]; omega⟩
  have hstar_unique_b : ∀ v a', inStar v a' → ∃ b' : Fin rB, isPair a' b' ∧ ∀ b'', b'' ≠ b' → F (.vAo a') (.vBi b'') = 0 :=
    fun v a' hva => by
      have hai : F (.vAi a') (.vAo a') = 1 := by
        have h1 := sumFin_single_le (fun v' => F (.vLo v') (.vAi a')) v
        have h2 := hcons_vAi a'; have h3 := (hF_Aio a').2; dsimp [inStar] at hva; omega
      exact exists_unique_of_sumFin_eq_one _ (by rw [hcons_vAo a', hai])
  have hpair_unique_y : ∀ a' b', isPair a' b' → ∃ y : Fin r0, F (.vBo b') (.vh y) = 1 ∧ ∀ y', y' ≠ y → F (.vBo b') (.vh y') = 0 :=
    fun a' b' hab => by
      have hbi : F (.vBi b') (.vBo b') = 1 := by
        have h1 := sumFin_single_le (fun a'' => F (.vAo a'') (.vBi b')) a'
        have h2 := hcons_vBi b'; have h3 := (hF_Bio b').2; dsimp [isPair] at hab; omega
      exact exists_unique_of_sumFin_eq_one _ (by rw [hcons_vBo b', hbi])
  -- Define `mUY u y = ∑_{v : leafRoot v = u} ∑_{a' ∈ S_v} ∑_{b' : isPair a' b'} F (.vBo b') (.vh y)`
  let mAY : Fin rA → Fin r0 → Nat := fun a' y => sumFin (fun b' => if isPair a' b' then F (.vBo b') (.vh y) else 0)
  have hmAY_row : ∀ a', sumFin (fun y => mAY a' y) = F (.vAi a') (.vAo a') := fun a' => by
    dsimp [mAY]; rw [sumFin_swap, ← hcons_vAo a']
    apply sumFin_congr; intro b'
    by_cases hp : isPair a' b'
    · simp only [hp, ite_true]
      rcases hpair_unique_y a' b' hp with ⟨y, hy1, hy0⟩
      rw [sumFin_eq_single _ y hy0, hy1]; exact hp.symm
    · simp only [hp, ite_false]
      have h0 : F (.vAo a') (.vBi b') = 0 := by have := (hF_AB a' b').1; dsimp [isPair] at hp; omega
      rw [h0]; exact sumFin_zero r0
  have hmAY_col : ∀ y, sumFin (fun a' => mAY a' y) = q := fun y => by
    dsimp [mAY]; rw [sumFin_swap, ← hcons_vh y]
    apply sumFin_congr; intro b'
    by_cases hp : ∃ a', isPair a' b'
    · rcases hp with ⟨a₀, ha₀⟩
      rw [sumFin_eq_single _ a₀ (fun a' ha' => by
        have hna : ¬ isPair a' b' := fun h => ha' (hpair_injA a' a₀ b' h ha₀); simp only [hna, ite_false])]
      simp only [ha₀, ite_true]
    · rw [(sumFin_eq_zero_iff _).mpr (fun a' => by
        have hna : ¬ isPair a' b' := fun h => hp ⟨a', h⟩; simp only [hna, ite_false])]
      have hsumAB : sumFin (fun a' => F (.vAo a') (.vBi b')) = 0 :=
        (sumFin_eq_zero_iff _).mpr (fun a' => by
          have := (hF_AB a' b').1; have : F (.vAo a') (.vBi b') ≠ 1 := fun h => hp ⟨a', h⟩; omega)
      have hbi : F (.vBi b') (.vBo b') = 0 := by rw [hcons_vBi b', hsumAB]
      have hbo : sumFin (fun y' => F (.vBo b') (.vh y')) = 0 := by rw [hcons_vBo b', hbi]
      exact ((sumFin_eq_zero_iff _).mp hbo y).symm
  let mVY : Fin rL → Fin r0 → Nat := fun v y => sumFin (fun a' => if inStar v a' then mAY a' y else 0)
  have hmVY_row : ∀ v, sumFin (fun y => mVY v y) = F (.vLi v) (.vLo v) := fun v => by
    dsimp [mVY]; rw [sumFin_swap, ← hcons_vLo v]
    apply sumFin_congr; intro a'
    by_cases hs : inStar v a'
    · simp only [hs, ite_true, hmAY_row a']
      have hai : F (.vAi a') (.vAo a') = 1 := by
        have h1 := sumFin_single_le (fun v' => F (.vLo v') (.vAi a')) v
        have h2 := hcons_vAi a'; have h3 := (hF_Aio a').2; dsimp [inStar] at hs; omega
      exact hai.trans hs.symm
    · simp only [hs, ite_false]
      have h0 : F (.vLo v) (.vAi a') = 0 := by have := (hF_LA v a').1; dsimp [inStar] at hs; omega
      rw [h0]; exact sumFin_zero r0
  have hmVY_col : ∀ y, sumFin (fun v => mVY v y) = q := fun y => by
    dsimp [mVY]; rw [sumFin_swap, ← hmAY_col y]
    apply sumFin_congr; intro a'
    by_cases hs : ∃ v, inStar v a'
    · rcases hs with ⟨v₀, hv₀⟩
      rw [sumFin_eq_single _ v₀ (fun v hv => by
        have hnv : ¬ inStar v a' := fun h => hv (hstar_disj v v₀ a' h hv₀); simp only [hnv, ite_false])]
      simp only [hv₀, ite_true]
    · rw [(sumFin_eq_zero_iff _).mpr (fun v => by
        have hnv : ¬ inStar v a' := fun h => hs ⟨v, h⟩; simp only [hnv, ite_false])]
      have hsumLA : sumFin (fun v => F (.vLo v) (.vAi a')) = 0 :=
        (sumFin_eq_zero_iff _).mpr (fun v => by
          have := (hF_LA v a').1; have : F (.vLo v) (.vAi a') ≠ 1 := fun h => hs ⟨v, h⟩; omega)
      have hai : F (.vAi a') (.vAo a') = 0 := by rw [hcons_vAi a', hsumLA]
      have h0 : sumFin (fun y' => mAY a' y') = 0 := by rw [hmAY_row a', hai]
      exact ((sumFin_eq_zero_iff _).mp h0 y).symm
  let mUY : Fin r1 → Fin r0 → Nat := fun u y => sumFin (fun v => if leafRoot v = u then mVY v y else 0)
  have hmUY_row : ∀ u, sumFin (fun y => mUY u y) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    dsimp [mUY]; rw [sumFin_swap, ← hcons_v1i u, ← hcons_v1o u]
    apply sumFin_congr; intro v
    by_cases hv : leafRoot v = u
    · simp only [hv, ite_true, hmVY_row v, hcons_vLi v]
    · simp only [hv, ite_false, sumFin_zero]
      exact (hF_zero (hbcEnc (.v1o u)) (hbcEnc (.vLi v)) (by
        rw [hbcDec_enc, hbcDec_enc]; dsimp [hiN]; simp only [hv, ite_false])).symm
  have hmUY_col : ∀ y, sumFin (fun u => mUY u y) = q := fun y => by
    dsimp [mUY]; rw [sumFin_swap, ← hmVY_col y]
    apply sumFin_congr; intro v
    rw [sumFin_eq_single _ (leafRoot v) (fun u hu => by
      have hne : leafRoot v ≠ u := fun h => hu h.symm; simp only [hne, ite_false])]
    simp only [ite_true]
  -- Extract `r0` vertex-disjoint paths `(x, uOf x, yOf x)`
  rcases extract_disjoint_three_paths hq_pos (fun x u => F (.v0 x) (.v1i u)) mUY
    hcons_v0 (fun u => (hmUY_row u).symm)
    (fun u => Nat.le_trans (by rw [← hcons_v1i u]; exact hF_1io_le u) hD1_le_q)
    hmUY_col with ⟨uOf, yOf, hu_inj, hy_inj, h01_pos, hmUY_pos⟩
  -- For each `x`, pick `(vOf x, aOf x, bOf x)` along the active flow path
  have hex_vab : ∀ x : Fin r0, ∃ v : Fin rL, leafRoot v = uOf x ∧
      ∃ a' : Fin rA, inStar v a' ∧ ∃ b' : Fin rB, isPair a' b' ∧ 0 < F (.vBo b') (.vh (yOf x)) := fun x => by
    have hp := hmUY_pos x; dsimp [mUY] at hp
    rcases (sumFin_pos_iff _).mp hp with ⟨v, hv⟩
    by_cases hr : leafRoot v = uOf x
    · simp only [hr, ite_true] at hv; dsimp [mVY] at hv
      rcases (sumFin_pos_iff _).mp hv with ⟨a', ha'⟩
      by_cases hs : inStar v a'
      · simp only [hs, ite_true] at ha'; dsimp [mAY] at ha'
        rcases (sumFin_pos_iff _).mp ha' with ⟨b', hb'⟩
        by_cases hpr : isPair a' b'
        · simp only [hpr, ite_true] at hb'; exact ⟨v, hr, a', hs, b', hpr, hb'⟩
        · simp only [hpr, ite_false] at hb'; omega
      · simp only [hs, ite_false] at ha'; omega
    · simp only [hr, ite_false] at hv; omega
  let vOf : Fin r0 → Fin rL := fun x => Classical.choose (hex_vab x)
  have hvOf_spec : ∀ x, leafRoot (vOf x) = uOf x ∧
      ∃ a' : Fin rA, inStar (vOf x) a' ∧ ∃ b' : Fin rB, isPair a' b' ∧ 0 < F (.vBo b') (.vh (yOf x)) :=
    fun x => Classical.choose_spec (hex_vab x)
  have hvOf_anc : ∀ x, FT.anc 1 (Nat.le_refl 1) hL1 (vOf x) = uOf x := fun x => (hvOf_spec x).1
  have hvOf_inj : ∀ x₁ x₂, vOf x₁ = vOf x₂ → x₁ = x₂ := fun x₁ x₂ heq =>
    hu_inj x₁ x₂ (by rw [← (hvOf_spec x₁).1, ← (hvOf_spec x₂).1, heq])
  -- Choose `aMatch : Fin rL → Fin rA` (injective!) and its unique partner `bMatch : Fin rL → Fin rB` (injective!)
  let aMatch : Fin rL → Fin rA := fun v =>
    if hx : ∃ x : Fin r0, vOf x = v then Classical.choose (hvOf_spec (Classical.choose hx)).2
    else Classical.choose (hstar_nonempty v)
  have haM_star : ∀ v, inStar v (aMatch v) := fun v => by
    dsimp [aMatch]
    by_cases hx : ∃ x : Fin r0, vOf x = v
    · simp only [hx, dite_true]
      have h1 := (Classical.choose_spec (hvOf_spec (Classical.choose hx)).2).1
      have heq := Classical.choose_spec hx
      exact @Eq.subst _ (fun z => inStar z _) _ _ heq h1
    · simp only [hx, dite_false]; exact Classical.choose_spec (hstar_nonempty v)
  have haM_inj : ∀ v₁ v₂, aMatch v₁ = aMatch v₂ → v₁ = v₂ := fun v₁ v₂ heq =>
    hstar_disj v₁ v₂ (aMatch v₁) (haM_star v₁) (heq ▸ haM_star v₂)
  have haM_edge : ∀ v, ELA v (aMatch v) := fun v =>
    (hF_LA v (aMatch v)).2 (by have h := haM_star v; dsimp [inStar] at h; omega)
  let bMatch : Fin rL → Fin rB := fun v => Classical.choose (hstar_unique_b v (aMatch v) (haM_star v))
  have hbM_pair : ∀ v, isPair (aMatch v) (bMatch v) := fun v =>
    (Classical.choose_spec (hstar_unique_b v (aMatch v) (haM_star v))).1
  have hbM_inj : ∀ v₁ v₂, bMatch v₁ = bMatch v₂ → v₁ = v₂ := fun v₁ v₂ heq =>
    haM_inj v₁ v₂ (hpair_injA (aMatch v₁) (aMatch v₂) (bMatch v₁) (hbM_pair v₁) (heq ▸ hbM_pair v₂))
  have hbM_at_vOf : ∀ x, EBh (bMatch (vOf x)) (yOf x) := fun x => by
    have hx : ∃ x' : Fin r0, vOf x' = vOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hvOf_inj _ _ (Classical.choose_spec hx)
    have haeq : aMatch (vOf x) = Classical.choose (hvOf_spec (Classical.choose hx)).2 := by
      simp only [aMatch, hx, dite_true]
    rw [hch] at haeq
    rcases (Classical.choose_spec (hvOf_spec x).2).2 with ⟨b', hb'pair, hb'pos⟩
    have hbeq : bMatch (vOf x) = b' := hpair_injB (aMatch (vOf x)) (bMatch (vOf x)) b' (hbM_pair (vOf x)) (haeq.symm ▸ hb'pair)
    rw [hbeq]; exact (hF_Bh b' (yOf x)).2 hb'pos
  -- Peel `FT` with `choice u := vOf x` if `u = uOf x`, else any leaf of `u`
  have hroot_nonempty : ∀ u : Fin r1, ∃ v : Fin rL, leafRoot v = u := fun u =>
    (cardPred_pos_iff _).mp (by rw [hroot_card u, hcL_eq]; exact hcL_pos)
  let choice : Fin r1 → Fin rL := fun u =>
    if hx : ∃ x : Fin r0, uOf x = u then vOf (Classical.choose hx)
    else Classical.choose (hroot_nonempty u)
  have hchoice_root : ∀ u, leafRoot (choice u) = u := fun u => by
    dsimp [choice]
    by_cases hx : ∃ x : Fin r0, uOf x = u
    · simp only [hx, dite_true]; exact (hvOf_spec _).1.trans (Classical.choose_spec hx)
    · simp only [hx, dite_false]; exact Classical.choose_spec (hroot_nonempty u)
  have hchoice_uOf : ∀ x, choice (uOf x) = vOf x := fun x => by
    have hx : ∃ x' : Fin r0, uOf x' = uOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hu_inj _ _ (Classical.choose_spec hx)
    simp only [choice, hx, dite_true, hch]
  rcases FT.peel hL1 choice hchoice_root with ⟨leafOf, hleaf_anc, hleaf_mono, hleaf_root, _hleaf_top⟩
  have hy_surj := inj_imp_surj_fin yOf hy_inj
  let yInv : Fin r0 → Fin r0 := fun y => Classical.choose (hy_surj y)
  have hyInv_spec : ∀ y, yOf (yInv y) = y := fun y => Classical.choose_spec (hy_surj y)
  have hyInv_left : ∀ x, yInv (yOf x) = x := fun x => hy_inj _ _ (hyInv_spec (yOf x))
  -- Split into Case (c) (`loA = 1`, peak `rB`) and Case (b) (`loB = 1`, peak `rA`)!
  rcases hone with hloA1 | hloB1
  · have hex_upA : ∀ a' : Fin rA, ∃ b' : Fin rB, isPair a' b' := fun a' => by
      have h1 : F (.vAi a') (.vAo a') = 1 := by have := hF_Aio a'; omega
      rcases exists_unique_of_sumFin_eq_one _ (by rw [hcons_vAo a', h1]) with ⟨b', hb1, _⟩
      exact ⟨b', hb1⟩
    let upA : Fin rA → Fin rB := fun a' => Classical.choose (hex_upA a')
    have hupA_pair : ∀ a', isPair a' (upA a') := fun a' => Classical.choose_spec (hex_upA a')
    have hupA_inj : ∀ a₁ a₂, upA a₁ = upA a₂ → a₁ = a₂ := fun a₁ a₂ heq =>
      hpair_injA a₁ a₂ (upA a₁) (hupA_pair a₁) (heq ▸ hupA_pair a₂)
    have hupA_edge : ∀ a', EAB a' (upA a') := fun a' =>
      (hF_AB a' (upA a')).2 (by have h := hupA_pair a'; dsimp [isPair] at h; omega)
    have hupA_bM : ∀ v, upA (aMatch v) = bMatch v := fun v =>
      hpair_injB (aMatch v) (upA (aMatch v)) (bMatch v) (hupA_pair (aMatch v)) (hbM_pair v)
    exact higher_c_nest_of_peel P hh h0h FT uOf vOf yOf yInv aMatch bMatch upA leafOf
      hleaf_anc hleaf_mono (fun x => by rw [hleaf_root (uOf x), hchoice_uOf x])
      hvOf_anc hvOf_inj hyInv_spec hyInv_left (fun x => hF_01_supp x (uOf x) (h01_pos x))
      haM_edge hbM_inj hbM_at_vOf hupA_inj hupA_edge hupA_bM
  · have hex_dnB : ∀ b' : Fin rB, ∃ a' : Fin rA, isPair a' b' := fun b' => by
      have h1 : F (.vBi b') (.vBo b') = 1 := by have := hF_Bio b'; omega
      rcases exists_unique_of_sumFin_eq_one _ (by rw [← hcons_vBi b', h1]) with ⟨a', ha1, _⟩
      exact ⟨a', ha1⟩
    let dnB : Fin rB → Fin rA := fun b' => Classical.choose (hex_dnB b')
    have hdnB_pair : ∀ b', isPair (dnB b') b' := fun b' => Classical.choose_spec (hex_dnB b')
    have hdnB_inj : ∀ b₁ b₂, dnB b₁ = dnB b₂ → b₁ = b₂ := fun b₁ b₂ heq =>
      hpair_injB (dnB b₁) b₁ b₂ (hdnB_pair b₁) (heq ▸ hdnB_pair b₂)
    have hdnB_edge : ∀ b', EAB (dnB b') b' := fun b' =>
      (hF_AB (dnB b') b').2 (by have h := hdnB_pair b'; dsimp [isPair] at h; omega)
    have hdnB_aM : ∀ v, dnB (bMatch v) = aMatch v := fun v =>
      hpair_injA (dnB (bMatch v)) (aMatch v) (bMatch v) (hdnB_pair (bMatch v)) (hbM_pair v)
    exact higher_b_nest_of_peel P hh h0h FT uOf vOf yOf yInv aMatch bMatch dnB leafOf
      hleaf_anc hleaf_mono (fun x => by rw [hleaf_root (uOf x), hchoice_uOf x])
      hvOf_anc hvOf_inj hyInv_spec hyInv_left (fun x => hF_01_supp x (uOf x) (h01_pos x))
      haM_inj haM_edge hbM_at_vOf hdnB_inj hdnB_edge hdnB_aM

/-! ## Part 6: Combined Theorem 3 (`thm:higher`) -/

/-- **Theorem 3(b):** `h ≥ 4`, `r 0 = r h`, `r 0 < r 1`, `r 1 ∣ ... ∣ r (h - 3)`,
    `r (h - 3) ≤ r (h - 1) < r (h - 2)`, and `r 0 ∣ r (h - 1)`. Zero external hypotheses. -/
theorem thm_higher_b {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hh : 4 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (hr01 : r 0 < r ⟨1, by omega⟩)
    (hdvd : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hj2 : j < h - 3), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩)
    (hL_le : r ⟨h - 3, by omega⟩ ≤ r ⟨h - 1, by omega⟩)
    (hBA : r ⟨h - 1, by omega⟩ < r ⟨h - 2, by omega⟩)
    (hdvdB : r 0 ∣ r ⟨h - 1, by omega⟩) :
    HasNesting P := by
  rcases hdvdB with ⟨q, hq⟩
  exact thm_higher_bc_core P hNMP hh h0h hr01 hdvd q 0 1 (by omega) (by omega)
    (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
    (fun h0 => by omega) (fun _ => by rw [Nat.mul_comm]; exact hq.symm) (Or.inr rfl)

/-- **Theorem 3(c):** `h ≥ 4`, `r 0 = r h`, `r 0 < r 1`, `r 1 ∣ ... ∣ r (h - 3)`,
    `r (h - 3) ≤ r (h - 2) < r (h - 1)`, and `r 0 ∣ r (h - 2)`. Zero external hypotheses. -/
theorem thm_higher_c {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (hh : 4 ≤ h) (h0h : r 0 = r ⟨h, by omega⟩)
    (hr01 : r 0 < r ⟨1, by omega⟩)
    (hdvd : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hj2 : j < h - 3), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩)
    (hL_le : r ⟨h - 3, by omega⟩ ≤ r ⟨h - 2, by omega⟩)
    (hAB : r ⟨h - 2, by omega⟩ < r ⟨h - 1, by omega⟩)
    (hdvdA : r 0 ∣ r ⟨h - 2, by omega⟩) :
    HasNesting P := by
  rcases hdvdA with ⟨q, hq⟩
  exact thm_higher_bc_core P hNMP hh h0h hr01 hdvd q 1 0 (by omega) (by omega)
    (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
    (fun _ => by rw [Nat.mul_comm]; exact hq.symm) (fun h0 => by omega) (Or.inl rfl)

/-- Predicate stating that rank vector `r : Fin (h + 1) → Nat` satisfies one of the three
    higher-rank coupled-flow hypotheses (a), (b), or (c) of Theorem 3 (`thm:higher`). -/
def HigherRankCond {h : Nat} (r : Fin (h + 1) → Nat) : Prop :=
  (3 ≤ h ∧
    (∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < h - 2), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩) ∧
    r ⟨h - 2, by omega⟩ < r ⟨h - 1, by omega⟩ ∧
    (∃ q : Nat, r ⟨h - 2, by omega⟩ ≤ q * r 0 ∧ q * r 0 ≤ r ⟨h - 1, by omega⟩)) ∨
  (4 ≤ h ∧
    (∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < h - 3), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩) ∧
    r ⟨h - 3, by omega⟩ ≤ r ⟨h - 1, by omega⟩ ∧
    r ⟨h - 1, by omega⟩ < r ⟨h - 2, by omega⟩ ∧
    r 0 ∣ r ⟨h - 1, by omega⟩) ∨
  (4 ≤ h ∧
    (∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < h - 3), r ⟨j, by omega⟩ ∣ r ⟨j + 1, by omega⟩) ∧
    r ⟨h - 3, by omega⟩ ≤ r ⟨h - 2, by omega⟩ ∧
    r ⟨h - 2, by omega⟩ < r ⟨h - 1, by omega⟩ ∧
    r 0 ∣ r ⟨h - 2, by omega⟩)

/-- **Theorem 3 (`thm:higher`):** Every rank-unimodal NMP poset `P ∈ NM(r_0, ..., r_{h-1}, r_0)`
    (`h ≥ 3`, `r_0 < r_i` for `1 ≤ i ≤ h - 1`) satisfying (a), (b), (c), or its poset dual
    is nested. Proved from first principles with zero external hypotheses. -/
theorem thm_higher {h : Nat} {r : Fin (h + 1) → Nat} (P : GradedPoset h r)
    (hNMP : HasNMP P) (_hU : IsRankUnimodal r) (hh : 3 ≤ h)
    (h0h : r 0 = r ⟨h, by omega⟩)
    (hstrict : ∀ i : Fin (h + 1), 1 ≤ i.val → i.val ≤ h - 1 → r 0 < r i)
    (hcond : HigherRankCond r ∨ HigherRankCond (revRanks r)) :
    HasNesting P := by
  have hdirect : ∀ {r' : Fin (h + 1) → Nat} (Q : GradedPoset h r'),
      HasNMP Q → r' 0 = r' ⟨h, by omega⟩ →
      (∀ i : Fin (h + 1), 1 ≤ i.val → i.val ≤ h - 1 → r' 0 < r' i) →
      HigherRankCond r' → HasNesting Q := by
    intro r' Q hNQ h0h' hst' hc
    have hr01' : r' 0 < r' ⟨1, by omega⟩ := hst' ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rcases hc with ⟨hh3, hdvd, _, q, hq1, hq2⟩ | ⟨hh4, hdvd, hL, hBA, hdvdB⟩ | ⟨hh4, hdvd, hL, hAB, hdvdA⟩
    · exact thm_higher_a Q hNQ hh3 h0h' hr01' hdvd q hq1 hq2
    · exact thm_higher_b Q hNQ hh4 h0h' hr01' hdvd hL hBA hdvdB
    · exact thm_higher_c Q hNQ hh4 h0h' hr01' hdvd hL hAB hdvdA
  rcases hcond with hfwd | hrev
  · exact hdirect P hNMP h0h hstrict hfwd
  · apply HasNesting.of_dual
    apply hdirect P.dual hNMP.dual
    · dsimp [revRanks]
      have h1 : revFin (0 : Fin (h + 1)) = ⟨h, by omega⟩ := Fin.ext (Nat.sub_zero h)
      have h2 : revFin (⟨h, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (Nat.sub_self h)
      rw [h1, h2]; exact h0h.symm
    · intro i hi1 hi2
      dsimp [revRanks]
      have h0eq : revFin (0 : Fin (h + 1)) = ⟨h, by omega⟩ := Fin.ext (Nat.sub_zero h)
      rw [h0eq, ← h0h]
      exact hstrict (revFin i) (by dsimp [revFin]; omega) (by dsimp [revFin]; omega)
    · exact hrev

end Griggs
