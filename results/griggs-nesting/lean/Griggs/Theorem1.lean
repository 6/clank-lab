import Griggs.Rank3Reduce
import GriggsBalancedFlow

/-!
# Theorem 1 (`thm:Fq`) and Corollary 1 (`cor:Fq`)

Proves:
- **Theorem 1 (`thm_Fq`):** Every `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`) with
  `r1 ≤ q * r0 ≤ r2` for some integer `q` admits a nested chain decomposition.
  Uses **zero external hypotheses** (Hoffman's circulation integrality and uniform
  NMP flows are proved from scratch in `Griggs.Flow` and `Griggs.Hall`).
- **Corollary 1 (`cor_Fq`):** Every rank-unimodal `P ∈ NM(r0, r1, r2, r3)` with
  `max r0 r3 < min r1 r2` is nested whenever:
  (a) `max r1 r2 - min r1 r2 ≥ max r0 r3 - 1`, or (b) `max r0 r3 ∣ max r1 r2`, or
  (c) `max r1 r2 ≤ 13` (using `AndersonGriggsHyp`, `HLS09Hyp`, and `ENSST11Hyp`).
-/

namespace Griggs

open Classical

/-! ## Vertex types for the two circulation networks `N_q` and `H` -/

private inductive NqNode (r0 r1 r2 : Nat) where
  | s | t
  | v0 (x : Fin r0)
  | v1i (u : Fin r1)
  | v1o (u : Fin r1)
  | v2i (v : Fin r2)
  | v2o (v : Fin r2)
  | v3 (y : Fin r0)
  deriving DecidableEq

private def nqSize (r0 r1 r2 : Nat) : Nat := 2 + r0 + r1 + r1 + r2 + r2 + r0

private def nqEnc {r0 r1 r2 : Nat} : NqNode r0 r1 r2 → Fin (nqSize r0 r1 r2)
  | .s => ⟨0, by unfold nqSize; omega⟩
  | .t => ⟨1, by unfold nqSize; omega⟩
  | .v0 x => ⟨2 + x.val, by unfold nqSize; omega⟩
  | .v1i u => ⟨2 + r0 + u.val, by unfold nqSize; omega⟩
  | .v1o u => ⟨2 + r0 + r1 + u.val, by unfold nqSize; omega⟩
  | .v2i v => ⟨2 + r0 + r1 + r1 + v.val, by unfold nqSize; omega⟩
  | .v2o v => ⟨2 + r0 + r1 + r1 + r2 + v.val, by unfold nqSize; omega⟩
  | .v3 y => ⟨2 + r0 + r1 + r1 + r2 + r2 + y.val, by unfold nqSize; omega⟩

private def nqDec {r0 r1 r2 : Nat} (a : Fin (nqSize r0 r1 r2)) : NqNode r0 r1 r2 :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h0 : a.val < 2 + r0 then .v0 ⟨a.val - 2, by omega⟩
  else if h1i : a.val < 2 + r0 + r1 then .v1i ⟨a.val - (2 + r0), by omega⟩
  else if h1o : a.val < 2 + r0 + r1 + r1 then .v1o ⟨a.val - (2 + r0 + r1), by omega⟩
  else if h2i : a.val < 2 + r0 + r1 + r1 + r2 then .v2i ⟨a.val - (2 + r0 + r1 + r1), by omega⟩
  else if h2o : a.val < 2 + r0 + r1 + r1 + r2 + r2 then .v2o ⟨a.val - (2 + r0 + r1 + r1 + r2), by omega⟩
  else .v3 ⟨a.val - (2 + r0 + r1 + r1 + r2 + r2), by have ha := a.isLt; unfold nqSize at ha; omega⟩

private theorem nqDec_enc {r0 r1 r2 : Nat} (x : NqNode r0 r1 r2) : nqDec (nqEnc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | v0 i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1i i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1o i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v2i i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : 2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1 + r2 := by omega
    simp only [h0, h1, h2, h3, h4, h5, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v2o i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + r0 + r1 + r1 + r2 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + r2 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + r2 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + r2 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + r2 + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + r2 + i.val < 2 + r0 + r1 + r1 + r2) := by omega
    have h6 : 2 + r0 + r1 + r1 + r2 + i.val < 2 + r0 + r1 + r1 + r2 + r2 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v3 i =>
    unfold nqEnc nqDec
    have h0 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val < 2 + r0 + r1 + r1) := by omega
    have h5 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val < 2 + r0 + r1 + r1 + r2) := by omega
    have h6 : ¬ (2 + r0 + r1 + r1 + r2 + r2 + i.val < 2 + r0 + r1 + r1 + r2 + r2) := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem nqEnc_dec {r0 r1 r2 : Nat} (a : Fin (nqSize r0 r1 r2)) : nqEnc (nqDec a) = a := by
  unfold nqDec
  split
  · next h => exact Fin.ext (by dsimp [nqEnc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [nqEnc]; omega)
    · split
      · exact Fin.ext (by dsimp [nqEnc]; omega)
      · split
        · exact Fin.ext (by dsimp [nqEnc]; omega)
        · split
          · exact Fin.ext (by dsimp [nqEnc]; omega)
          · split
            · exact Fin.ext (by dsimp [nqEnc]; omega)
            · split
              · exact Fin.ext (by dsimp [nqEnc]; omega)
              · exact Fin.ext (by dsimp [nqEnc]; omega)

private theorem nqSum_single {r0 r1 r2 : Nat} (g : Fin (nqSize r0 r1 r2) → Nat)
    (node : NqNode r0 r1 r2) (hzero : ∀ b, nqDec b ≠ node → g b = 0) :
    sumFin g = g (nqEnc node) :=
  sumFin_eq_single g (nqEnc node) (fun b hb => hzero b (fun h => hb (by rw [← nqEnc_dec b, h])))

private theorem nqSum_layer {r0 r1 r2 len : Nat} (g : Fin (nqSize r0 r1 r2) → Nat)
    (ctor : Fin len → NqNode r0 r1 r2)
    (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, nqDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (nqEnc (ctor i))) := by
  let emb : Fin len → Fin (nqSize r0 r1 r2) := fun i => nqEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg nqDec h; simp only [emb, nqDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, nqEnc_dec]⟩)

/-! ### Second network `H` vertex type -/

private inductive HNode (r0 r1 : Nat) where
  | s | t
  | h0 (x : Fin r0)
  | h1i (u : Fin r1)
  | h1o (u : Fin r1)
  | h3 (y : Fin r0)
  deriving DecidableEq

private def hSize (r0 r1 : Nat) : Nat := 2 + r0 + r1 + r1 + r0

private def hEnc {r0 r1 : Nat} : HNode r0 r1 → Fin (hSize r0 r1)
  | .s => ⟨0, by unfold hSize; omega⟩
  | .t => ⟨1, by unfold hSize; omega⟩
  | .h0 x => ⟨2 + x.val, by unfold hSize; omega⟩
  | .h1i u => ⟨2 + r0 + u.val, by unfold hSize; omega⟩
  | .h1o u => ⟨2 + r0 + r1 + u.val, by unfold hSize; omega⟩
  | .h3 y => ⟨2 + r0 + r1 + r1 + y.val, by unfold hSize; omega⟩

private def hDec {r0 r1 : Nat} (a : Fin (hSize r0 r1)) : HNode r0 r1 :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h0 : a.val < 2 + r0 then .h0 ⟨a.val - 2, by omega⟩
  else if h1i : a.val < 2 + r0 + r1 then .h1i ⟨a.val - (2 + r0), by omega⟩
  else if h1o : a.val < 2 + r0 + r1 + r1 then .h1o ⟨a.val - (2 + r0 + r1), by omega⟩
  else .h3 ⟨a.val - (2 + r0 + r1 + r1), by have ha := a.isLt; unfold hSize at ha; omega⟩

private theorem hDec_enc {r0 r1 : Nat} (x : HNode r0 r1) : hDec (hEnc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | h0 i =>
    unfold hEnc hDec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h1i i =>
    unfold hEnc hDec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h1o i =>
    unfold hEnc hDec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | h3 i =>
    unfold hEnc hDec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    simp only [h0, h1, h2, h3, h4, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem hEnc_dec {r0 r1 : Nat} (a : Fin (hSize r0 r1)) : hEnc (hDec a) = a := by
  unfold hDec
  split
  · next h => exact Fin.ext (by dsimp [hEnc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [hEnc]; omega)
    · split
      · exact Fin.ext (by dsimp [hEnc]; omega)
      · split
        · exact Fin.ext (by dsimp [hEnc]; omega)
        · split
          · exact Fin.ext (by dsimp [hEnc]; omega)
          · exact Fin.ext (by dsimp [hEnc]; omega)

private theorem hSum_single {r0 r1 : Nat} (g : Fin (hSize r0 r1) → Nat)
    (node : HNode r0 r1) (hzero : ∀ b, hDec b ≠ node → g b = 0) :
    sumFin g = g (hEnc node) :=
  sumFin_eq_single g (hEnc node) (fun b hb => hzero b (fun h => hb (by rw [← hEnc_dec b, h])))

private theorem hSum_layer {r0 r1 len : Nat} (g : Fin (hSize r0 r1) → Nat)
    (ctor : Fin len → HNode r0 r1)
    (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, hDec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (hEnc (ctor i))) := by
  let emb : Fin len → Fin (hSize r0 r1) := fun i => hEnc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg hDec h; simp only [emb, hDec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, hEnc_dec]⟩)

/-! ## Theorem 1 (`thm:Fq`) -/

/-- **Theorem 1 (`thm:Fq`):** Every `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`) admitting an
    integer `q` with `r1 ≤ q * r0 ≤ r2` has a nested chain decomposition.
    Proved from first principles with zero external hypotheses. -/
theorem thm_Fq {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (_hr12 : r1 < r2)
    (q : Nat) (hq_lo : r1 ≤ q * r0) (hq_hi : q * r0 ≤ r2) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  have hr1 : 0 < r1 := P.pos 1
  have hr2 : 0 < r2 := P.pos 2
  have hq_pos : 0 < q := by
    apply Classical.byContradiction; intro h
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.zero_mul] at hq_lo; omega
  let D := (q * r0 + r1 - 1) / r1
  have hDq : D ≤ q := GriggsBalancedFlow.stageB_thm1_D_le_q r0 r1 q hr01
  have hD_mul : q * r0 ≤ D * r1 := nat_ceil_mul_ge (q * r0) r1 hr1
  -- Step 1: Exact integer uniform NMP flows on the three layers
  rcases uniform_nmp_flow hr0 hr1 (P.layer 0 1) (hNMP.layer_nmp (by decide)) with
    ⟨w01, hw01_supp, hw01_row, hw01_col⟩
  rcases uniform_nmp_flow hr1 hr2 (P.layer 1 2) (hNMP.layer_nmp (by decide)) with
    ⟨w12, hw12_supp, hw12_row, hw12_col⟩
  rcases uniform_nmp_flow hr2 hr0 (P.layer 2 3) (hNMP.layer_nmp (by decide)) with
    ⟨w23, hw23_supp, hw23_row, hw23_col⟩
  -- Step 2: Coupled circulation network `N_q`
  let M := r1 * r2
  have hM : 0 < M := Nat.mul_pos hr1 hr2
  let loN : NqNode r0 r1 r2 → NqNode r0 r1 r2 → Nat
    | .s, .v0 _ => q
    | .v1i u, .v1o u' => if u = u' then 1 else 0
    | .v3 _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let hiN : NqNode r0 r1 r2 → NqNode r0 r1 r2 → Nat
    | .s, .v0 _ => q
    | .v0 x, .v1i u => if P.layer 0 1 x u then D else 0
    | .v1i u, .v1o u' => if u = u' then D else 0
    | .v1o u, .v2i v => if P.layer 1 2 u v then 1 else 0
    | .v2i v, .v2o v' => if v = v' then 1 else 0
    | .v2o v, .v3 y => if P.layer 2 3 v y then 1 else 0
    | .v3 _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let fN : NqNode r0 r1 r2 → NqNode r0 r1 r2 → Nat
    | .s, .v0 _ => M * q
    | .v0 x, .v1i u => q * r2 * w01 x u
    | .v1i u, .v1o u' => if u = u' then q * r0 * r2 else 0
    | .v1o u, .v2i v => q * r0 * w12 u v
    | .v2i v, .v2o v' => if v = v' then q * r0 * r1 else 0
    | .v2o v, .v3 y => q * r1 * w23 v y
    | .v3 _, .t => M * q
    | .t, .s => M * (q * r0)
    | _, _ => 0
  let lo : Fin (nqSize r0 r1 r2) → Fin (nqSize r0 r1 r2) → Nat := fun a b => loN (nqDec a) (nqDec b)
  let hi : Fin (nqSize r0 r1 r2) → Fin (nqSize r0 r1 r2) → Nat := fun a b => hiN (nqDec a) (nqDec b)
  let f : Fin (nqSize r0 r1 r2) → Fin (nqSize r0 r1 r2) → Nat := fun a b => fN (nqDec a) (nqDec b)
  have hlo : ∀ a b, M * lo a b ≤ f a b := by
    intro a b; dsimp [lo, f]
    cases nqDec a <;> cases nqDec b <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · dsimp [M]; rw [Nat.mul_one]; exact Nat.mul_le_mul_right r2 hq_lo
      · exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hhi : ∀ a b, f a b ≤ M * hi a b := by
    intro a b; dsimp [hi, f]
    cases ha : nqDec a <;> cases hb : nqDec b <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · rename_i x u
      by_cases he : P.layer 0 1 x u
      · simp only [he, ite_true]
        have hwle : w01 x u ≤ r0 := by
          have := sumFin_single_le (fun x' => w01 x' u) x; rw [hw01_col u] at this; exact this
        have h1 : q * r2 * w01 x u ≤ q * r2 * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * r2 * r0 = (q * r0) * r2 := by rw [Nat.mul_assoc, Nat.mul_comm r2 r0, ← Nat.mul_assoc]
        have h3 : (q * r0) * r2 ≤ (D * r1) * r2 := Nat.mul_le_mul_right r2 hD_mul
        have h4 : (D * r1) * r2 = M * D := by dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm D (r1 * r2)]
        omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w01 x u = 0 := Classical.byContradiction (fun hnz => he (hw01_supp x u (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · have h1 : q * r0 * r2 ≤ (D * r1) * r2 := Nat.mul_le_mul_right r2 hD_mul
        have h2 : (D * r1) * r2 = M * D := by dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm D (r1 * r2)]
        omega
      · exact Nat.le_refl 0
    · rename_i u v
      by_cases he : P.layer 1 2 u v
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : w12 u v ≤ r1 := by
          have := sumFin_single_le (fun u' => w12 u' v) u; rw [hw12_col v] at this; exact this
        have h1 : q * r0 * w12 u v ≤ r2 * r1 := Nat.mul_le_mul hq_hi hwle
        dsimp [M]; rw [Nat.mul_comm r1 r2]; exact h1
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w12 u v = 0 := Classical.byContradiction (fun hnz => he (hw12_supp u v (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; dsimp [M]; rw [Nat.mul_comm r1 r2]; exact Nat.mul_le_mul_right r1 hq_hi
      · exact Nat.le_refl 0
    · rename_i v y
      by_cases he : P.layer 2 3 v y
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : w23 v y ≤ r0 := by
          have := sumFin_single_le (fun y' => w23 v y') y; rw [hw23_row v] at this; exact this
        have h1 : q * r1 * w23 v y ≤ q * r1 * r0 := Nat.mul_le_mul_left _ hwle
        have h2 : q * r1 * r0 = (q * r0) * r1 := by rw [Nat.mul_assoc, Nat.mul_comm r1 r0, ← Nat.mul_assoc]
        have h3 : (q * r0) * r1 ≤ r2 * r1 := Nat.mul_le_mul_right r1 hq_hi
        dsimp [M]; rw [Nat.mul_comm r1 r2]; omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w23 v y = 0 := Classical.byContradiction (fun hnz => he (hw23_supp v y (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · exact Nat.le_refl _
  have hcons : ∀ a : Fin (nqSize r0 r1 r2), sumFin (fun b => f a b) = sumFin (fun b => f b a) := by
    intro a
    cases ha : nqDec a with
    | s =>
      have hout : sumFin (fun b => f a b) = r0 * (M * q) := by
        rw [nqSum_layer _ NqNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; exact sumFin_const r0 (M * q)
      have hin : sumFin (fun b => f b a) = M * (q * r0) := by
        rw [nqSum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | t =>
      have hout : sumFin (fun b => f a b) = M * (q * r0) := by
        rw [nqSum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]
      have hin : sumFin (fun b => f b a) = r0 * (M * q) := by
        rw [nqSum_layer _ NqNode.v3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; exact sumFin_const r0 (M * q)
      rw [hout, hin, Nat.mul_comm r0 (M * q), Nat.mul_assoc M q r0]
    | v0 x =>
      have hout : sumFin (fun b => f a b) = q * r2 * r1 := by
        rw [nqSum_layer _ NqNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw01_row x]
      have hin : sumFin (fun b => f b a) = M * q := by
        rw [nqSum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]
      rw [hout, hin]; dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm r2 r1, Nat.mul_comm q (r1 * r2)]
    | v1i u =>
      have hout : sumFin (fun b => f a b) = q * r0 * r2 := by
        rw [nqSum_single _ (.v1o u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i u'; dsimp [fN]
          have hne : u ≠ u' := fun heq => hb (by rw [hdb, heq])
          simp only [hne, ite_false])]
        simp only [f, ha, nqDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = q * r2 * r0 := by
        rw [nqSum_layer _ NqNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw01_col u]
      rw [hout, hin, Nat.mul_assoc, Nat.mul_comm r0 r2, ← Nat.mul_assoc]
    | v1o u =>
      have hout : sumFin (fun b => f a b) = q * r0 * r2 := by
        rw [nqSum_layer _ NqNode.v2i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw12_row u]
      have hin : sumFin (fun b => f b a) = q * r0 * r2 := by
        rw [nqSum_single _ (.v1i u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i u'; dsimp [fN]
          have hne : u' ≠ u := fun heq => hb (by rw [hdb, heq])
          simp only [hne, ite_false])]
        simp only [f, ha, nqDec_enc, fN, ite_true]
      rw [hout, hin]
    | v2i v =>
      have hout : sumFin (fun b => f a b) = q * r0 * r1 := by
        rw [nqSum_single _ (.v2o v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i v'; dsimp [fN]
          have hne : v ≠ v' := fun heq => hb (by rw [hdb, heq])
          simp only [hne, ite_false])]
        simp only [f, ha, nqDec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = q * r0 * r1 := by
        rw [nqSum_layer _ NqNode.v1o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw12_col v]
      rw [hout, hin]
    | v2o v =>
      have hout : sumFin (fun b => f a b) = q * r1 * r0 := by
        rw [nqSum_layer _ NqNode.v3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw23_row v]
      have hin : sumFin (fun b => f b a) = q * r0 * r1 := by
        rw [nqSum_single _ (.v2i v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i v'; dsimp [fN]
          have hne : v' ≠ v := fun heq => hb (by rw [hdb, heq])
          simp only [hne, ite_false])]
        simp only [f, ha, nqDec_enc, fN, ite_true]
      rw [hout, hin, Nat.mul_assoc, Nat.mul_comm r1 r0, ← Nat.mul_assoc]
    | v3 y =>
      have hout : sumFin (fun b => f a b) = M * q := by
        rw [nqSum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]
      have hin : sumFin (fun b => f b a) = q * r1 * r2 := by
        rw [nqSum_layer _ NqNode.v2o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : nqDec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, nqDec_enc, fN]; rw [sumFin_mul_left, hw23_col y]
      rw [hout, hin]; dsimp [M]; rw [Nat.mul_comm (r1 * r2) q, ← Nat.mul_assoc q r1 r2]
  -- Apply Hoffman's circulation integrality theorem to `N_q`!
  rcases hoffman_circulation hM (by unfold nqSize; omega) ⟨f, hlo, hhi, hcons⟩ with ⟨ic⟩
  let F : NqNode r0 r1 r2 → NqNode r0 r1 r2 → Nat := fun a b => ic.F (nqEnc a) (nqEnc b)
  have hF_zero : ∀ a b, hiN (nqDec a) (nqDec b) = 0 → ic.F a b = 0 := fun a b h => by
    have := ic.hi a b; dsimp [hi] at this; omega
  have hF_s0 : ∀ x, F .s (.v0 x) = q := fun x => by
    have h1 := ic.lo (nqEnc .s) (nqEnc (.v0 x)); have h2 := ic.hi (nqEnc .s) (nqEnc (.v0 x))
    simp only [lo, hi, nqDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_3t : ∀ y, F (.v3 y) .t = q := fun y => by
    have h1 := ic.lo (nqEnc (.v3 y)) (nqEnc .t); have h2 := ic.hi (nqEnc (.v3 y)) (nqEnc .t)
    simp only [lo, hi, nqDec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_01_supp : ∀ x u, 0 < F (.v0 x) (.v1i u) → P.layer 0 1 x u := fun x u hp => by
    have h2 := ic.hi (nqEnc (.v0 x)) (nqEnc (.v1i u))
    simp only [hi, nqDec_enc, hiN] at h2
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; dsimp [F] at hp; omega
  have hF_1io : ∀ u, 1 ≤ F (.v1i u) (.v1o u) ∧ F (.v1i u) (.v1o u) ≤ D := fun u => by
    have h1 := ic.lo (nqEnc (.v1i u)) (nqEnc (.v1o u)); have h2 := ic.hi (nqEnc (.v1i u)) (nqEnc (.v1o u))
    simp only [lo, hi, nqDec_enc, loN, hiN, ite_true] at h1 h2; exact ⟨h1, h2⟩
  have hF_12 : ∀ u v, F (.v1o u) (.v2i v) ≤ 1 ∧ (0 < F (.v1o u) (.v2i v) → P.layer 1 2 u v) := fun u v => by
    have h2 := ic.hi (nqEnc (.v1o u)) (nqEnc (.v2i v))
    simp only [hi, nqDec_enc, hiN] at h2
    by_cases he : P.layer 1 2 u v
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  have hF_2io_le1 : ∀ v, F (.v2i v) (.v2o v) ≤ 1 := fun v => by
    have h2 := ic.hi (nqEnc (.v2i v)) (nqEnc (.v2o v))
    simp only [hi, nqDec_enc, hiN, ite_true] at h2; exact h2
  have hF_23 : ∀ v y, F (.v2o v) (.v3 y) ≤ 1 ∧ (0 < F (.v2o v) (.v3 y) → P.layer 2 3 v y) := fun v y => by
    have h2 := ic.hi (nqEnc (.v2o v)) (nqEnc (.v3 y))
    simp only [hi, nqDec_enc, hiN] at h2
    by_cases he : P.layer 2 3 v y
    · simp only [he, ite_true] at h2; exact ⟨h2, fun _ => he⟩
    · simp only [he, ite_false] at h2; dsimp [F]; exact ⟨by omega, fun hp => by omega⟩
  -- Layer-by-layer conservation identities for `F`
  have hcons_V0 : ∀ x, sumFin (fun u => F (.v0 x) (.v1i u)) = q := fun x => by
    have hc := ic.cons (nqEnc (.v0 x))
    rw [nqSum_layer _ NqNode.v1i (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [nqSum_single _ .s (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have := hF_s0 x; dsimp [F] at this ⊢; omega
  have hcons_V1i : ∀ u, F (.v1i u) (.v1o u) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    have hc := ic.cons (nqEnc (.v1i u))
    rw [nqSum_single _ (.v1o u) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [nqSum_layer _ NqNode.v0 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    exact hc
  have hcons_V1o : ∀ u, sumFin (fun v => F (.v1o u) (.v2i v)) = F (.v1i u) (.v1o u) := fun u => by
    have hc := ic.cons (nqEnc (.v1o u))
    rw [nqSum_layer _ NqNode.v2i (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    rw [nqSum_single _ (.v1i u) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_V2i : ∀ v, F (.v2i v) (.v2o v) = sumFin (fun u => F (.v1o u) (.v2i v)) := fun v => by
    have hc := ic.cons (nqEnc (.v2i v))
    rw [nqSum_single _ (.v2o v) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [nqSum_layer _ NqNode.v1o (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    exact hc
  have hcons_V2o : ∀ v, sumFin (fun y => F (.v2o v) (.v3 y)) = F (.v2i v) (.v2o v) := fun v => by
    have hc := ic.cons (nqEnc (.v2o v))
    rw [nqSum_layer _ NqNode.v3 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [nqSum_single _ (.v2i v) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i v'; dsimp [hiN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_V3 : ∀ y, sumFin (fun v => F (.v2o v) (.v3 y)) = q := fun y => by
    have hc := ic.cons (nqEnc (.v3 y))
    rw [nqSum_single _ .t (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [nqSum_layer _ NqNode.v2o (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [nqDec_enc]; cases hdb : nqDec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    have := hF_3t y; dsimp [F] at this ⊢; omega
  -- Step 3: Star properties (`inStar u v := F (.v1o u) (.v2i v) = 1`)
  let inStar : Fin r1 → Fin r2 → Prop := fun u v => F (.v1o u) (.v2i v) = 1
  have hstar_disj : ∀ u₁ u₂ v, inStar u₁ v → inStar u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    have hsum_le : sumFin (fun u => F (.v1o u) (.v2i v)) ≤ 1 := by
      rw [← hcons_V2i v]; exact hF_2io_le1 v
    apply Classical.byContradiction; intro hne
    have hu := sumFin_update (fun u => F (.v1o u) (.v2i v)) u₁ 0
    have hge := sumFin_single_le (fun u => if u = u₁ then 0 else F (.v1o u) (.v2i v)) u₂
    have hne2 : u₂ ≠ u₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at hge
    dsimp [inStar] at h1 h2; omega
  have hstar_nonempty : ∀ u : Fin r1, ∃ v : Fin r2, inStar u v := fun u => by
    have hpos : 0 < sumFin (fun v => F (.v1o u) (.v2i v)) := by
      have := hcons_V1o u; have := (hF_1io u).1; omega
    rcases (sumFin_pos_iff _).mp hpos with ⟨v, hv⟩
    have := (hF_12 u v).1; exact ⟨v, by dsimp [inStar]; omega⟩
  have hstar_unique_y : ∀ u v, inStar u v → ∃ y : Fin r0, F (.v2o v) (.v3 y) = 1 ∧
      ∀ y', y' ≠ y → F (.v2o v) (.v3 y') = 0 := fun u v huv => by
    have h2i : F (.v2i v) (.v2o v) = 1 := by
      have h1 := sumFin_single_le (fun u' => F (.v1o u') (.v2i v)) u
      have h2 := hcons_V2i v; have h3 := hF_2io_le1 v; dsimp [inStar] at huv; omega
    exact exists_unique_of_sumFin_eq_one _ (by rw [hcons_V2o v, h2i])
  let mUY : Fin r1 → Fin r0 → Nat := fun u y =>
    sumFin (fun v => if inStar u v then F (.v2o v) (.v3 y) else 0)
  have hmUY_row : ∀ u, sumFin (fun y => mUY u y) = F (.v1i u) (.v1o u) := fun u => by
    dsimp [mUY]; rw [sumFin_swap, ← hcons_V1o u]
    apply sumFin_congr; intro v
    by_cases hv : inStar u v
    · simp only [hv, ite_true]
      rcases hstar_unique_y u v hv with ⟨y, hy1, hy0⟩
      rw [sumFin_eq_single _ y hy0, hy1]; exact hv.symm
    · simp only [hv, ite_false]
      have h0 : F (.v1o u) (.v2i v) = 0 := by have := (hF_12 u v).1; dsimp [inStar] at hv; omega
      rw [h0]; exact sumFin_zero r0
  have hmUY_col : ∀ y, sumFin (fun u => mUY u y) = q := fun y => by
    dsimp [mUY]; rw [sumFin_swap, ← hcons_V3 y]
    apply sumFin_congr; intro v
    by_cases hv : ∃ u, inStar u v
    · rcases hv with ⟨u₀, hu₀⟩
      rw [sumFin_eq_single _ u₀ (fun u hu => by
        have hnu : ¬ inStar u v := fun h => hu (hstar_disj u u₀ v h hu₀)
        simp only [hnu, ite_false])]
      simp only [hu₀, ite_true]
    · rw [(sumFin_eq_zero_iff _).mpr (fun u => by
        have hnu : ¬ inStar u v := fun h => hv ⟨u, h⟩
        simp only [hnu, ite_false])]
      have hsum12 : sumFin (fun u => F (.v1o u) (.v2i v)) = 0 :=
        (sumFin_eq_zero_iff _).mpr (fun u => by
          have h1 := (hF_12 u v).1; have hnu : F (.v1o u) (.v2i v) ≠ 1 := fun h => hv ⟨u, h⟩; omega)
      have h2i : F (.v2i v) (.v2o v) = 0 := by rw [hcons_V2i v, hsum12]
      have h2o : sumFin (fun y' => F (.v2o v) (.v3 y')) = 0 := by rw [hcons_V2o v, h2i]
      exact ((sumFin_eq_zero_iff _).mp h2o y).symm
  -- Step 4: Contracted unit-capacity network `H` with denominator `q`
  let loHN : HNode r0 r1 → HNode r0 r1 → Nat
    | .s, .h0 _ => 1
    | .h3 _, .t => 1
    | .t, .s => r0
    | _, _ => 0
  let hiHN : HNode r0 r1 → HNode r0 r1 → Nat
    | .s, .h0 _ => 1
    | .h0 x, .h1i u => if 0 < F (.v0 x) (.v1i u) then 1 else 0
    | .h1i u, .h1o u' => if u = u' then 1 else 0
    | .h1o u, .h3 y => if 0 < mUY u y then 1 else 0
    | .h3 _, .t => 1
    | .t, .s => r0
    | _, _ => 0
  let fHN : HNode r0 r1 → HNode r0 r1 → Nat
    | .s, .h0 _ => q
    | .h0 x, .h1i u => F (.v0 x) (.v1i u)
    | .h1i u, .h1o u' => if u = u' then F (.v1i u) (.v1o u) else 0
    | .h1o u, .h3 y => mUY u y
    | .h3 _, .t => q
    | .t, .s => q * r0
    | _, _ => 0
  let loH : Fin (hSize r0 r1) → Fin (hSize r0 r1) → Nat := fun a b => loHN (hDec a) (hDec b)
  let hiH : Fin (hSize r0 r1) → Fin (hSize r0 r1) → Nat := fun a b => hiHN (hDec a) (hDec b)
  let fH : Fin (hSize r0 r1) → Fin (hSize r0 r1) → Nat := fun a b => fHN (hDec a) (hDec b)
  have hloH : ∀ a b, q * loH a b ≤ fH a b := by
    intro a b; dsimp [loH, fH]
    cases hDec a <;> cases hDec b <;> dsimp [loHN, fHN] <;> omega
  have hhiH : ∀ a b, fH a b ≤ q * hiH a b := by
    intro a b; dsimp [hiH, fH]
    cases hDec a <;> cases hDec b <;> dsimp [hiHN, fHN] <;> try exact Nat.zero_le _
    · omega
    · omega
    · rename_i x u
      have hle_q : F (.v0 x) (.v1i u) ≤ q := by
        have h1 := sumFin_single_le (fun x' => F (.v0 x') (.v1i u)) x
        have h2 := hcons_V1i u; have h3 := (hF_1io u).2; omega
      split
      · rw [Nat.mul_one]; exact hle_q
      · omega
    · rename_i u u'
      split
      · rw [Nat.mul_one]; have := (hF_1io u).2; omega
      · exact Nat.le_refl 0
    · rename_i u y
      have hle_q : mUY u y ≤ q := by
        have h1 := sumFin_single_le (fun y' => mUY u y') y
        rw [hmUY_row u] at h1; have := (hF_1io u).2; omega
      split
      · rw [Nat.mul_one]; exact hle_q
      · omega
    · omega
  have hconsH : ∀ a : Fin (hSize r0 r1), sumFin (fun b => fH a b) = sumFin (fun b => fH b a) := by
    intro a
    cases ha : hDec a with
    | s =>
      have hout : sumFin (fun b => fH a b) = r0 * q := by
        rw [hSum_layer _ HNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact sumFin_const r0 q
      have hin : sumFin (fun b => fH b a) = q * r0 := by
        rw [hSum_single _ .t (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]
      rw [hout, hin, Nat.mul_comm]
    | t =>
      have hout : sumFin (fun b => fH a b) = q * r0 := by
        rw [hSum_single _ .s (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]
      have hin : sumFin (fun b => fH b a) = r0 * q := by
        rw [hSum_layer _ HNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact sumFin_const r0 q
      rw [hout, hin, Nat.mul_comm]
    | h0 x =>
      have hout : sumFin (fun b => fH a b) = q := by
        rw [hSum_layer _ HNode.h1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact hcons_V0 x
      have hin : sumFin (fun b => fH b a) = q := by
        rw [hSum_single _ .s (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]
      rw [hout, hin]
    | h1i u =>
      have hout : sumFin (fun b => fH a b) = F (.v1i u) (.v1o u) := by
        rw [hSum_single _ (.h1o u) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i u'; dsimp [fHN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [fH, ha, hDec_enc, fHN, ite_true]
      have hin : sumFin (fun b => fH b a) = F (.v1i u) (.v1o u) := by
        rw [hSum_layer _ HNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact (hcons_V1i u).symm
      rw [hout, hin]
    | h1o u =>
      have hout : sumFin (fun b => fH a b) = F (.v1i u) (.v1o u) := by
        rw [hSum_layer _ HNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact hmUY_row u
      have hin : sumFin (fun b => fH b a) = F (.v1i u) (.v1o u) := by
        rw [hSum_single _ (.h1i u) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i u'; dsimp [fHN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [fH, ha, hDec_enc, fHN, ite_true]
      rw [hout, hin]
    | h3 y =>
      have hout : sumFin (fun b => fH a b) = q := by
        rw [hSum_single _ .t (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]
      have hin : sumFin (fun b => fH b a) = q := by
        rw [hSum_layer _ HNode.h1o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [fH]; rw [ha]; cases hdb : hDec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [fH, ha, hDec_enc, fHN]; exact hmUY_col y
      rw [hout, hin]
  -- Apply Hoffman's circulation integrality theorem to `H`!
  rcases hoffman_circulation hq_pos (by unfold hSize; omega) ⟨fH, hloH, hhiH, hconsH⟩ with ⟨icH⟩
  let G : HNode r0 r1 → HNode r0 r1 → Nat := fun a b => icH.F (hEnc a) (hEnc b)
  have hG_zero : ∀ a b, hiHN (hDec a) (hDec b) = 0 → icH.F a b = 0 := fun a b h => by
    have := icH.hi a b; dsimp [hiH] at this; omega
  have hG_s0 : ∀ x, G .s (.h0 x) = 1 := fun x => by
    have h1 := icH.lo (hEnc .s) (hEnc (.h0 x)); have h2 := icH.hi (hEnc .s) (hEnc (.h0 x))
    simp only [loH, hiH, hDec_enc, loHN, hiHN] at h1 h2; dsimp [G]; omega
  have hG_3t : ∀ y, G (.h3 y) .t = 1 := fun y => by
    have h1 := icH.lo (hEnc (.h3 y)) (hEnc .t); have h2 := icH.hi (hEnc (.h3 y)) (hEnc .t)
    simp only [loH, hiH, hDec_enc, loHN, hiHN] at h1 h2; dsimp [G]; omega
  have hG_1io_le1 : ∀ u, G (.h1i u) (.h1o u) ≤ 1 := fun u => by
    have h2 := icH.hi (hEnc (.h1i u)) (hEnc (.h1o u))
    simp only [hiH, hDec_enc, hiHN, ite_true] at h2; exact h2
  have hex_u : ∀ x : Fin r0, ∃ u : Fin r1, G (.h0 x) (.h1i u) = 1 ∧ 0 < F (.v0 x) (.v1i u) := fun x => by
    have hc := icH.cons (hEnc (.h0 x))
    rw [hSum_layer _ HNode.h1i (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [hSum_single _ .s (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have hsum1 : sumFin (fun u => G (.h0 x) (.h1i u)) = 1 := by
      have := hG_s0 x; dsimp [G] at this ⊢; omega
    rcases exists_unique_of_sumFin_eq_one _ hsum1 with ⟨u, hu1, _⟩
    have hpos : 0 < F (.v0 x) (.v1i u) := by
      have h2 := icH.hi (hEnc (.h0 x)) (hEnc (.h1i u))
      simp only [hiH, hDec_enc, hiHN] at h2
      apply Classical.byContradiction; intro hnp; simp only [hnp, ite_false] at h2; dsimp [G] at hu1; omega
    exact ⟨u, hu1, hpos⟩
  let uOf : Fin r0 → Fin r1 := fun x => Classical.choose (hex_u x)
  have hu_spec : ∀ x, G (.h0 x) (.h1i (uOf x)) = 1 ∧ 0 < F (.v0 x) (.v1i (uOf x)) :=
    fun x => Classical.choose_spec (hex_u x)
  have hG_H1i_in : ∀ u, sumFin (fun x => G (.h0 x) (.h1i u)) = G (.h1i u) (.h1o u) := fun u => by
    have hc := icH.cons (hEnc (.h1i u))
    rw [hSum_single _ (.h1o u) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      rename_i u'; dsimp [hiHN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [hSum_layer _ HNode.h0 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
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
  have hex_y : ∀ x : Fin r0, ∃ y : Fin r0, G (.h1o (uOf x)) (.h3 y) = 1 ∧ 0 < mUY (uOf x) y := fun x => by
    have hio1 : G (.h1i (uOf x)) (.h1o (uOf x)) = 1 := by
      have h1 := sumFin_single_le (fun x' => G (.h0 x') (.h1i (uOf x))) x
      rw [(hu_spec x).1, hG_H1i_in] at h1
      have h2 := hG_1io_le1 (uOf x); omega
    have hc := icH.cons (hEnc (.h1o (uOf x)))
    rw [hSum_layer _ HNode.h3 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [hSum_single _ (.h1i (uOf x)) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      rename_i u'; dsimp [hiHN]; have hne : u' ≠ uOf x := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    have hsum1 : sumFin (fun y => G (.h1o (uOf x)) (.h3 y)) = 1 := by dsimp [G] at hio1 ⊢; omega
    rcases exists_unique_of_sumFin_eq_one _ hsum1 with ⟨y, hy1, _⟩
    have hpos : 0 < mUY (uOf x) y := by
      have h2 := icH.hi (hEnc (.h1o (uOf x))) (hEnc (.h3 y))
      simp only [hiH, hDec_enc, hiHN] at h2
      apply Classical.byContradiction; intro hnp; simp only [hnp, ite_false] at h2; dsimp [G] at hy1; omega
    exact ⟨y, hy1, hpos⟩
  let yOf : Fin r0 → Fin r0 := fun x => Classical.choose (hex_y x)
  have hy_spec : ∀ x, G (.h1o (uOf x)) (.h3 (yOf x)) = 1 ∧ 0 < mUY (uOf x) (yOf x) :=
    fun x => Classical.choose_spec (hex_y x)
  have hy_inj : ∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction; intro hne
    have hune : uOf x₁ ≠ uOf x₂ := fun h => hne (hu_inj _ _ h)
    have hc := icH.cons (hEnc (.h3 (yOf x₁)))
    rw [hSum_single _ .t (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [hSum_layer _ HNode.h1o (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [hDec_enc]; cases hdb : hDec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    have hsum1 : sumFin (fun u => G (.h1o u) (.h3 (yOf x₁))) = 1 := by
      have := hG_3t (yOf x₁); dsimp [G] at this ⊢; omega
    have hu := sumFin_update (fun u => G (.h1o u) (.h3 (yOf x₁))) (uOf x₁) 0
    have h2 := sumFin_single_le (fun u => if u = uOf x₁ then 0 else G (.h1o u) (.h3 (yOf x₁))) (uOf x₂)
    simp only [hune.symm, ite_false] at h2
    have hf1 := (hy_spec x₁).1
    have hf2 : G (.h1o (uOf x₂)) (.h3 (yOf x₁)) = 1 := heq ▸ (hy_spec x₂).1
    omega
  -- Step 5: Pick `v_x ∈ S_{uOf x}` with `F (.v2o v_x) (.v3 (yOf x)) = 1`, and any `v_u ∈ S_u` for unused `u`
  have hex_vx : ∀ x : Fin r0, ∃ v : Fin r2, inStar (uOf x) v ∧ 0 < F (.v2o v) (.v3 (yOf x)) := fun x => by
    have hpos := (hy_spec x).2
    dsimp [mUY] at hpos
    rcases (sumFin_pos_iff _).mp hpos with ⟨v, hv⟩
    by_cases hs : inStar (uOf x) v
    · simp only [hs, ite_true] at hv; exact ⟨v, hs, hv⟩
    · simp only [hs, ite_false] at hv; omega
  let M : Fin r1 → Fin r2 := fun u =>
    if hx : ∃ x : Fin r0, uOf x = u then Classical.choose (hex_vx (Classical.choose hx))
    else Classical.choose (hstar_nonempty u)
  have hM_inStar : ∀ u, inStar u (M u) := fun u => by
    dsimp [M]
    by_cases hx : ∃ x : Fin r0, uOf x = u
    · simp only [hx, dite_true]
      have hspec := (Classical.choose_spec (hex_vx (Classical.choose hx))).1
      have heq := Classical.choose_spec hx
      exact @Eq.subst _ (fun z => inStar z _) _ _ heq hspec
    · simp only [hx, dite_false]; exact Classical.choose_spec (hstar_nonempty u)
  have hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂ := fun u₁ u₂ heq =>
    hstar_disj u₁ u₂ (M u₁) (hM_inStar u₁) (heq ▸ hM_inStar u₂)
  have hM_at_uOf : ∀ x, 0 < F (.v2o (M (uOf x))) (.v3 (yOf x)) := fun x => by
    have hx : ∃ x' : Fin r0, uOf x' = uOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hu_inj _ _ (Classical.choose_spec hx)
    have hMeq : M (uOf x) = Classical.choose (hex_vx (Classical.choose hx)) := by
      simp only [M, hx, dite_true]
    rw [hMeq, hch]
    exact (Classical.choose_spec (hex_vx x)).2
  exact HasNesting.of_rank3_fourchains_and_matching uOf yOf M hu_inj hy_inj hM_inj
    (fun x => hF_01_supp x (uOf x) (hu_spec x).2)
    (fun u => (hF_12 u (M u)).2 (by have h := hM_inStar u; dsimp [inStar] at h; omega))
    (fun x => (hF_23 (M (uOf x)) (yOf x)).2 (hM_at_uOf x))

/-! ## Corollary 1 (`cor:Fq`) -/

/-- Decidable check for the finite `b ≤ 13` case of Corollary 1(c): every reduced triple
    `(r0, a, b)` with `1 ≤ r0 < a < b ≤ 13` is covered by HLS09, ENSST11, or `thm_Fq`. -/
private def corFq_b13_covered (r0 a b : Nat) : Bool :=
  -- HLS09 (restated in CL18, Thm 2.3):
  decide (a + (b + r0 - 1) / r0 ≥ b + 1) ||
  decide (a = r0 + 1) ||
  decide (b > r0 * a) ||
  decide (b % a = 0) ||
  -- ENSST11 Thm 1.4(a),(b),(c) (restated in CL18, Thm 2.4):
  decide (a % r0 = 0) ||
  decide (a % (r0 + 1) = 0) ||
  GriggsBalancedFlow.ensstC r0 a b ||
  -- Theorem 1 (`thm_Fq`): `a ≤ (b / r0) * r0`
  decide (a ≤ (b / r0) * r0)

private theorem corFq_all_b_le_13 :
    (List.range 14).all (fun r0 =>
      (List.range 14).all (fun a =>
        (List.range 14).all (fun b =>
          if 1 ≤ r0 ∧ r0 < a ∧ a < b ∧ b ≤ 13 then corFq_b13_covered r0 a b else true))) = true := by
  decide

theorem ensstC_sound (r0 a b : Nat) (h : GriggsBalancedFlow.ensstC r0 a b = true) :
    ∀ i : Nat, 1 ≤ i → i ≤ a - r0 - 1 →
      (r0 * i) / (a - r0) ≤ (r0 * (1 + i) + (b - r0) - 1) / (b - r0) := by
  intro i hi1 hi2
  unfold GriggsBalancedFlow.ensstC at h
  rw [List.all_eq_true] at h
  have hmem : i - 1 ∈ List.range (a - r0 - 1) := List.mem_range.mpr (by omega)
  have hi_eq : (i - 1) + 1 = i := by omega
  have hdec := h (i - 1) hmem
  dsimp only at hdec
  rw [hi_eq] at hdec
  exact of_decide_eq_true hdec

/-- Helper: reduced symmetric-outer case of Corollary 1 (`r0 < a ≤ b`). -/
theorem cor_Fq_reduced {r0 a b : Nat} (P : GradedPoset 3 (rank3Vec r0 a b r0))
    (hNMP : HasNMP P) (hr0a : r0 < a) (hab : a ≤ b)
    (hcond : b - a ≥ r0 - 1 ∨ r0 ∣ b ∨ b ≤ 13)
    (hAG : AndersonGriggsHyp) (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P := by
  by_cases heq : a = b
  · subst heq
    apply hAG.apply P hNMP
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hjm
        change i ≤ j at hij; change j ≤ 1 at hjm
        match i, j with
        | 0, 0 | 1, 1 => exact Nat.le_refl _
        | 0, 1 => dsimp [rank3Vec]; omega
        | 1, 0 | _, 2 | _, 3 | 2, _ | 3, _ => omega
        | _ + 4, _ | _, _ + 4 => omega
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hmi hij
        change 1 ≤ i at hmi; change i ≤ j at hij
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 | 1, 2 => exact Nat.le_refl _
        | 1, 3 | 2, 3 => dsimp [rank3Vec]; omega
        | 0, _ | _, 0 | 2, 1 | 3, 1 | 3, 2 => omega
        | _ + 4, _ | _, _ + 4 => omega
    · intro ⟨i, hi⟩
      match i with
      | 0 | 1 | 2 | 3 => rfl
  · have hlt : a < b := by omega
    have hr0 : 0 < r0 := P.pos 0
    rcases hcond with hgap | hdvd | hb13
    · have hq := GriggsBalancedFlow.stageB_thm1_additive_gap r0 a b hr0 (by omega)
      exact thm_Fq P hNMP hr0a hlt (b / r0) hq (Nat.div_mul_le_self b r0)
    · rcases hdvd with ⟨q, hqb⟩
      exact thm_Fq P hNMP hr0a hlt q (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
    · have hcov : corFq_b13_covered r0 a b = true := by
        have hall := corFq_all_b_le_13
        rw [List.all_eq_true] at hall
        have h1 := hall r0 (List.mem_range.mpr (by omega))
        rw [List.all_eq_true] at h1
        have h2 := h1 a (List.mem_range.mpr (by omega))
        rw [List.all_eq_true] at h2
        have h3 := h2 b (List.mem_range.mpr (by omega))
        have hcond4 : 1 ≤ r0 ∧ r0 < a ∧ a < b ∧ b ≤ 13 := ⟨hr0, hr0a, hlt, hb13⟩
        simp only [hcond4] at h3
        exact h3
      unfold corFq_b13_covered at hcov
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
      · exact hHLS.apply P hNMP hr0a hlt (Or.inl h1)
      · exact hHLS.apply P hNMP hr0a hlt (Or.inr (Or.inl h2))
      · exact hHLS.apply P hNMP hr0a hlt (Or.inr (Or.inr (Or.inl h3)))
      · exact hHLS.apply P hNMP hr0a hlt (Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h4))))
      · exact hENSST.apply P hNMP hr0a hlt (Or.inl (Nat.dvd_of_mod_eq_zero h5))
      · exact hENSST.apply P hNMP hr0a hlt (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h6)))
      · exact hENSST.apply P hNMP hr0a hlt (Or.inr (Or.inr (ensstC_sound r0 a b h7)))
      · exact thm_Fq P hNMP hr0a hlt (b / r0) h8 (Nat.div_mul_le_self b r0)

/-- Helper: reduce nesting of `P ∈ NM(r0, r1, r2, r3)` to nesting of its dual in `NM(r3, r2, r1, r0)`. -/
theorem rank3_dual_nest {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P)
    (h : ∀ Q : GradedPoset 3 (rank3Vec r3 r2 r1 r0), HasNMP Q → HasNesting Q) :
    HasNesting P := by
  have hrev : revRanks (rank3Vec r0 r1 r2 r3) = rank3Vec r3 r2 r1 r0 := by
    funext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 => rfl
  apply HasNesting.of_dual
  have hgen : ∀ (r' : Fin 4 → Nat) (heq : revRanks (rank3Vec r0 r1 r2 r3) = r')
      (Q : GradedPoset 3 r'), HasNMP Q →
      (∀ Q' : GradedPoset 3 (rank3Vec r3 r2 r1 r0), HasNMP Q' → HasNesting Q') →
      HasNesting Q := by
    intro r' heq Q hNQ hfn
    have hr' : r' = rank3Vec r3 r2 r1 r0 := heq.symm.trans hrev
    subst hr'; exact hfn Q hNQ
  exact hgen _ rfl P.dual hNMP.dual h

/-- **Corollary 1 (`cor:Fq`):** Let `P ∈ NM(r0, r1, r2, r3)` be a rank-unimodal rank-3 NMP
    poset with `max r0 r3 < min r1 r2`. Then `P` is nested whenever
    (a) `max r1 r2 - min r1 r2 ≥ max r0 r3 - 1`, or (b) `max r0 r3 ∣ max r1 r2`, or
    (c) `max r1 r2 ≤ 13` (together with Anderson–Griggs, `[HLS09]`, and `[ENSST11]`). -/
theorem cor_Fq {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (_hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hmax : max r0 r3 < min r1 r2)
    (hcond : max r1 r2 - min r1 r2 ≥ max r0 r3 - 1 ∨ max r0 r3 ∣ max r1 r2 ∨ max r1 r2 ≤ 13)
    (hAG : AndersonGriggsHyp) (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P := by
  have hle_case : ∀ {x0 x1 x2 x3 : Nat} (Q : GradedPoset 3 (rank3Vec x0 x1 x2 x3)),
      HasNMP Q → x0 ≤ x3 → x3 < min x1 x2 →
      (max x1 x2 - min x1 x2 ≥ x3 - 1 ∨ x3 ∣ max x1 x2 ∨ max x1 x2 ≤ 13) →
      HasNesting Q := by
    intro x0 x1 x2 x3 Q hNQ hx03 hxm hxc
    apply rank3_pad_bottom Q hNQ hx03 (by omega) (by omega)
    intro Q' hNQ'
    by_cases h12 : x1 ≤ x2
    · have hmin : min x1 x2 = x1 := Nat.min_eq_left h12
      have hmax' : max x1 x2 = x2 := Nat.max_eq_right h12
      rw [hmin] at hxm; rw [hmin, hmax'] at hxc
      exact cor_Fq_reduced Q' hNQ' hxm h12 hxc hAG hHLS hENSST
    · have h21 : x2 ≤ x1 := by omega
      have hmin : min x1 x2 = x2 := Nat.min_eq_right h21
      have hmax' : max x1 x2 = x1 := Nat.max_eq_left h21
      rw [hmin] at hxm; rw [hmin, hmax'] at hxc
      exact rank3_dual_nest Q' hNQ' (fun Qd hNd => cor_Fq_reduced Qd hNd hxm h21 hxc hAG hHLS hENSST)
  by_cases h03 : r0 ≤ r3
  · have hmr : max r0 r3 = r3 := Nat.max_eq_right h03
    rw [hmr] at hmax hcond
    exact hle_case P hNMP h03 hmax hcond
  · have h30 : r3 ≤ r0 := by omega
    have hmr : max r0 r3 = r0 := Nat.max_eq_left h30
    rw [hmr] at hmax hcond
    have hmin_comm : min r2 r1 = min r1 r2 := Nat.min_comm r2 r1
    have hmax_comm : max r2 r1 = max r1 r2 := Nat.max_comm r2 r1
    exact rank3_dual_nest P hNMP (fun Pd hNd =>
      hle_case Pd hNd h30 (by omega) (by rw [hmin_comm, hmax_comm]; exact hcond))

end Griggs
