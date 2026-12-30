import Griggs.Theorem1
import Griggs.N123

/-!
# Theorem 2 (`thm:N012`) and Corollary 2 (`cor:N012`)

Proves:
- **Theorem 2 (`thm_N012`):** The `N_012` balanced star-partition Menger criterion on
  `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`). Uses **zero external hypotheses**.
- **Corollary 2(a)–(b) (`cor_N012_ab`):** Every `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`)
  with `r2 ≥ (⌊r1/r0⌋ + 1)(r0 - 1)` or (`r2 ≥ (⌊r2/r1⌋ + 1) r0 ∧ ρ(r0 - ρ) < r2`) is nested.
  Uses **zero external hypotheses**.
- **Corollary 2 finite bound (`cor_N012_finite`):** Every rank-unimodal rank-3 NMP poset
  `P ∈ NM(r0, r1, r2, r3)` with `max r0 r3 ≤ 8` or `max r1 r2 ≤ 14` is nested
  (using `AndersonGriggsHyp`, `WangRank2Hyp`, `HLS09Hyp`, and `ENSST11Hyp`).
-/

namespace Griggs

open Classical

/-! ## Vertex type for the `N_012` network -/

private inductive N012Node (r0 r1 r2 : Nat) where
  | s | t
  | v0 (x : Fin r0)
  | v1i (u : Fin r1)
  | v1o (u : Fin r1)
  | v2 (v : Fin r2)
  deriving DecidableEq

private def n012Size (r0 r1 r2 : Nat) : Nat := 2 + r0 + r1 + r1 + r2

private def n012Enc {r0 r1 r2 : Nat} : N012Node r0 r1 r2 → Fin (n012Size r0 r1 r2)
  | .s => ⟨0, by unfold n012Size; omega⟩
  | .t => ⟨1, by unfold n012Size; omega⟩
  | .v0 x => ⟨2 + x.val, by unfold n012Size; omega⟩
  | .v1i u => ⟨2 + r0 + u.val, by unfold n012Size; omega⟩
  | .v1o u => ⟨2 + r0 + r1 + u.val, by unfold n012Size; omega⟩
  | .v2 v => ⟨2 + r0 + r1 + r1 + v.val, by unfold n012Size; omega⟩

private def n012Dec {r0 r1 r2 : Nat} (a : Fin (n012Size r0 r1 r2)) : N012Node r0 r1 r2 :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h0 : a.val < 2 + r0 then .v0 ⟨a.val - 2, by omega⟩
  else if h1i : a.val < 2 + r0 + r1 then .v1i ⟨a.val - (2 + r0), by omega⟩
  else if h1o : a.val < 2 + r0 + r1 + r1 then .v1o ⟨a.val - (2 + r0 + r1), by omega⟩
  else .v2 ⟨a.val - (2 + r0 + r1 + r1), by have ha := a.isLt; unfold n012Size at ha; omega⟩

private theorem n012Dec_enc {r0 r1 r2 : Nat} (x : N012Node r0 r1 r2) : n012Dec (n012Enc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | v0 i =>
    unfold n012Enc n012Dec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r0 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1i i =>
    unfold n012Enc n012Dec
    have h0 : ¬ (2 + r0 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + i.val < 2 + r0) := by omega
    have h3 : 2 + r0 + i.val < 2 + r0 + r1 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v1o i =>
    unfold n012Enc n012Dec
    have h0 : ¬ (2 + r0 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : 2 + r0 + r1 + i.val < 2 + r0 + r1 + r1 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v2 i =>
    unfold n012Enc n012Dec
    have h0 : ¬ (2 + r0 + r1 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r0 + r1 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0) := by omega
    have h3 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1) := by omega
    have h4 : ¬ (2 + r0 + r1 + r1 + i.val < 2 + r0 + r1 + r1) := by omega
    simp only [h0, h1, h2, h3, h4, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem n012Enc_dec {r0 r1 r2 : Nat} (a : Fin (n012Size r0 r1 r2)) : n012Enc (n012Dec a) = a := by
  unfold n012Dec
  split
  · next h => exact Fin.ext (by dsimp [n012Enc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [n012Enc]; omega)
    · split
      · exact Fin.ext (by dsimp [n012Enc]; omega)
      · split
        · exact Fin.ext (by dsimp [n012Enc]; omega)
        · split
          · exact Fin.ext (by dsimp [n012Enc]; omega)
          · exact Fin.ext (by dsimp [n012Enc]; omega)

private theorem n012Sum_single {r0 r1 r2 : Nat} (g : Fin (n012Size r0 r1 r2) → Nat)
    (node : N012Node r0 r1 r2) (hzero : ∀ b, n012Dec b ≠ node → g b = 0) :
    sumFin g = g (n012Enc node) :=
  sumFin_eq_single g (n012Enc node) (fun b hb => hzero b (fun h => hb (by rw [← n012Enc_dec b, h])))

private theorem n012Sum_layer {r0 r1 r2 len : Nat} (g : Fin (n012Size r0 r1 r2) → Nat)
    (ctor : Fin len → N012Node r0 r1 r2)
    (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, n012Dec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (n012Enc (ctor i))) := by
  let emb : Fin len → Fin (n012Size r0 r1 r2) := fun i => n012Enc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg n012Dec h; simp only [emb, n012Dec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, n012Enc_dec]⟩)

/-! ## Theorem 2 (`thm:N012`) -/

/-- **Theorem 2 (`thm:N012`):** Balanced star-partition Menger criterion on
    `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`). Proved from first principles with
    zero external hypotheses. -/
theorem thm_N012 {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hcond : ∀ a b : Nat, 1 ≤ a → a ≤ r0 → r0 + 1 ≤ a + b → b ≤ r0 - 1 →
      r2 + ((r2 / r1) * (a + b - r0 - 1) + min (a + b - r0 - 1) (r2 % r1)) <
      ((r2 / r0) * a + (a + r2 % r0 - r0)) + ((r2 * b + r0 - 1) / r0)) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  have hr1 : 0 < r1 := P.pos 1
  have hr2 : 0 < r2 := P.pos 2
  let d := r2 / r1
  let s := r2 % r1
  let q := r2 / r0
  let ρ := r2 % r0
  have hd_pos : 1 ≤ d := Nat.div_pos (by omega) hr1
  have hs_lt : s < r1 := Nat.mod_lt r2 hr1
  have hρ_lt : ρ < r0 := Nat.mod_lt r2 hr0
  -- Step 1: Uniform NMP flows on `(0, 1)` and `(1, 2)`
  rcases uniform_nmp_flow hr0 hr1 (P.layer 0 1) (hNMP.layer_nmp (by decide)) with
    ⟨w01, hw01_supp, hw01_row, hw01_col⟩
  rcases uniform_nmp_flow hr1 hr2 (P.layer 1 2) (hNMP.layer_nmp (by decide)) with
    ⟨w12, hw12_supp, hw12_row, hw12_col⟩
  -- Step 2: Build `N_012` circulation network with denominator `M = r0 * r1`
  let M := r0 * r1
  have hM : 0 < M := Nat.mul_pos hr0 hr1
  let loN : N012Node r0 r1 r2 → N012Node r0 r1 r2 → Nat
    | .s, .v0 _ => q
    | .v1i u, .v1o u' => if u = u' then d else 0
    | .v2 _, .t => 1
    | .t, .s => r2
    | _, _ => 0
  let hiN : N012Node r0 r1 r2 → N012Node r0 r1 r2 → Nat
    | .s, .v0 _ => q + 1
    | .v0 x, .v1i u => if P.layer 0 1 x u then r2 else 0
    | .v1i u, .v1o u' => if u = u' then d + 1 else 0
    | .v1o u, .v2 v => if P.layer 1 2 u v then 1 else 0
    | .v2 _, .t => 1
    | .t, .s => r2
    | _, _ => 0
  let fN : N012Node r0 r1 r2 → N012Node r0 r1 r2 → Nat
    | .s, .v0 _ => r1 * r2
    | .v0 x, .v1i u => r2 * w01 x u
    | .v1i u, .v1o u' => if u = u' then r0 * r2 else 0
    | .v1o u, .v2 v => r0 * w12 u v
    | .v2 _, .t => M
    | .t, .s => M * r2
    | _, _ => 0
  let lo : Fin (n012Size r0 r1 r2) → Fin (n012Size r0 r1 r2) → Nat := fun a b => loN (n012Dec a) (n012Dec b)
  let hi : Fin (n012Size r0 r1 r2) → Fin (n012Size r0 r1 r2) → Nat := fun a b => hiN (n012Dec a) (n012Dec b)
  let f : Fin (n012Size r0 r1 r2) → Fin (n012Size r0 r1 r2) → Nat := fun a b => fN (n012Dec a) (n012Dec b)
  have hlo : ∀ a b, M * lo a b ≤ f a b := by
    intro a b; dsimp [lo, f]
    cases n012Dec a <;> cases n012Dec b <;> dsimp [loN, fN] <;> try exact Nat.zero_le _
    · have h1 : r0 * q ≤ r2 := Nat.mul_div_le r2 r0
      have h2 := Nat.mul_le_mul_left r1 h1
      dsimp [M]
      have h3 : r0 * r1 * q = r1 * (r0 * q) := by rw [Nat.mul_comm r0 r1, Nat.mul_assoc]
      omega
    · exact Nat.le_refl _
    · split
      · have h1 : r1 * d ≤ r2 := Nat.mul_div_le r2 r1
        have h2 := Nat.mul_le_mul_left r0 h1
        dsimp [M]; rw [Nat.mul_assoc]; exact h2
      · exact Nat.le_refl 0
    · rw [Nat.mul_one]; exact Nat.le_refl _
  have hhi : ∀ a b, f a b ≤ M * hi a b := by
    intro a b; dsimp [hi, f]
    cases n012Dec a <;> cases n012Dec b <;> dsimp [hiN, fN] <;> try exact Nat.zero_le _
    · have h1 : r2 ≤ r0 * (q + 1) := by
        have := Nat.div_add_mod r2 r0; dsimp [q]; rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 := Nat.mul_le_mul_left r1 h1
      dsimp [M]
      have h3 : r0 * r1 * (q + 1) = r1 * (r0 * (q + 1)) := by rw [Nat.mul_comm r0 r1, Nat.mul_assoc]
      omega
    · exact Nat.le_refl _
    · rename_i x u
      by_cases he : P.layer 0 1 x u
      · simp only [he, ite_true]
        have hwle : w01 x u ≤ r0 := by
          have := sumFin_single_le (fun x' => w01 x' u) x; rw [hw01_col u] at this; exact this
        have h1 : w01 x u ≤ M := Nat.le_trans hwle (Nat.le_mul_of_pos_right r0 hr1)
        have h2 := Nat.mul_le_mul_left r2 h1
        rw [Nat.mul_comm r2 M] at h2; exact h2
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w01 x u = 0 := Classical.byContradiction (fun hnz => he (hw01_supp x u (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · have h1 : r2 ≤ r1 * (d + 1) := by
          have := Nat.div_add_mod r2 r1; dsimp [d]; rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 := Nat.mul_le_mul_left r0 h1
        dsimp [M]; rw [Nat.mul_assoc]; exact h2
      · exact Nat.le_refl 0
    · rename_i u v
      by_cases he : P.layer 1 2 u v
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : w12 u v ≤ r1 := by
          have := sumFin_single_le (fun u' => w12 u' v) u; rw [hw12_col v] at this; exact this
        exact Nat.mul_le_mul_left r0 hwle
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w12 u v = 0 := Classical.byContradiction (fun hnz => he (hw12_supp u v (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · rw [Nat.mul_one]; exact Nat.le_refl _
  have hcons : ∀ a : Fin (n012Size r0 r1 r2), sumFin (fun b => f a b) = sumFin (fun b => f b a) := by
    intro a
    cases ha : n012Dec a with
    | s =>
      have hout : sumFin (fun b => f a b) = r0 * (r1 * r2) := by
        rw [n012Sum_layer _ N012Node.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; exact sumFin_const r0 (r1 * r2)
      have hin : sumFin (fun b => f b a) = M * r2 := by
        rw [n012Sum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]
      rw [hout, hin]; dsimp [M]; rw [Nat.mul_assoc]
    | t =>
      have hout : sumFin (fun b => f a b) = M * r2 := by
        rw [n012Sum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]
      have hin : sumFin (fun b => f b a) = r2 * M := by
        rw [n012Sum_layer _ N012Node.v2 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; exact sumFin_const r2 M
      rw [hout, hin, Nat.mul_comm]
    | v0 x =>
      have hout : sumFin (fun b => f a b) = r2 * r1 := by
        rw [n012Sum_layer _ N012Node.v1i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; rw [sumFin_mul_left, hw01_row x]
      have hin : sumFin (fun b => f b a) = r1 * r2 := by
        rw [n012Sum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]
      rw [hout, hin, Nat.mul_comm]
    | v1i u =>
      have hout : sumFin (fun b => f a b) = r0 * r2 := by
        rw [n012Sum_single _ (.v1o u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, n012Dec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = r2 * r0 := by
        rw [n012Sum_layer _ N012Node.v0 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i x; exact (hb x hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; rw [sumFin_mul_left, hw01_col u]
      rw [hout, hin, Nat.mul_comm]
    | v1o u =>
      have hout : sumFin (fun b => f a b) = r0 * r2 := by
        rw [n012Sum_layer _ N012Node.v2 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; rw [sumFin_mul_left, hw12_row u]
      have hin : sumFin (fun b => f b a) = r0 * r2 := by
        rw [n012Sum_single _ (.v1i u) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i u'; dsimp [fN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, n012Dec_enc, fN, ite_true]
      rw [hout, hin]
    | v2 v =>
      have hout : sumFin (fun b => f a b) = M := by
        rw [n012Sum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]
      have hin : sumFin (fun b => f b a) = r0 * r1 := by
        rw [n012Sum_layer _ N012Node.v1o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n012Dec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, n012Dec_enc, fN]; rw [sumFin_mul_left, hw12_col v]
      rw [hout, hin]
  -- Apply Hoffman's circulation integrality theorem
  rcases hoffman_circulation hM (by unfold n012Size; omega) ⟨f, hlo, hhi, hcons⟩ with ⟨ic⟩
  let F : N012Node r0 r1 r2 → N012Node r0 r1 r2 → Nat := fun a b => ic.F (n012Enc a) (n012Enc b)
  have hF_zero : ∀ a b, hiN (n012Dec a) (n012Dec b) = 0 → ic.F a b = 0 := fun a b h => by
    have := ic.hi a b; dsimp [hi] at this; omega
  have hF_ts : F .t .s = r2 := by
    have h1 := ic.lo (n012Enc .t) (n012Enc .s); have h2 := ic.hi (n012Enc .t) (n012Enc .s)
    simp only [lo, hi, n012Dec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  have hF_s0 : ∀ x, q ≤ F .s (.v0 x) ∧ F .s (.v0 x) ≤ q + 1 := fun x => by
    have h1 := ic.lo (n012Enc .s) (n012Enc (.v0 x)); have h2 := ic.hi (n012Enc .s) (n012Enc (.v0 x))
    simp only [lo, hi, n012Dec_enc, loN, hiN] at h1 h2; exact ⟨h1, h2⟩
  have hF_01_supp : ∀ x u, 0 < F (.v0 x) (.v1i u) → P.layer 0 1 x u := fun x u hp => by
    have h2 := ic.hi (n012Enc (.v0 x)) (n012Enc (.v1i u))
    simp only [hi, n012Dec_enc, hiN] at h2
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; dsimp [F] at hp; omega
  have hF_1io : ∀ u, d ≤ F (.v1i u) (.v1o u) ∧ F (.v1i u) (.v1o u) ≤ d + 1 := fun u => by
    have h1 := ic.lo (n012Enc (.v1i u)) (n012Enc (.v1o u)); have h2 := ic.hi (n012Enc (.v1i u)) (n012Enc (.v1o u))
    simp only [lo, hi, n012Dec_enc, loN, hiN, ite_true] at h1 h2; exact ⟨h1, h2⟩
  have hF_12_supp : ∀ u v, 0 < F (.v1o u) (.v2 v) → P.layer 1 2 u v := fun u v hp => by
    have h2 := ic.hi (n012Enc (.v1o u)) (n012Enc (.v2 v))
    simp only [hi, n012Dec_enc, hiN] at h2
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; dsimp [F] at hp; omega
  have hF_2t : ∀ v, F (.v2 v) .t = 1 := fun v => by
    have h1 := ic.lo (n012Enc (.v2 v)) (n012Enc .t); have h2 := ic.hi (n012Enc (.v2 v)) (n012Enc .t)
    simp only [lo, hi, n012Dec_enc, loN, hiN] at h1 h2; dsimp [F]; omega
  -- Conservation identities
  have hcons_s : sumFin (fun x => F .s (.v0 x)) = r2 := by
    have hc := ic.cons (n012Enc .s)
    rw [n012Sum_layer _ N012Node.v0 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    rw [n012Sum_single _ .t (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      exact (hb hdb).elim))] at hc
    dsimp [F] at hF_ts ⊢; omega
  have hcons_v0 : ∀ x, sumFin (fun u => F (.v0 x) (.v1i u)) = F .s (.v0 x) := fun x => by
    have hc := ic.cons (n012Enc (.v0 x))
    rw [n012Sum_layer _ N012Node.v1i (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    rw [n012Sum_single _ .s (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      exact (hb hdb).elim))] at hc
    exact hc
  have hcons_v1i : ∀ u, F (.v1i u) (.v1o u) = sumFin (fun x => F (.v0 x) (.v1i u)) := fun u => by
    have hc := ic.cons (n012Enc (.v1i u))
    rw [n012Sum_single _ (.v1o u) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u ≠ u' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [n012Sum_layer _ N012Node.v0 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i x; exact (hb x hdb).elim))] at hc
    exact hc
  have hcons_v1o : ∀ u, sumFin (fun v => F (.v1o u) (.v2 v)) = F (.v1i u) (.v1o u) := fun u => by
    have hc := ic.cons (n012Enc (.v1o u))
    rw [n012Sum_layer _ N012Node.v2 (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    rw [n012Sum_single _ (.v1i u) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i u'; dsimp [hiN]; have hne : u' ≠ u := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_v2 : ∀ v, sumFin (fun u => F (.v1o u) (.v2 v)) = 1 := fun v => by
    have hc := ic.cons (n012Enc (.v2 v))
    rw [n012Sum_single _ .t (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [n012Sum_layer _ N012Node.v1o (fun _ _ h => by cases h; rfl) (fun b hb => hF_zero _ _ (by
      rw [n012Dec_enc]; cases hdb : n012Dec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    have := hF_2t v; dsimp [F] at this ⊢; omega
  -- Step 3: Star partition `par : Fin r2 → Fin r1`
  have hex_par : ∀ v : Fin r2, ∃ u : Fin r1, F (.v1o u) (.v2 v) = 1 ∧ ∀ u', u' ≠ u → F (.v1o u') (.v2 v) = 0 :=
    fun v => exists_unique_of_sumFin_eq_one _ (hcons_v2 v)
  let par : Fin r2 → Fin r1 := fun v => Classical.choose (hex_par v)
  have hpar_spec : ∀ v, F (.v1o (par v)) (.v2 v) = 1 ∧ ∀ u', u' ≠ par v → F (.v1o u') (.v2 v) = 0 :=
    fun v => Classical.choose_spec (hex_par v)
  have hpar_edge : ∀ v, P.layer 1 2 (par v) v := fun v => hF_12_supp (par v) v (by have := (hpar_spec v).1; omega)
  have hstar_card : ∀ u : Fin r1, cardPred r2 (fun v => par v = u) = F (.v1i u) (.v1o u) := fun u => by
    rw [← hcons_v1o u]; unfold cardPred; apply sumFin_congr; intro v
    by_cases hv : par v = u
    · simp only [hv, ite_true]; exact (hv ▸ (hpar_spec v).1).symm
    · simp only [hv, ite_false]; exact ((hpar_spec v).2 u (fun h => hv h.symm)).symm
  have hstar_sum : sumFin (fun u => cardPred r2 (fun v => par v = u)) = r2 := by
    have h := sumFin_cardPred_fiber par (fun _ => True)
    rw [cardPred_true r2] at h
    refine Eq.trans ?_ h; apply sumFin_congr; intro u; apply cardPred_congr; intro v; simp
  have hstar_nonempty : ∀ u : Fin r1, ∃ v : Fin r2, par v = u := fun u => by
    have hp : 0 < cardPred r2 (fun v => par v = u) := by
      rw [hstar_card u]; have := (hF_1io u).1; omega
    exact (cardPred_pos_iff _).mp hp
  -- Number of big stars (size `d + 1`) is `s`
  let bigStar : Fin r1 → Prop := fun u => cardPred r2 (fun v => par v = u) = d + 1
  have hbigStar_card : cardPred r1 bigStar = s := by
    have hsplit : sumFin (fun u : Fin r1 => cardPred r2 (fun v => par v = u)) =
        r1 * d + cardPred r1 bigStar := by
      have hcon : sumFin (fun u : Fin r1 => cardPred r2 (fun v => par v = u)) =
          sumFin (fun u : Fin r1 => d + if bigStar u then 1 else 0) := by
        apply sumFin_congr; intro u
        have hlo1 : d ≤ cardPred r2 (fun v => par v = u) := by rw [hstar_card u]; exact (hF_1io u).1
        have hhi1 : cardPred r2 (fun v => par v = u) ≤ d + 1 := by rw [hstar_card u]; exact (hF_1io u).2
        by_cases hb : bigStar u
        · simp only [hb, ite_true]; exact hb
        · simp only [hb, ite_false]; dsimp [bigStar] at hb; omega
      rw [hcon, sumFin_add, sumFin_const]
      apply congrArg (r1 * d + ·); unfold cardPred; apply sumFin_congr; intro u
      by_cases hb : bigStar u <;> simp [hb]
    have hdiv := Nat.div_add_mod r2 r1
    dsimp [d, s] at hsplit ⊢; omega
  -- Number of big sources (flow `q + 1`) is `ρ`
  let bigSrc : Fin r0 → Prop := fun x => F .s (.v0 x) = q + 1
  have hbigSrc_card : cardPred r0 bigSrc = ρ := by
    have hsplit : sumFin (fun x : Fin r0 => F .s (.v0 x)) = r0 * q + cardPred r0 bigSrc := by
      have hcon : sumFin (fun x : Fin r0 => F .s (.v0 x)) =
          sumFin (fun x : Fin r0 => q + if bigSrc x then 1 else 0) := by
        apply sumFin_congr; intro x
        have h1 := hF_s0 x
        by_cases hb : bigSrc x
        · simp only [hb, ite_true]; exact hb
        · simp only [hb, ite_false]; dsimp [bigSrc] at hb; omega
      rw [hcon, sumFin_add, sumFin_const]
      apply congrArg (r0 * q + ·); unfold cardPred; apply sumFin_congr; intro x
      by_cases hb : bigSrc x <;> simp [hb]
    have hdiv := Nat.div_add_mod r2 r0
    dsimp [q, ρ] at hsplit ⊢; omega
  -- Step 4: Contracted graph `K` between `L_1` and `L_3` and 3-layer Menger check
  let K : BipGraph r1 r0 := fun u y => ∃ v : Fin r2, par v = u ∧ P.layer 2 3 v y
  have hMenger : ∀ (A B : Fin r0 → Prop),
      r0 < cardPred r0 A + cardPred r0 B →
      cardPred r0 A + cardPred r0 B - r0 ≤
      cardPred r1 (fun u => bipNbhd (P.layer 0 1) A u ∧ (∃ y, B y ∧ K u y)) := by
    intro A B hab_gt
    let a := cardPred r0 A
    let b := cardPred r0 B
    let U := bipNbhd (P.layer 0 1) A
    let W : Fin r1 → Prop := fun u => ∃ y, B y ∧ K u y
    change a + b - r0 ≤ cardPred r1 (fun u => U u ∧ W u)
    have ha_le : a ≤ r0 := cardPred_le_n r0 A
    have hb_le : b ≤ r0 := cardPred_le_n r0 B
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by omega
    let c := a + b - r0
    have hc_pos : 1 ≤ c := by omega
    by_cases hb_full : b = r0
    · let VB : Fin r2 → Prop := bipNbhd (fun y v => P.layer 2 3 v y) B
      have hnmp23 := hNMP.layer_nmp_down (i := 2) (j := 3) (by decide) B
      dsimp [rank3Vec] at hnmp23
      have hVB_full : cardPred r2 VB = r2 := by
        have hle := cardPred_le_n r2 VB
        have hge : r2 ≤ cardPred r2 VB := by
          change r2 * b ≤ r0 * cardPred r2 VB at hnmp23
          rw [hb_full, Nat.mul_comm r2 r0] at hnmp23
          exact Nat.le_of_mul_le_mul_left hnmp23 hr0
        omega
      have hVB_all : ∀ v : Fin r2, VB v := (cardPred_eq_n_iff VB).mp hVB_full
      have hW_all : ∀ u : Fin r1, W u := fun u => by
        rcases hstar_nonempty u with ⟨v, hvu⟩
        rcases hVB_all v with ⟨y, hyB, hvy⟩
        exact ⟨y, hyB, v, hvu, hvy⟩
      have hUW : cardPred r1 (fun u => U u ∧ W u) = cardPred r1 U :=
        cardPred_congr _ _ (fun u => ⟨fun h => h.1, fun h => ⟨h, hW_all u⟩⟩)
      have hnmp01 := hNMP.layer_nmp (i := 0) (j := 1) (by decide) A
      dsimp [rank3Vec] at hnmp01
      have hU_ge : a ≤ cardPred r1 U := by
        have h1 : r0 * a ≤ r1 * a := Nat.mul_le_mul_right a (by omega)
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hnmp01) hr0
      omega
    · have hb_lt : b ≤ r0 - 1 := by omega
      let sigA : Fin r2 → Prop := fun v => U (par v)
      have hsigA_eq : cardPred r2 sigA = sumFin (fun u => if U u then F (.v1i u) (.v1o u) else 0) := by
        have h := sumFin_cardPred_fiber par sigA
        rw [← h]; apply sumFin_congr; intro u
        by_cases hu : U u
        · simp only [hu, ite_true, ← hstar_card u]; apply cardPred_congr; intro v
          constructor
          · rintro ⟨_, heq⟩; exact heq
          · intro heq; exact ⟨by dsimp [sigA]; rw [heq]; exact hu, heq⟩
        · simp only [hu, ite_false]
          exact (cardPred_eq_zero_iff _).mpr (fun v ⟨hU, heq⟩ => by dsimp [sigA] at hU; rw [heq] at hU; exact hu hU)
      have hsigA_flow : sumFin (fun x => if A x then F .s (.v0 x) else 0) ≤ cardPred r2 sigA := by
        rw [hsigA_eq]
        have h1 : sumFin (fun x => if A x then F .s (.v0 x) else 0) =
            sumFin (fun x => sumFin (fun u => if A x then F (.v0 x) (.v1i u) else 0)) := by
          apply sumFin_congr; intro x
          by_cases hx : A x
          · simp only [hx, ite_true]; exact (hcons_v0 x).symm
          · simp only [hx, ite_false]; exact (sumFin_zero r1).symm
        rw [h1, sumFin_swap]
        apply sumFin_le; intro u
        by_cases hu : U u
        · simp only [hu, ite_true, hcons_v1i u]
          apply sumFin_le; intro x; split <;> omega
        · simp only [hu, ite_false]
          have hzero : sumFin (fun x => if A x then F (.v0 x) (.v1i u) else 0) = 0 :=
            (sumFin_eq_zero_iff _).mpr (fun x => by
              by_cases hx : A x
              · simp only [hx, ite_true]
                apply Classical.byContradiction; intro hnz
                exact hu ⟨x, hx, hF_01_supp x u (Nat.pos_of_ne_zero hnz)⟩
              · simp only [hx, ite_false])
          omega
      have hsigA_lb : q * a + (a + ρ - r0) ≤ cardPred r2 sigA := by
        have hbig_le : ρ ≤ cardPred r0 (fun x => q + 1 ≤ F .s (.v0 x)) := by
          rw [← hbigSrc_card]
          exact cardPred_mono _ _ (fun x hx => by dsimp [bigSrc] at hx; omega)
        have hge := sumFin_ge_q_mul_add_excess (fun x => F .s (.v0 x)) q ρ (fun x => (hF_s0 x).1) hbig_le A
        exact Nat.le_trans hge hsigA_flow
      let VB : Fin r2 → Prop := bipNbhd (fun y v => P.layer 2 3 v y) B
      have hnmp23 := hNMP.layer_nmp_down (i := 2) (j := 3) (by decide) B
      dsimp [rank3Vec] at hnmp23
      have hVB_lb : (r2 * b + r0 - 1) / r0 ≤ cardPred r2 VB := by
        change r2 * b ≤ r0 * cardPred r2 VB at hnmp23
        rw [Nat.mul_comm r0 _] at hnmp23
        exact nat_ceil_le_of_mul_ge (r2 * b) r0 (cardPred r2 VB) hr0 hnmp23
      have hinter_sub : cardPred r2 (fun v => sigA v ∧ VB v) ≤
          cardPred r2 (fun v => U (par v) ∧ W (par v)) :=
        cardPred_mono _ _ (fun v ⟨h1, y, hyB, hvy⟩ => ⟨h1, y, hyB, v, rfl, hvy⟩)
      have hinter_fib : cardPred r2 (fun v => U (par v) ∧ W (par v)) =
          sumFin (fun u => if U u ∧ W u then cardPred r2 (fun v => par v = u) else 0) := by
        have h := sumFin_cardPred_fiber par (fun v => U (par v) ∧ W (par v))
        rw [← h]; apply sumFin_congr; intro u
        by_cases hu : U u ∧ W u
        · simp only [hu.1, hu.2, and_self, ite_true]; apply cardPred_congr; intro v
          constructor
          · rintro ⟨_, heq⟩; exact heq
          · intro heq; exact ⟨heq ▸ hu, heq⟩
        · simp only [hu, ite_false]
          exact (cardPred_eq_zero_iff _).mpr (fun v ⟨hUW, heq⟩ => hu (heq ▸ hUW))
      have hinter_ub : cardPred r2 (fun v => sigA v ∧ VB v) ≤
          d * cardPred r1 (fun u => U u ∧ W u) + min (cardPred r1 (fun u => U u ∧ W u)) s := by
        have hbig_s : cardPred r1 (fun u => cardPred r2 (fun v => par v = u) = d + 1) ≤ s := by
          rw [← hbigStar_card]; exact Nat.le_refl _
        have hle := sumFin_le_d_mul_add_min (fun u => cardPred r2 (fun v => par v = u)) d s
          (fun u => by rw [hstar_card u]; exact (hF_1io u).2) hbig_s (fun u => U u ∧ W u)
        have hcon : sumFin (fun u => if U u ∧ W u then cardPred r2 (fun v => par v = u) else 0) =
            sumFin (fun u => @ite _ (U u ∧ W u) (Classical.propDecidable _) (cardPred r2 (fun v => par v = u)) 0) := by
          apply sumFin_congr; intro u; by_cases hu : U u ∧ W u <;> simp [hu]
        exact Nat.le_trans hinter_sub (by rw [hinter_fib, hcon]; exact hle)
      have hpig : cardPred r2 sigA + cardPred r2 VB ≤ r2 + cardPred r2 (fun v => sigA v ∧ VB v) := by
        have hu := cardPred_inter_add_union sigA VB
        have hle := cardPred_le_n r2 (fun v => sigA v ∨ VB v)
        omega
      have hstrict := hcond a b ha_pos ha_le (by omega) hb_lt
      have hgt : d * (c - 1) + min (c - 1) s <
          d * cardPred r1 (fun u => U u ∧ W u) + min (cardPred r1 (fun u => U u ∧ W u)) s := by
        change r2 + (d * (c - 1) + min (c - 1) s) < (q * a + (a + ρ - r0)) + ((r2 * b + r0 - 1) / r0) at hstrict
        omega
      have hUW_ge : c ≤ cardPred r1 (fun u => U u ∧ W u) := by
        apply Classical.byContradiction; intro hlt
        have hle1 : cardPred r1 (fun u => U u ∧ W u) ≤ c - 1 := by omega
        have hmul := Nat.mul_le_mul_left d hle1
        omega
      exact hUW_ge
  -- Step 5: Extract `r0` vertex-disjoint paths via `menger_three_layer` and extend via `par`
  rcases menger_three_layer (P.layer 0 1) K hMenger with ⟨uOf, yOf, hu_inj, hy_inj, h01K⟩
  have h01 : ∀ x, P.layer 0 1 x (uOf x) := fun x => (h01K x).1
  have hex_vx : ∀ x : Fin r0, ∃ v : Fin r2, par v = uOf x ∧ P.layer 2 3 v (yOf x) := fun x => (h01K x).2
  let M : Fin r1 → Fin r2 := fun u =>
    if hx : ∃ x : Fin r0, uOf x = u then Classical.choose (hex_vx (Classical.choose hx))
    else Classical.choose (hstar_nonempty u)
  have hM_par : ∀ u, par (M u) = u := fun u => by
    dsimp [M]
    by_cases hx : ∃ x : Fin r0, uOf x = u
    · simp only [hx, dite_true]
      exact (Classical.choose_spec (hex_vx (Classical.choose hx))).1.trans (Classical.choose_spec hx)
    · simp only [hx, dite_false]
      exact Classical.choose_spec (hstar_nonempty u)
  have hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂ := fun u₁ u₂ heq => by
    rw [← hM_par u₁, ← hM_par u₂, heq]
  have hM_23 : ∀ x, P.layer 2 3 (M (uOf x)) (yOf x) := fun x => by
    have hx : ∃ x' : Fin r0, uOf x' = uOf x := ⟨x, rfl⟩
    have hch : Classical.choose hx = x := hu_inj _ _ (Classical.choose_spec hx)
    have hMeq : M (uOf x) = Classical.choose (hex_vx (Classical.choose hx)) := by
      simp only [M, hx, dite_true]
    rw [hMeq, hch]
    exact (Classical.choose_spec (hex_vx x)).2
  exact HasNesting.of_rank3_fourchains_and_matching uOf yOf M hu_inj hy_inj hM_inj
    h01 (fun u => @Eq.subst _ (fun z => P.layer 1 2 z (M u)) _ _ (hM_par u) (hpar_edge (M u))) hM_23

/-! ## Corollary 2(a)–(b) (`cor_N012_ab`) -/

/-- Helper: convex piecewise-linear lower bound `r2 * a ≤ r0 * (q * a + (a + ρ - r0)) + ρ * (r0 - ρ)` for `r2 = q * r0 + ρ`. -/
private theorem concave_src_bound (r0 r2 a : Nat) (hr0 : 0 < r0) :
    r2 * a ≤ r0 * ((r2 / r0) * a + (a + r2 % r0 - r0)) + (r2 % r0) * (r0 - r2 % r0) := by
  let q := r2 / r0
  let ρ := r2 % r0
  have hdiv : r0 * q + ρ = r2 := Nat.div_add_mod r2 r0
  have hρ : ρ < r0 := Nat.mod_lt r2 hr0
  have hlhs : r2 * a = r0 * (q * a) + ρ * a := by
    rw [← hdiv, Nat.add_mul, Nat.mul_assoc]
  rw [hlhs, Nat.mul_add]
  change r0 * (q * a) + ρ * a ≤ r0 * (q * a) + r0 * (a + ρ - r0) + ρ * (r0 - ρ)
  by_cases hsum : a + ρ ≤ r0
  · have hsub : a + ρ - r0 = 0 := by omega
    rw [hsub, Nat.mul_zero, Nat.add_zero]
    have : ρ * a ≤ ρ * (r0 - ρ) := Nat.mul_le_mul_left ρ (by omega)
    omega
  · have hsplit : r0 * (a + ρ - r0) + ρ * (r0 - ρ) =
        (r0 - ρ) * (a + ρ - r0) + ρ * a := by
      have hr0_eq : r0 = (r0 - ρ) + ρ := by omega
      have ha_eq : (a + ρ - r0) + (r0 - ρ) = a := by omega
      calc r0 * (a + ρ - r0) + ρ * (r0 - ρ)
          = ((r0 - ρ) + ρ) * (a + ρ - r0) + ρ * (r0 - ρ) := by rw [← hr0_eq]
        _ = (r0 - ρ) * (a + ρ - r0) + ρ * (a + ρ - r0) + ρ * (r0 - ρ) := by rw [Nat.add_mul]
        _ = (r0 - ρ) * (a + ρ - r0) + (ρ * (a + ρ - r0) + ρ * (r0 - ρ)) := by rw [Nat.add_assoc]
        _ = (r0 - ρ) * (a + ρ - r0) + ρ * ((a + ρ - r0) + (r0 - ρ)) := by rw [← Nat.mul_add]
        _ = (r0 - ρ) * (a + ρ - r0) + ρ * a := by rw [ha_eq]
    omega

/-- Helper: deduce the `thm_N012` hypothesis from `r0 * ((d + 1) * (c - 1)) + ρ * (r0 - ρ) < r2 * c`. -/
private theorem n012_cond_of_quad {r0 r1 r2 a b : Nat} (hr0 : 0 < r0)
    (hab : r0 + 1 ≤ a + b)
    (hquad : r0 * ((r2 / r1 + 1) * (a + b - r0 - 1)) + (r2 % r0) * (r0 - r2 % r0) < r2 * (a + b - r0)) :
    r2 + ((r2 / r1) * (a + b - r0 - 1) + min (a + b - r0 - 1) (r2 % r1)) <
    ((r2 / r0) * a + (a + r2 % r0 - r0)) + ((r2 * b + r0 - 1) / r0) := by
  let d := r2 / r1
  let s := r2 % r1
  let q := r2 / r0
  let ρ := r2 % r0
  let c := a + b - r0
  have hquad' : r0 * ((d + 1) * (c - 1)) + ρ * (r0 - ρ) < r2 * c := hquad
  have h1 : d * (c - 1) + min (c - 1) s ≤ (d + 1) * (c - 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : r0 * (r2 + (d * (c - 1) + min (c - 1) s)) + ρ * (r0 - ρ) < r2 * (a + b) := by
    have hmul := Nat.mul_le_mul_left r0 h1
    have hsplit : r2 * (a + b) = r0 * r2 + r2 * c := by
      have hab_eq : a + b = r0 + c := by omega
      rw [hab_eq, Nat.mul_add, Nat.mul_comm r2 r0]
    rw [Nat.mul_add, hsplit]; omega
  have h3 : r2 * (a + b) ≤ r0 * (q * a + (a + ρ - r0)) + ρ * (r0 - ρ) + r0 * ((r2 * b + r0 - 1) / r0) := by
    have ha_b : r2 * a ≤ r0 * (q * a + (a + ρ - r0)) + ρ * (r0 - ρ) := concave_src_bound r0 r2 a hr0
    have hb_b : r2 * b ≤ r0 * ((r2 * b + r0 - 1) / r0) := by
      have hceil := nat_ceil_mul_ge (r2 * b) r0 hr0
      rw [Nat.mul_comm ((r2 * b + r0 - 1) / r0) r0] at hceil; exact hceil
    rw [Nat.mul_add]; omega
  have h4 : r0 * (r2 + (d * (c - 1) + min (c - 1) s)) <
      r0 * ((q * a + (a + ρ - r0)) + ((r2 * b + r0 - 1) / r0)) := by
    rw [Nat.mul_add r0 (q * a + (a + ρ - r0))]; omega
  exact Nat.lt_of_mul_lt_mul_left h4

/-- **Corollary 2(a)–(b) (`cor_N012_ab`):** Every `P ∈ NM(r0, r1, r2, r0)` (`r0 < r1 < r2`)
    satisfying (a) `r2 ≥ (⌊r1/r0⌋ + 1)(r0 - 1)` or (b) `r2 ≥ (⌊r2/r1⌋ + 1) r0 ∧ ρ(r0 - ρ) < r2`
    is nested. Zero external hypotheses. -/
theorem cor_N012_ab {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hcond : r2 ≥ (r1 / r0 + 1) * (r0 - 1) ∨
      (r2 ≥ (r2 / r1 + 1) * r0 ∧ (r2 % r0) * (r0 - r2 % r0) < r2)) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  rcases hcond with hA | ⟨hB1, hB2⟩
  · let k := r1 / r0
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hr0
    have hdiv1 : k * r0 + r1 % r0 = r1 := by
      have := Nat.div_add_mod r1 r0; rw [Nat.mul_comm] at this; exact this
    by_cases hmod0 : r1 % r0 = 0
    · have hmul : k * r0 = r1 := by omega
      exact thm_Fq P hNMP hr01 hr12 k (by omega) (by omega)
    · by_cases hge : (k + 1) * r0 ≤ r2
      · have hle : r1 ≤ (k + 1) * r0 := by
          have := Nat.mod_lt r1 hr0
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact thm_Fq P hNMP hr01 hr12 (k + 1) hle hge
      · -- `k * r0 + 1 ≤ r1 < r2 < (k + 1) * r0`, so `r2 = (k + 1) * r0 - δ` with `1 ≤ δ ≤ k + 1`
        have hr1_lo : k * r0 + 1 ≤ r1 := by omega
        let δ := (k + 1) * r0 - r2
        have hδ_pos : 1 ≤ δ := by omega
        have hδ_le : δ ≤ k + 1 := by
          have hA' : (k + 1) * (r0 - 1) ≤ r2 := hA
          have h1 : (k + 1) * (r0 - 1) + (k + 1) = (k + 1) * r0 := by
            have : r0 - 1 + 1 = r0 := by omega
            calc (k + 1) * (r0 - 1) + (k + 1) = (k + 1) * (r0 - 1) + (k + 1) * 1 := by rw [Nat.mul_one]
              _ = (k + 1) * ((r0 - 1) + 1) := (Nat.mul_add _ _ _).symm
              _ = (k + 1) * r0 := by rw [this]
          omega
        have hr2_eq : r2 = (k + 1) * r0 - δ := by omega
        have hq_eq : r2 / r0 = k := by
          have h1 : k * r0 ≤ r2 := by omega
          have h2 : r2 < (k + 1) * r0 := by omega
          have h3 : r0 * k ≤ r2 := by rw [Nat.mul_comm]; exact h1
          have h4 : r2 < r0 * (k + 1) := by rw [Nat.mul_comm]; exact h2
          have hdiv := Nat.div_add_mod r2 r0
          have hmod := Nat.mod_lt r2 hr0
          apply Classical.byContradiction; intro hne
          by_cases hlt : r2 / r0 < k
          · have : r0 * (r2 / r0 + 1) ≤ r0 * k := Nat.mul_le_mul_left r0 (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · have : r0 * (k + 1) ≤ r0 * (r2 / r0) := Nat.mul_le_mul_left r0 (by omega)
            omega
        have hρ_eq : r2 % r0 = r0 - δ := by
          have hdiv := Nat.div_add_mod r2 r0
          rw [hq_eq, Nat.mul_comm r0 k] at hdiv
          rw [Nat.add_mul, Nat.one_mul] at hr2_eq; omega
        have hr0_ge : δ + 2 ≤ r0 := by
          have h1 : k * r0 + 2 ≤ r2 := by omega
          rw [Nat.add_mul, Nat.one_mul] at hr2_eq; omega
        have hd_eq : r2 / r1 = 1 := by
          have h2r1 : r2 < 2 * r1 := by
            have h1 : (k + 1) * r0 ≤ 2 * (k * r0) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right r0 (by omega)
            omega
          have hdiv := Nat.div_add_mod r2 r1
          have hmod := Nat.mod_lt r2 (by omega : 0 < r1)
          have hge1 : 1 ≤ r2 / r1 := Nat.div_pos (by omega) (by omega)
          have hlt2 : r2 / r1 < 2 := by
            apply Classical.byContradiction; intro hge2
            have : r1 * 2 ≤ r1 * (r2 / r1) := Nat.mul_le_mul_left r1 (by omega)
            omega
          omega
        apply thm_N012 P hNMP hr01 hr12
        intro a b ha1 ha2 hab hb2
        let c := a + b - r0
        have hc1 : 1 ≤ c := by omega
        have hab_eq : a + b = r0 + c := by omega
        by_cases hk1 : k = 1
        · have hδ_cases : δ = 1 ∨ δ = 2 := by omega
          rcases hδ_cases with hδ1 | hδ2
          · have hr2v : r2 = 2 * r0 - 1 := by rw [hk1, hδ1] at hr2_eq; exact hr2_eq
            have hst := GriggsBalancedFlow.stageB_thm2_k1_delta1 r0 a b c (by omega) (by omega) hc1 hab_eq
            have h1 : (r2 / r1) * (c - 1) + min (c - 1) (r2 % r1) ≤ 2 * (c - 1) := by rw [hd_eq]; omega
            have h2 : (r2 / r0) * a + (a + r2 % r0 - r0) = 2 * a - 1 := by
              rw [hq_eq, hρ_eq, hk1, hδ1]; omega
            have h3 : r2 * b = (2 * r0 - 1) * b := by rw [hr2v]
            change r2 + ((r2 / r1) * (c - 1) + min (c - 1) (r2 % r1)) <
              ((r2 / r0) * a + (a + r2 % r0 - r0)) + ((r2 * b + r0 - 1) / r0)
            rw [h2, h3]; omega
          · have hr2v : r2 = 2 * r0 - 2 := by rw [hk1, hδ2] at hr2_eq; exact hr2_eq
            have hst := GriggsBalancedFlow.stageB_thm2_k1_delta2 r0 a b c (by omega) (by omega) (by omega) hc1 hab_eq
            have h1 : (r2 / r1) * (c - 1) + min (c - 1) (r2 % r1) ≤ 2 * (c - 1) := by rw [hd_eq]; omega
            have h2 : (r2 / r0) * a + (a + r2 % r0 - r0) = 2 * a - 2 := by
              rw [hq_eq, hρ_eq, hk1, hδ2]; omega
            have h3 : r2 * b = (2 * r0 - 2) * b := by rw [hr2v]
            change r2 + ((r2 / r1) * (c - 1) + min (c - 1) (r2 % r1)) <
              ((r2 / r0) * a + (a + r2 % r0 - r0)) + ((r2 * b + r0 - 1) / r0)
            rw [h2, h3]; omega
        · have hk2 : 2 ≤ k := by omega
          apply n012_cond_of_quad hr0 hab
          rw [hd_eq, hρ_eq]
          have hsub : r0 - (r0 - δ) = δ := by omega
          rw [hsub, Nat.mul_comm (r0 - δ) δ]
          have hst := GriggsBalancedFlow.stageB_thm2_cor21_k_ge_2 r0 k δ c hk2 hδ_pos hδ_le hr0_ge hc1
          dsimp only at hst
          rw [← hr2_eq] at hst
          exact hst
  · -- Part (b): `r2 ≥ (d + 1) * r0` and `ρ * (r0 - ρ) < r2`
    apply thm_N012 P hNMP hr01 hr12
    intro a b _ha1 _ha2 hab _hb2
    apply n012_cond_of_quad hr0 hab
    exact GriggsBalancedFlow.stageB_thm2_cor22_quad r0 r2 (r2 / r1) (r2 % r0) (a + b - r0) hB1 hB2 (by omega)

/-! ## General Rank-3 Unimodal Reduction and Corollary 2 Finite Bound -/

/-- General rank-3 unimodal reduction: any rank-unimodal `P ∈ NM(r0, r1, r2, r3)` is nested
    if the strict reduced profile `NM(max r0 r3, min r1 r2, max r1 r2, max r0 r3)` (when
    `max r0 r3 < min r1 r2 < max r1 r2`) is nested. -/
theorem rank3_unimodal_reduce {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp)
    (hRed : ∀ (Q : GradedPoset 3 (rank3Vec (max r0 r3) (min r1 r2) (max r1 r2) (max r0 r3))),
      HasNMP Q → max r0 r3 < min r1 r2 → min r1 r2 < max r1 r2 → HasNesting Q) :
    HasNesting P := by
  -- Helper: `r0 ≤ r1 ≤ r2 ≥ r3` or `r0 ≤ r1 ≥ r2 ≥ r3`
  have hsym_eq : ∀ {x0 x1 : Nat} (Q : GradedPoset 3 (rank3Vec x0 x1 x1 x0)),
      HasNMP Q → x0 ≤ x1 → HasNesting Q := by
    intro x0 x1 Q hNQ hle
    apply hAG.apply Q hNQ
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hjm
        change i ≤ j at hij; change j ≤ 1 at hjm
        match i, j with
        | 0, 0 | 1, 1 => exact Nat.le_refl _
        | 0, 1 => dsimp [rank3Vec]; omega
        | 1, 0 | _, 2 | _, 3 | 2, _ | 3, _ | _ + 4, _ | _, _ + 4 => omega
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hmi hij
        change 1 ≤ i at hmi; change i ≤ j at hij
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 | 1, 2 => exact Nat.le_refl _
        | 1, 3 | 2, 3 => dsimp [rank3Vec]; omega
        | 0, _ | _, 0 | 2, 1 | 3, 1 | 3, 2 | _ + 4, _ | _, _ + 4 => omega
    · intro ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 => rfl
  have hpad_eq01 : ∀ {x0 x1 x2 x3 : Nat} (Q : GradedPoset 3 (rank3Vec x0 x1 x2 x3)),
      HasNMP Q → x0 ≤ x1 → x1 ≤ x2 → x1 ≤ x3 →
      IsRankUnimodal (rank3Vec x1 x1 x2 x3) → HasNesting Q := by
    intro x0 x1 x2 x3 Q hNQ h01 h12 h13 hU'
    exact rank3_pad_bottom_to x1 Q hNQ h01 (Nat.le_refl x1) h12 h13
      (fun Q' hNQ' => rank3_contract_01_eq Q' hNQ' hU' hWang)
  have hU_of_peak2 : ∀ (x0 x1 x2 x3 : Nat), x0 ≤ x1 → x1 ≤ x2 → x3 ≤ x2 →
      IsRankUnimodal (rank3Vec x0 x1 x2 x3) := fun x0 x1 x2 x3 h01 h12 h32 => by
    refine ⟨⟨2, by omega⟩, ?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hjm
      change i ≤ j at hij; change j ≤ 2 at hjm
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact Nat.le_refl _
      | 0, 1 => dsimp [rank3Vec]; omega
      | 0, 2 => dsimp [rank3Vec]; omega
      | 1, 2 => dsimp [rank3Vec]; omega
      | 1, 0 | 2, 0 | 2, 1 | _, 3 | 3, _ | _ + 4, _ | _, _ + 4 => omega
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hmi hij
      change 2 ≤ i at hmi; change i ≤ j at hij
      match i, j with
      | 2, 2 | 3, 3 => exact Nat.le_refl _
      | 2, 3 => dsimp [rank3Vec]; omega
      | 0, _ | 1, _ | _, 0 | _, 1 | 3, 2 | _ + 4, _ | _, _ + 4 => omega
  have htrans : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}, a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
      (Q : GradedPoset 3 (rank3Vec a0 a1 a2 a3)) → HasNMP Q →
      (∀ Q' : GradedPoset 3 (rank3Vec b0 b1 b2 b3), HasNMP Q' → HasNesting Q') → HasNesting Q := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 Q hNQ hfn
    subst h0; subst h1; subst h2; subst h3; exact hfn Q hNQ
  -- Case split on peak `m : Fin 4` of `hU`
  rcases hU with ⟨⟨m, hm⟩, hinc, hdec⟩
  match m with
  | 0 =>
    have h01 : r1 ≤ r0 := hdec 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r2 ≤ r1 := hdec 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h23 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    exact rank3_dual_nest P hNMP (fun Pd hNd => rank3_monotone_nested Pd hNd h23 h12 h01)
  | 3 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r1 ≤ r2 := hinc 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h23 : r2 ≤ r3 := hinc 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    exact rank3_monotone_nested P hNMP h01 h12 h23
  | 1 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h21 : r2 ≤ r1 := hdec 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h32 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    by_cases h20 : r2 ≤ r0
    · exact rank3_dual_nest P hNMP (fun Pd hNd =>
        hpad_eq01 Pd hNd h32 h21 h20 (hU_of_peak2 r2 r2 r1 r0 (Nat.le_refl _) h21 h01))
    · by_cases h32_eq : r3 = r2
      · exact rank3_dual_nest P hNMP (fun Pd hNd =>
          htrans h32_eq rfl rfl rfl Pd hNd (fun Q' hNQ' =>
            rank3_contract_01_eq Q' hNQ' (hU_of_peak2 r2 r2 r1 r0 (Nat.le_refl _) h21 h01) hWang))
      · have hlt_max : max r0 r3 < min r1 r2 := by omega
        have hmin_eq : min r1 r2 = r2 := Nat.min_eq_right h21
        have hmax_eq : max r1 r2 = r1 := Nat.max_eq_left h21
        by_cases h12_eq : r1 = r2
        · by_cases h03 : r0 ≤ r3
          · exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              htrans rfl h12_eq rfl rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega)))
          · exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd (by omega) (by omega) (by omega) (fun Q' hNQ' =>
                htrans rfl rfl h12_eq rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega))))
        · have hlt12 : min r1 r2 < max r1 r2 := by omega
          by_cases h03 : r0 ≤ r3
          · have hmr : max r0 r3 = r3 := Nat.max_eq_right h03
            exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              rank3_dual_nest Q' hNQ' (fun Qd hNd =>
                htrans hmr.symm hmin_eq.symm hmax_eq.symm hmr.symm Qd hNd
                  (fun Q'' hNQ'' => hRed Q'' hNQ'' hlt_max hlt12)))
          · have h30 : r3 ≤ r0 := by omega
            have hmr : max r0 r3 = r0 := Nat.max_eq_left h30
            exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd h30 (by omega) (by omega) (fun Q' hNQ' =>
                htrans hmr.symm hmin_eq.symm hmax_eq.symm hmr.symm Q' hNQ'
                  (fun Q'' hNQ'' => hRed Q'' hNQ'' hlt_max hlt12)))
  | 2 =>
    have h01 : r0 ≤ r1 := hinc 0 1 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h12 : r1 ≤ r2 := hinc 1 2 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    have h32 : r3 ≤ r2 := hdec 2 3 (by dsimp [Fin.le_def]; omega) (by dsimp [Fin.le_def]; omega)
    by_cases h13 : r1 ≤ r3
    · exact hpad_eq01 P hNMP h01 h12 h13 (hU_of_peak2 r1 r1 r2 r3 (Nat.le_refl _) h12 h32)
    · by_cases h01_eq : r0 = r1
      · exact htrans h01_eq rfl rfl rfl P hNMP (fun Q' hNQ' =>
          rank3_contract_01_eq Q' hNQ' (hU_of_peak2 r1 r1 r2 r3 (Nat.le_refl _) h12 h32) hWang)
      · have hlt_max : max r0 r3 < min r1 r2 := by omega
        have hmin_eq : min r1 r2 = r1 := Nat.min_eq_left h12
        have hmax_eq : max r1 r2 = r2 := Nat.max_eq_right h12
        by_cases h12_eq : r1 = r2
        · by_cases h03 : r0 ≤ r3
          · exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              htrans rfl h12_eq rfl rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega)))
          · exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd (by omega) (by omega) (by omega) (fun Q' hNQ' =>
                htrans rfl rfl h12_eq rfl Q' hNQ' (fun Q'' hNQ'' => hsym_eq Q'' hNQ'' (by omega))))
        · have hlt12 : min r1 r2 < max r1 r2 := by omega
          by_cases h03 : r0 ≤ r3
          · have hmr : max r0 r3 = r3 := Nat.max_eq_right h03
            exact rank3_pad_bottom P hNMP h03 (by omega) (by omega) (fun Q' hNQ' =>
              htrans hmr.symm hmin_eq.symm hmax_eq.symm hmr.symm Q' hNQ'
                (fun Q'' hNQ'' => hRed Q'' hNQ'' hlt_max hlt12))
          · have h30 : r3 ≤ r0 := by omega
            have hmr : max r0 r3 = r0 := Nat.max_eq_left h30
            exact rank3_dual_nest P hNMP (fun Pd hNd =>
              rank3_pad_bottom Pd hNd h30 (by omega) (by omega) (fun Q' hNQ' =>
                rank3_dual_nest Q' hNQ' (fun Qd hNd2 =>
                  htrans hmr.symm hmin_eq.symm hmax_eq.symm hmr.symm Qd hNd2
                    (fun Q'' hNQ'' => hRed Q'' hNQ'' hlt_max hlt12))))

/-- Helper: `r0 ≤ 8 ∨ r2 ≤ 14` on reduced `NM(r0, r1, r2, r0)` (`r0 < r1 < r2`). -/
theorem cor_N012_finite_reduced {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (hbound : r0 ≤ 8 ∨ r2 ≤ 14)
    (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  let k := r1 / r0
  let t := r1 % r0
  have hdiv : r0 * k + t = r1 := Nat.div_add_mod r1 r0
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hr0
  have ht_lt : t < r0 := Nat.mod_lt r1 hr0
  by_cases hA : r2 ≥ (k + 1) * (r0 - 1)
  · exact cor_N012_ab P hNMP hr01 hr12 (Or.inl hA)
  · by_cases hH1 : r1 = r0 + 1
    · exact hHLS.apply P hNMP hr01 hr12 (Or.inr (Or.inl hH1))
    · by_cases hH2 : r2 - r1 ≤ k
      · apply hHLS.apply P hNMP hr01 hr12; apply Or.inl
        have hceil : k + 1 ≤ (r2 + r0 - 1) / r0 := by
          rw [Nat.le_div_iff_mul_le hr0]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k r0]; omega
        omega
      · by_cases hN123 : t * (r0 - t) < r1
        · exact thm_N123 P hNMP hr01 hr12 hN123
        · -- Show `k = 1`!
          have hk1 : k = 1 := by
            apply Classical.byContradiction; intro hne
            have hk2 : 2 ≤ k := by omega
            have hr0_le8 : r0 ≤ 8 := by
              rcases hbound with h8 | h14
              · exact h8
              · have : 2 * r0 ≤ r0 * k := by rw [Nat.mul_comm r0 k]; exact Nat.mul_le_mul_right r0 hk2
                omega
            have hquad_le : t * (r0 - t) ≤ 2 * r0 := by
              by_cases ht2 : t ≤ 2
              · have := Nat.mul_le_mul_right (r0 - t) ht2; omega
              · by_cases hrt2 : r0 - t ≤ 2
                · have := Nat.mul_le_mul_left t hrt2; omega
                · have hcases : (r0 = 6 ∧ t = 3) ∨ (r0 = 7 ∧ t = 3) ∨ (r0 = 7 ∧ t = 4) ∨
                      (r0 = 8 ∧ t = 3) ∨ (r0 = 8 ∧ t = 4) ∨ (r0 = 8 ∧ t = 5) := by omega
                  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    (rw [h1, h2]; omega)
            have hr1_ge : 2 * r0 + t ≤ r1 := by
              have : 2 * r0 ≤ r0 * k := by rw [Nat.mul_comm r0 k]; exact Nat.mul_le_mul_right r0 hk2
              omega
            by_cases ht0 : t = 0
            · rw [ht0, Nat.zero_mul] at hN123; omega
            · omega
          -- Now `k = 1`, `r0 + 2 ≤ r1`, `r1 + 2 ≤ r2 ≤ 2 * r0 - 3`, so `7 ≤ r0 ≤ 10`, `r2 ≤ 14`!
          have h8 := GriggsBalancedFlow.stageB_cor23_r0_le_8_and_r2_le_14
          rcases h8 with ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
          have hr2_ub : r2 ≤ 2 * r0 - 3 := by
            have hA' : (k + 1) * (r0 - 1) > r2 := by omega
            rw [hk1] at hA'; omega
          have hr1_lb : r0 + 2 ≤ r1 := by omega
          have hr2_lb : r1 + 2 ≤ r2 := by omega
          have hr0_vals : r0 = 7 ∨ r0 = 8 ∨ r0 = 9 ∨ r0 = 10 := by
            rcases hbound with h8b | h14b <;> omega
          rcases hr0_vals with rfl | rfl | rfl | rfl
          · have h12 : r1 = 9 ∧ r2 = 11 := by omega
            rcases h12 with ⟨rfl, rfl⟩
            exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 7 9 11 e1)))
          · have h12 : (r1 = 10 ∧ r2 = 12) ∨ (r1 = 10 ∧ r2 = 13) ∨ (r1 = 11 ∧ r2 = 13) := by omega
            rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 8 10 12 e2)))
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 8 10 13 e3)))
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 8 11 13 e4)))
          · have h12 : (r1 = 11 ∧ r2 = 13) ∨ (r1 = 11 ∧ r2 = 14) ∨ (r1 = 12 ∧ r2 = 14) := by
              rcases hbound with h8b | h14b <;> omega
            rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 9 11 13 e5)))
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 9 11 14 e6)))
            · exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 9 12 14 e7)))
          · have h12 : r1 = 12 ∧ r2 = 14 := by rcases hbound with h8b | h14b <;> omega
            rcases h12 with ⟨rfl, rfl⟩
            exact hENSST.apply P hNMP hr01 hr12 (Or.inr (Or.inr (ensstC_sound 10 12 14 e8)))

/-- Final claim of Corollary 2 (`cor:N012`): every rank-unimodal rank-3 NMP poset
    `P ∈ NM(r0, r1, r2, r3)` with `max r0 r3 ≤ 8 ∨ max r1 r2 ≤ 14` is nested. -/
theorem cor_N012_finite {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r1 r2 r3))
    (hbound : max r0 r3 ≤ 8 ∨ max r1 r2 ≤ 14)
    (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp)
    (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    HasNesting P :=
  rank3_unimodal_reduce P hNMP hU hAG hWang (fun Q hNQ hlt1 hlt2 =>
    cor_N012_finite_reduced Q hNQ hlt1 hlt2 hbound hHLS hENSST)

/-- **Corollary 2 (`cor:N012`):** Combined statement of parts (a)–(b) and the finite bound
    `max r0 r3 ≤ 8 ∨ max r1 r2 ≤ 14`. -/
theorem cor_N012 (hAG : AndersonGriggsHyp) (hWang : WangRank2Hyp)
    (hHLS : HLS09Hyp) (hENSST : ENSST11Hyp) :
    (∀ {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0)),
      HasNMP P → r0 < r1 → r1 < r2 →
      (r2 ≥ (r1 / r0 + 1) * (r0 - 1) ∨
       (r2 ≥ (r2 / r1 + 1) * r0 ∧ (r2 % r0) * (r0 - r2 % r0) < r2)) →
      HasNesting P) ∧
    (∀ {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)),
      HasNMP P → IsRankUnimodal (rank3Vec r0 r1 r2 r3) →
      (max r0 r3 ≤ 8 ∨ max r1 r2 ≤ 14) →
      HasNesting P) :=
  ⟨fun P hNMP hr01 hr12 hcond => cor_N012_ab P hNMP hr01 hr12 hcond,
   fun P hNMP hU hbound => cor_N012_finite P hNMP hU hbound hAG hWang hHLS hENSST⟩

end Griggs
