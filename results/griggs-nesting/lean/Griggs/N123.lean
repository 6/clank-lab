import Griggs.Hall
import GriggsBalancedFlow

/-!
# The `N_123` Balanced-Flow Network and Theorem 4 (`thm:N123`)

Constructs the balanced-flow network `N_123` on `{s, t} ∪ L_1 ∪ L_2^in ∪ L_2^out ∪ L_3`,
proves `N123_exists` (Lemma 2(a) / `lem:matroid`(a)), and proves **Theorem 4 (`thm:N123`)**
from first principles with **zero external hypotheses**.
-/

namespace Griggs

open Classical

/-! ## Vertex type for `N_123` -/

inductive N123Node (r0 r1 r2 : Nat) where
  | s | t
  | v1 (u : Fin r1)
  | v2i (v : Fin r2)
  | v2o (v : Fin r2)
  | v3 (y : Fin r0)
  deriving DecidableEq

def n123Size (r0 r1 r2 : Nat) : Nat := 2 + r1 + r2 + r2 + r0

def n123Enc {r0 r1 r2 : Nat} : N123Node r0 r1 r2 → Fin (n123Size r0 r1 r2)
  | .s => ⟨0, by unfold n123Size; omega⟩
  | .t => ⟨1, by unfold n123Size; omega⟩
  | .v1 u => ⟨2 + u.val, by unfold n123Size; omega⟩
  | .v2i v => ⟨2 + r1 + v.val, by unfold n123Size; omega⟩
  | .v2o v => ⟨2 + r1 + r2 + v.val, by unfold n123Size; omega⟩
  | .v3 y => ⟨2 + r1 + r2 + r2 + y.val, by unfold n123Size; omega⟩

def n123Dec {r0 r1 r2 : Nat} (a : Fin (n123Size r0 r1 r2)) : N123Node r0 r1 r2 :=
  if h00 : a.val = 0 then .s
  else if h01 : a.val = 1 then .t
  else if h1 : a.val < 2 + r1 then .v1 ⟨a.val - 2, by omega⟩
  else if h2i : a.val < 2 + r1 + r2 then .v2i ⟨a.val - (2 + r1), by omega⟩
  else if h2o : a.val < 2 + r1 + r2 + r2 then .v2o ⟨a.val - (2 + r1 + r2), by omega⟩
  else .v3 ⟨a.val - (2 + r1 + r2 + r2), by have ha := a.isLt; unfold n123Size at ha; omega⟩

theorem n123Dec_enc {r0 r1 r2 : Nat} (x : N123Node r0 r1 r2) : n123Dec (n123Enc x) = x := by
  cases x with
  | s => rfl
  | t => rfl
  | v1 i =>
    unfold n123Enc n123Dec
    have h0 : ¬ (2 + i.val = 0) := by omega
    have h1 : ¬ (2 + i.val = 1) := by omega
    have h2 : 2 + i.val < 2 + r1 := by omega
    simp only [h0, h1, h2, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v2i i =>
    unfold n123Enc n123Dec
    have h0 : ¬ (2 + r1 + i.val = 0) := by omega
    have h1 : ¬ (2 + r1 + i.val = 1) := by omega
    have h2 : ¬ (2 + r1 + i.val < 2 + r1) := by omega
    have h3 : 2 + r1 + i.val < 2 + r1 + r2 := by omega
    simp only [h0, h1, h2, h3, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v2o i =>
    unfold n123Enc n123Dec
    have h0 : ¬ (2 + r1 + r2 + i.val = 0) := by omega
    have h1 : ¬ (2 + r1 + r2 + i.val = 1) := by omega
    have h2 : ¬ (2 + r1 + r2 + i.val < 2 + r1) := by omega
    have h3 : ¬ (2 + r1 + r2 + i.val < 2 + r1 + r2) := by omega
    have h4 : 2 + r1 + r2 + i.val < 2 + r1 + r2 + r2 := by omega
    simp only [h0, h1, h2, h3, h4, dite_false, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  | v3 i =>
    unfold n123Enc n123Dec
    have h0 : ¬ (2 + r1 + r2 + r2 + i.val = 0) := by omega
    have h1 : ¬ (2 + r1 + r2 + r2 + i.val = 1) := by omega
    have h2 : ¬ (2 + r1 + r2 + r2 + i.val < 2 + r1) := by omega
    have h3 : ¬ (2 + r1 + r2 + r2 + i.val < 2 + r1 + r2) := by omega
    have h4 : ¬ (2 + r1 + r2 + r2 + i.val < 2 + r1 + r2 + r2) := by omega
    simp only [h0, h1, h2, h3, h4, dite_false]; congr 1; exact Fin.ext (by dsimp; omega)

theorem n123Enc_dec {r0 r1 r2 : Nat} (a : Fin (n123Size r0 r1 r2)) : n123Enc (n123Dec a) = a := by
  unfold n123Dec
  split
  · next h => exact Fin.ext (by dsimp [n123Enc]; omega)
  · split
    · next h => exact Fin.ext (by dsimp [n123Enc]; omega)
    · split
      · exact Fin.ext (by dsimp [n123Enc]; omega)
      · split
        · exact Fin.ext (by dsimp [n123Enc]; omega)
        · split
          · exact Fin.ext (by dsimp [n123Enc]; omega)
          · exact Fin.ext (by dsimp [n123Enc]; omega)

theorem n123Sum_single {r0 r1 r2 : Nat} (g : Fin (n123Size r0 r1 r2) → Nat)
    (node : N123Node r0 r1 r2) (hzero : ∀ b, n123Dec b ≠ node → g b = 0) :
    sumFin g = g (n123Enc node) :=
  sumFin_eq_single g (n123Enc node) (fun b hb => hzero b (fun h => hb (by rw [← n123Enc_dec b, h])))

theorem n123Sum_layer {r0 r1 r2 len : Nat} (g : Fin (n123Size r0 r1 r2) → Nat)
    (ctor : Fin len → N123Node r0 r1 r2)
    (hctor_inj : ∀ i j, ctor i = ctor j → i = j)
    (hzero : ∀ b, (∀ i, n123Dec b ≠ ctor i) → g b = 0) :
    sumFin g = sumFin (fun i => g (n123Enc (ctor i))) := by
  let emb : Fin len → Fin (n123Size r0 r1 r2) := fun i => n123Enc (ctor i)
  have hinj : ∀ i j, emb i = emb j → i = j := fun i j h => by
    have := congrArg n123Dec h; simp only [emb, n123Dec_enc] at this; exact hctor_inj i j this
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro b
  by_cases hex : ∃ i, emb i = b
  · simp only [hex, ite_true]
  · simp only [hex, ite_false]
    exact hzero b (fun i h => hex ⟨i, by dsimp [emb]; rw [← h, n123Enc_dec]⟩)

/-! ## Lower and upper bounds on `N_123` -/

def n123LoN (r0 r1 r2 : Nat) : N123Node r0 r1 r2 → N123Node r0 r1 r2 → Nat
  | .s, .v1 _ => 1
  | .v3 _, .t => r1 / r0
  | .t, .s => r1
  | _, _ => 0

noncomputable def n123HiN {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)) :
    N123Node r3 r1 r2 → N123Node r3 r1 r2 → Nat
  | .s, .v1 _ => 1
  | .v1 u, .v2i v => if P.layer 1 2 u v then 1 else 0
  | .v2i v, .v2o v' => if v = v' then 1 else 0
  | .v2o v, .v3 y => if P.layer 2 3 v y then 1 else 0
  | .v3 _, .t => r1 / r3 + 1
  | .t, .s => r1
  | _, _ => 0

def n123Lo (r3 r1 r2 : Nat) (a b : Fin (n123Size r3 r1 r2)) : Nat :=
  n123LoN r3 r1 r2 (n123Dec a) (n123Dec b)

noncomputable def n123Hi {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (a b : Fin (n123Size r3 r1 r2)) : Nat :=
  n123HiN P (n123Dec a) (n123Dec b)

/-- An integral `N_123` balanced flow extracted as a matching `M : L_1 ↪ L_2` and
    assignment `pi : L_1 → L_3` with fiber sizes in `{⌊r1/r3⌋, ⌊r1/r3⌋ + 1}`. -/
structure N123Flow {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)) where
  M : Fin r1 → Fin r2
  pi : Fin r1 → Fin r3
  M_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂
  M_edge : ∀ u, P.layer 1 2 u (M u)
  pi_edge : ∀ u, P.layer 2 3 (M u) (pi u)
  fiber_lo : ∀ y, r1 / r3 ≤ cardPred r1 (fun u => pi u = y)
  fiber_hi : ∀ y, cardPred r1 (fun u => pi u = y) ≤ r1 / r3 + 1

/-- Big vertices of an `N_123` flow: those `y ∈ L_3` with fiber size `⌊r1/r3⌋ + 1`. -/
def N123Flow.bigSet {r0 r1 r2 r3 : Nat} {P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)}
    (F : N123Flow P) : Fin r3 → Prop :=
  fun y => cardPred r1 (fun u => F.pi u = y) = r1 / r3 + 1

theorem N123Flow.card_bigSet {r0 r1 r2 r3 : Nat} {P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)}
    (F : N123Flow P) (hr3 : 0 < r3) :
    cardPred r3 F.bigSet = r1 % r3 := by
  have hsum : sumFin (fun y : Fin r3 => cardPred r1 (fun u => F.pi u = y)) = r1 := by
    have h := sumFin_cardPred_fiber F.pi (fun _ => True)
    rw [cardPred_true r1] at h
    refine Eq.trans ?_ h; apply sumFin_congr; intro y; apply cardPred_congr; intro u; simp
  have hsplit : sumFin (fun y : Fin r3 => cardPred r1 (fun u => F.pi u = y)) =
      r3 * (r1 / r3) + cardPred r3 F.bigSet := by
    have hcon : sumFin (fun y : Fin r3 => cardPred r1 (fun u => F.pi u = y)) =
        sumFin (fun y : Fin r3 => r1 / r3 + if F.bigSet y then 1 else 0) := by
      apply sumFin_congr; intro y
      have hlo := F.fiber_lo y; have hhi := F.fiber_hi y
      by_cases hb : F.bigSet y
      · simp only [hb, ite_true]; exact hb
      · simp only [hb, ite_false]; dsimp [N123Flow.bigSet] at hb; omega
    rw [hcon, sumFin_add, sumFin_const]; rfl
  have hdiv := Nat.div_add_mod r1 r3
  have hmod := Nat.mod_lt r1 hr3
  omega

/-- Extract an `N123Flow P` from any integral circulation on `N_123`, recording both
    the exact unit-flow matching/partition edges and the sink capacities. -/
noncomputable def N123Flow.ofCirc {r0 r1 r2 r3 : Nat} {P : GradedPoset 3 (rank3Vec r0 r1 r2 r3)}
    (ic : IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P)) :
    { F : N123Flow P //
      (∀ u, ic.F (n123Enc (.v1 u)) (n123Enc (.v2i (F.M u))) = 1) ∧
      (∀ u, ic.F (n123Enc (.v2o (F.M u))) (n123Enc (.v3 (F.pi u))) = 1) ∧
      (∀ y, cardPred r1 (fun u => F.pi u = y) = ic.F (n123Enc (.v3 y)) (n123Enc .t)) } := by
  let G : N123Node r3 r1 r2 → N123Node r3 r1 r2 → Nat := fun a b => ic.F (n123Enc a) (n123Enc b)
  have hG_zero : ∀ a b, n123HiN P (n123Dec a) (n123Dec b) = 0 → ic.F a b = 0 := fun a b h => by
    have := ic.hi a b; dsimp [n123Hi] at this; omega
  have hG_s1 : ∀ u, G .s (.v1 u) = 1 := fun u => by
    have h1 := ic.lo (n123Enc .s) (n123Enc (.v1 u)); have h2 := ic.hi (n123Enc .s) (n123Enc (.v1 u))
    simp only [n123Lo, n123Hi, n123Dec_enc, n123LoN, n123HiN] at h1 h2; dsimp [G]; omega
  have hG_3t : ∀ y, r1 / r3 ≤ G (.v3 y) .t ∧ G (.v3 y) .t ≤ r1 / r3 + 1 := fun y => by
    have h1 := ic.lo (n123Enc (.v3 y)) (n123Enc .t); have h2 := ic.hi (n123Enc (.v3 y)) (n123Enc .t)
    simp only [n123Lo, n123Hi, n123Dec_enc, n123LoN, n123HiN] at h1 h2; exact ⟨h1, h2⟩
  have hG_2io_le1 : ∀ v, G (.v2i v) (.v2o v) ≤ 1 := fun v => by
    have h2 := ic.hi (n123Enc (.v2i v)) (n123Enc (.v2o v))
    simp only [n123Hi, n123Dec_enc, n123HiN, ite_true] at h2; exact h2
  have hcons_v1 : ∀ u, sumFin (fun v => G (.v1 u) (.v2i v)) = 1 := fun u => by
    have hc := ic.cons (n123Enc (.v1 u))
    rw [n123Sum_layer _ N123Node.v2i (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    rw [n123Sum_single _ .s (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      exact (hb hdb).elim))] at hc
    have := hG_s1 u; dsimp [G] at this ⊢; omega
  have hcons_v2i : ∀ v, G (.v2i v) (.v2o v) = sumFin (fun u => G (.v1 u) (.v2i v)) := fun v => by
    have hc := ic.cons (n123Enc (.v2i v))
    rw [n123Sum_single _ (.v2o v) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i v'; dsimp [n123HiN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    rw [n123Sum_layer _ N123Node.v1 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i u; exact (hb u hdb).elim))] at hc
    exact hc
  have hcons_v2o : ∀ v, sumFin (fun y => G (.v2o v) (.v3 y)) = G (.v2i v) (.v2o v) := fun v => by
    have hc := ic.cons (n123Enc (.v2o v))
    rw [n123Sum_layer _ N123Node.v3 (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i y; exact (hb y hdb).elim))] at hc
    rw [n123Sum_single _ (.v2i v) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i v'; dsimp [n123HiN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false]))] at hc
    exact hc
  have hcons_v3 : ∀ y, G (.v3 y) .t = sumFin (fun v => G (.v2o v) (.v3 y)) := fun y => by
    have hc := ic.cons (n123Enc (.v3 y))
    rw [n123Sum_single _ .t (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      exact (hb hdb).elim))] at hc
    rw [n123Sum_layer _ N123Node.v2o (fun _ _ h => by cases h; rfl) (fun b hb => hG_zero _ _ (by
      rw [n123Dec_enc]; cases hdb : n123Dec b <;> try rfl
      rename_i v; exact (hb v hdb).elim))] at hc
    exact hc
  have hex_M : ∀ u : Fin r1, ∃ v : Fin r2, G (.v1 u) (.v2i v) = 1 ∧ ∀ v', v' ≠ v → G (.v1 u) (.v2i v') = 0 :=
    fun u => exists_unique_of_sumFin_eq_one _ (hcons_v1 u)
  let M : Fin r1 → Fin r2 := fun u => Classical.choose (hex_M u)
  have hM_spec : ∀ u, G (.v1 u) (.v2i (M u)) = 1 ∧ ∀ v', v' ≠ M u → G (.v1 u) (.v2i v') = 0 :=
    fun u => Classical.choose_spec (hex_M u)
  have hM_inj : ∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂ := by
    intro u₁ u₂ heq
    apply Classical.byContradiction; intro hne
    have hsum_le : sumFin (fun u => G (.v1 u) (.v2i (M u₁))) ≤ 1 := by
      rw [← hcons_v2i (M u₁)]; exact hG_2io_le1 (M u₁)
    have hu := sumFin_update (fun u => G (.v1 u) (.v2i (M u₁))) u₁ 0
    have h2 := sumFin_single_le (fun u => if u = u₁ then 0 else G (.v1 u) (.v2i (M u₁))) u₂
    have hne2 : u₂ ≠ u₁ := fun h => hne h.symm
    simp only [hne2, ite_false] at h2
    have hf1 := (hM_spec u₁).1
    have hf2 : G (.v1 u₂) (.v2i (M u₁)) = 1 := heq ▸ (hM_spec u₂).1
    omega
  have hM_edge : ∀ u, P.layer 1 2 u (M u) := fun u => by
    have h2 := ic.hi (n123Enc (.v1 u)) (n123Enc (.v2i (M u)))
    simp only [n123Hi, n123Dec_enc, n123HiN] at h2
    have hf1 := (hM_spec u).1; dsimp [G] at hf1
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; omega
  have h2io_at_M : ∀ u, G (.v2i (M u)) (.v2o (M u)) = 1 := fun u => by
    have h1 := sumFin_single_le (fun u' => G (.v1 u') (.v2i (M u))) u
    rw [(hM_spec u).1, ← hcons_v2i (M u)] at h1
    have h2 := hG_2io_le1 (M u); omega
  have hex_pi : ∀ u : Fin r1, ∃ y : Fin r3, G (.v2o (M u)) (.v3 y) = 1 ∧ ∀ y', y' ≠ y → G (.v2o (M u)) (.v3 y') = 0 :=
    fun u => exists_unique_of_sumFin_eq_one _ (by rw [hcons_v2o (M u), h2io_at_M u])
  let pi : Fin r1 → Fin r3 := fun u => Classical.choose (hex_pi u)
  have hpi_spec : ∀ u, G (.v2o (M u)) (.v3 (pi u)) = 1 ∧ ∀ y', y' ≠ pi u → G (.v2o (M u)) (.v3 y') = 0 :=
    fun u => Classical.choose_spec (hex_pi u)
  have hpi_edge : ∀ u, P.layer 2 3 (M u) (pi u) := fun u => by
    have h2 := ic.hi (n123Enc (.v2o (M u))) (n123Enc (.v3 (pi u)))
    simp only [n123Hi, n123Dec_enc, n123HiN] at h2
    have hf1 := (hpi_spec u).1; dsimp [G] at hf1
    apply Classical.byContradiction; intro hne; simp only [hne, ite_false] at h2; omega
  have hfiber_eq : ∀ y : Fin r3, cardPred r1 (fun u => pi u = y) = G (.v3 y) .t := fun y => by
    rw [hcons_v3 y]
    have hinj := sumFin_injection M hM_inj (fun v => G (.v2o v) (.v3 y))
    have h1 : cardPred r1 (fun u => pi u = y) = sumFin (fun u => G (.v2o (M u)) (.v3 y)) := by
      unfold cardPred; apply sumFin_congr; intro u
      by_cases hy : pi u = y
      · simp only [hy, ite_true]; exact (hy ▸ (hpi_spec u).1).symm
      · simp only [hy, ite_false]; exact ((hpi_spec u).2 y (fun h => hy h.symm)).symm
    rw [h1, hinj]; apply sumFin_congr; intro v
    by_cases hv : ∃ u, M u = v
    · simp only [hv, ite_true]
    · simp only [hv, ite_false]
      have hsum1 : sumFin (fun u => G (.v1 u) (.v2i v)) = 0 :=
        (sumFin_eq_zero_iff _).mpr (fun u => (hM_spec u).2 v (fun h => hv ⟨u, h.symm⟩))
      have h2i : G (.v2i v) (.v2o v) = 0 := by rw [hcons_v2i v, hsum1]
      have h2o : sumFin (fun y' => G (.v2o v) (.v3 y')) = 0 := by rw [hcons_v2o v, h2i]
      exact ((sumFin_eq_zero_iff _).mp h2o y).symm
  refine ⟨⟨M, pi, hM_inj, hM_edge, hpi_edge,
    fun y => by rw [hfiber_eq y]; exact (hG_3t y).1,
    fun y => by rw [hfiber_eq y]; exact (hG_3t y).2⟩,
    fun u => (hM_spec u).1, fun u => (hpi_spec u).1, hfiber_eq⟩

/-- **Existence of an `N_123` circulation (Lemma 2(a) / `lem:matroid`(a)):**
    Uses `uniform_nmp_flow` and `hoffman_circulation` (zero external hypotheses). -/
theorem N123_exists_circ {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (_hr31 : r3 < r1) (hr12 : r1 < r2) :
    Nonempty (IntCirc (n123Size r3 r1 r2) (n123Lo r3 r1 r2) (n123Hi P)) := by
  have hr3 : 0 < r3 := P.pos 3
  have hr1 : 0 < r1 := P.pos 1
  have hr2 : 0 < r2 := P.pos 2
  rcases uniform_nmp_flow hr1 hr2 (P.layer 1 2) (hNMP.layer_nmp (by decide)) with
    ⟨w12, hw12_supp, hw12_row, hw12_col⟩
  rcases uniform_nmp_flow hr2 hr3 (P.layer 2 3) (hNMP.layer_nmp (by decide)) with
    ⟨w23, hw23_supp, hw23_row, hw23_col⟩
  let M := r3 * r2
  have hM : 0 < M := Nat.mul_pos hr3 hr2
  let fN : N123Node r3 r1 r2 → N123Node r3 r1 r2 → Nat
    | .s, .v1 _ => M
    | .v1 u, .v2i v => r3 * w12 u v
    | .v2i v, .v2o v' => if v = v' then r3 * r1 else 0
    | .v2o v, .v3 y => r1 * w23 v y
    | .v3 _, .t => r1 * r2
    | .t, .s => M * r1
    | _, _ => 0
  let f : Fin (n123Size r3 r1 r2) → Fin (n123Size r3 r1 r2) → Nat := fun a b => fN (n123Dec a) (n123Dec b)
  have hlo : ∀ a b, M * n123Lo r3 r1 r2 a b ≤ f a b := by
    intro a b; dsimp [n123Lo, f]
    cases n123Dec a <;> cases n123Dec b <;> dsimp [n123LoN, fN] <;> try exact Nat.zero_le _
    · rw [Nat.mul_one]; exact Nat.le_refl _
    · exact Nat.le_refl _
    · have h1 : r3 * (r1 / r3) ≤ r1 := Nat.mul_div_le r1 r3
      have h2 := Nat.mul_le_mul_right r2 h1
      dsimp [M]
      have h3 : r3 * r2 * (r1 / r3) = r3 * (r1 / r3) * r2 := by
        rw [Nat.mul_assoc, Nat.mul_comm r2 (r1 / r3), ← Nat.mul_assoc]
      omega
  have hhi : ∀ a b, f a b ≤ M * n123Hi P a b := by
    intro a b; dsimp [n123Hi, f]
    cases n123Dec a <;> cases n123Dec b <;> dsimp [n123HiN, fN] <;> try exact Nat.zero_le _
    · rw [Nat.mul_one]; exact Nat.le_refl _
    · exact Nat.le_refl _
    · rename_i u v
      by_cases he : P.layer 1 2 u v
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : w12 u v ≤ r1 := by
          have := sumFin_single_le (fun u' => w12 u' v) u; rw [hw12_col v] at this; exact this
        exact Nat.mul_le_mul_left r3 (Nat.le_trans hwle (by omega))
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w12 u v = 0 := Classical.byContradiction (fun hnz => he (hw12_supp u v (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · split
      · rw [Nat.mul_one]; exact Nat.mul_le_mul_left r3 (by omega)
      · exact Nat.le_refl 0
    · rename_i v y
      by_cases he : P.layer 2 3 v y
      · simp only [he, ite_true, Nat.mul_one]
        have hwle : w23 v y ≤ r3 := by
          have := sumFin_single_le (fun y' => w23 v y') y; rw [hw23_row v] at this; exact this
        have h1 : r1 * w23 v y ≤ r1 * r3 := Nat.mul_le_mul_left r1 hwle
        have h2 : r1 * r3 ≤ r2 * r3 := Nat.mul_le_mul_right r3 (by omega)
        dsimp [M]; rw [Nat.mul_comm r3 r2]; omega
      · simp only [he, ite_false, Nat.mul_zero]
        have hw0 : w23 v y = 0 := Classical.byContradiction (fun hnz => he (hw23_supp v y (Nat.pos_of_ne_zero hnz)))
        rw [hw0, Nat.mul_zero]; exact Nat.le_refl 0
    · have h1 : r1 ≤ r3 * (r1 / r3 + 1) := by
        have := Nat.div_add_mod r1 r3; have := Nat.mod_lt r1 hr3
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 := Nat.mul_le_mul_right r2 h1
      dsimp [M]
      have h3 : r3 * r2 * (r1 / r3 + 1) = r3 * (r1 / r3 + 1) * r2 := by
        rw [Nat.mul_assoc, Nat.mul_comm r2 (r1 / r3 + 1), ← Nat.mul_assoc]
      omega
  have hcons : ∀ a : Fin (n123Size r3 r1 r2), sumFin (fun b => f a b) = sumFin (fun b => f b a) := by
    intro a
    cases ha : n123Dec a with
    | s =>
      have hout : sumFin (fun b => f a b) = r1 * M := by
        rw [n123Sum_layer _ N123Node.v1 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; exact sumFin_const r1 M
      have hin : sumFin (fun b => f b a) = M * r1 := by
        rw [n123Sum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]
      rw [hout, hin, Nat.mul_comm]
    | t =>
      have hout : sumFin (fun b => f a b) = M * r1 := by
        rw [n123Sum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]
      have hin : sumFin (fun b => f b a) = r3 * (r1 * r2) := by
        rw [n123Sum_layer _ N123Node.v3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; exact sumFin_const r3 (r1 * r2)
      rw [hout, hin]; dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm r2 r1]
    | v1 u =>
      have hout : sumFin (fun b => f a b) = r3 * r2 := by
        rw [n123Sum_layer _ N123Node.v2i (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; rw [sumFin_mul_left, hw12_row u]
      have hin : sumFin (fun b => f b a) = M := by
        rw [n123Sum_single _ .s (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]
      rw [hout, hin]
    | v2i v =>
      have hout : sumFin (fun b => f a b) = r3 * r1 := by
        rw [n123Sum_single _ (.v2o v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v ≠ v' := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, n123Dec_enc, fN, ite_true]
      have hin : sumFin (fun b => f b a) = r3 * r1 := by
        rw [n123Sum_layer _ N123Node.v1 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i u; exact (hb u hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; rw [sumFin_mul_left, hw12_col v]
      rw [hout, hin]
    | v2o v =>
      have hout : sumFin (fun b => f a b) = r1 * r3 := by
        rw [n123Sum_layer _ N123Node.v3 (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i y; exact (hb y hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; rw [sumFin_mul_left, hw23_row v]
      have hin : sumFin (fun b => f b a) = r3 * r1 := by
        rw [n123Sum_single _ (.v2i v) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i v'; dsimp [fN]; have hne : v' ≠ v := fun h => hb (by rw [hdb, h]); simp only [hne, ite_false])]
        simp only [f, ha, n123Dec_enc, fN, ite_true]
      rw [hout, hin, Nat.mul_comm]
    | v3 y =>
      have hout : sumFin (fun b => f a b) = r1 * r2 := by
        rw [n123Sum_single _ .t (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          exact (hb hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]
      have hin : sumFin (fun b => f b a) = r1 * r2 := by
        rw [n123Sum_layer _ N123Node.v2o (fun _ _ h => by cases h; rfl) (fun b hb => by
          dsimp [f]; rw [ha]; cases hdb : n123Dec b <;> try rfl
          rename_i v; exact (hb v hdb).elim)]
        simp only [f, ha, n123Dec_enc, fN]; rw [sumFin_mul_left, hw23_col y]
      rw [hout, hin]
  exact hoffman_circulation hM (by unfold n123Size; omega) ⟨f, hlo, hhi, hcons⟩

/-- Existence of an `N123Flow` on any `P ∈ NM(r0, r1, r2, r3)` with `r3 < r1 < r2`. -/
theorem N123_exists {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr31 : r3 < r1) (hr12 : r1 < r2) :
    Nonempty (N123Flow P) := by
  rcases N123_exists_circ P hNMP hr31 hr12 with ⟨ic⟩
  exact ⟨(N123Flow.ofCirc ic).1⟩

/-! ## Theorem 4 (`thm:N123`) -/

/-- **Theorem 4 (`thm:N123`):** Let `P ∈ NM(r0, r1, r2, r0)` with `r0 < r1 < r2` and
    `r1 = k * r0 + t` (`k = r1 / r0`, `t = r1 % r0`). If `t * (r0 - t) < r1`, then `P` is nested.
    Proved from first principles with zero external hypotheses. -/
theorem thm_N123 {r0 r1 r2 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r0))
    (hNMP : HasNMP P) (hr01 : r0 < r1) (hr12 : r1 < r2)
    (ht : (r1 % r0) * (r0 - r1 % r0) < r1) :
    HasNesting P := by
  have hr0 : 0 < r0 := P.pos 0
  rcases N123_exists P hNMP hr01 hr12 with ⟨F⟩
  let k := r1 / r0
  let t := r1 % r0
  have hdiv : r1 = k * r0 + t := by have := Nat.div_add_mod r1 r0; rw [Nat.mul_comm] at this; exact this.symm
  have ht_lt : t < r0 := Nat.mod_lt r1 hr0
  have hbig_card : cardPred r0 F.bigSet = t := F.card_bigSet hr0
  -- Build auxiliary bipartite graph `HF` between `L_0` and `L_3`
  let HF : BipGraph r0 r0 := fun x y => ∃ u : Fin r1, P.layer 0 1 x u ∧ F.pi u = y
  have hHall : ∀ S : Fin r0 → Prop, cardPred r0 S ≤ cardPred r0 (bipNbhd HF S) := by
    intro S
    let s := cardPred r0 S
    let J := bipNbhd HF S
    let j := cardPred r0 J
    change s ≤ j
    by_cases hs0 : s = 0
    · omega
    · apply Classical.byContradiction; intro hlt
      have hjs : j ≤ s - 1 := by omega
      have hs_pos : 1 ≤ s := by omega
      -- Every `u ∈ Γ_{01}(S)` has `F.pi u ∈ J`
      have hsub : cardPred r1 (bipNbhd (P.layer 0 1) S) ≤
          cardPred r1 (fun u : Fin r1 => J (F.pi u)) :=
        cardPred_mono _ _ (fun u ⟨x, hxS, hxu⟩ => ⟨x, hxS, u, hxu, rfl⟩)
      -- Count `{u | J (F.pi u)}` by fibers over `y ∈ J`
      have hfib : cardPred r1 (fun u : Fin r1 => J (F.pi u)) =
          sumFin (fun y : Fin r0 => if J y then cardPred r1 (fun u => F.pi u = y) else 0) := by
        have h := sumFin_cardPred_fiber F.pi (fun u => J (F.pi u))
        rw [← h]; apply sumFin_congr; intro y
        by_cases hy : J y
        · simp only [hy, ite_true]; apply cardPred_congr; intro u
          constructor
          · rintro ⟨_, heq⟩; exact heq
          · intro heq; exact ⟨heq ▸ hy, heq⟩
        · simp only [hy, ite_false]
          exact (cardPred_eq_zero_iff _).mpr (fun u ⟨hJ, heq⟩ => hy (heq ▸ hJ))
      have hub_fib : sumFin (fun y : Fin r0 => if J y then cardPred r1 (fun u => F.pi u = y) else 0) ≤
          k * j + min j t := by
        have hle1 : sumFin (fun y : Fin r0 => if J y then cardPred r1 (fun u => F.pi u = y) else 0) ≤
            sumFin (fun y : Fin r0 => (if J y then k else 0) + (if J y ∧ F.bigSet y then 1 else 0)) := by
          apply sumFin_le; intro y
          by_cases hy : J y
          · simp only [hy, ite_true, true_and]
            have hhi := F.fiber_hi y
            by_cases hb : F.bigSet y
            · simp only [hb, ite_true]; exact hhi
            · simp only [hb, ite_false]; dsimp [N123Flow.bigSet] at hb; dsimp [k]; omega
          · simp only [hy, ite_false, false_and, Nat.add_zero]; exact Nat.le_refl 0
        rw [sumFin_add] at hle1
        have hpart1 : sumFin (fun y : Fin r0 => if J y then k else 0) = k * j := by
          have := sumFin_mul_left k (fun y : Fin r0 => if J y then 1 else 0)
          have heq : (fun y : Fin r0 => if J y then k else 0) = fun y => k * (if J y then 1 else 0) := by
            funext y; split <;> simp
          rw [heq, this]; rfl
        have hpart2 : cardPred r0 (fun y => J y ∧ F.bigSet y) ≤ min j t := by
          have h1 : cardPred r0 (fun y => J y ∧ F.bigSet y) ≤ j := cardPred_mono _ _ (fun _ h => h.1)
          have h2 : cardPred r0 (fun y => J y ∧ F.bigSet y) ≤ t := by
            rw [← hbig_card]; exact cardPred_mono _ _ (fun _ h => h.2)
          omega
        have hpart2_eq : sumFin (fun y : Fin r0 => if J y ∧ F.bigSet y then 1 else 0) =
            cardPred r0 (fun y => J y ∧ F.bigSet y) := by
          unfold cardPred; apply sumFin_congr; intro y
          by_cases h : J y ∧ F.bigSet y <;> simp [h]
        omega
      have hmin_mono : k * j + min j t ≤ k * (s - 1) + min (s - 1) t := by
        have := Nat.mul_le_mul_left k hjs; omega
      -- NMP on `(0, 1)`: `r1 * s ≤ r0 * |Γ_{01}(S)|`
      have hnmp01 := hNMP.layer_nmp (i := 0) (j := 1) (by decide) S
      dsimp [rank3Vec] at hnmp01
      have hcomb : r1 * s ≤ r0 * (k * (s - 1) + min (s - 1) t) := by
        have hcard_le : cardPred r1 (bipNbhd (P.layer 0 1) S) ≤ k * (s - 1) + min (s - 1) t := by omega
        exact Nat.le_trans hnmp01 (Nat.mul_le_mul_left r0 hcard_le)
      have hstrict := GriggsBalancedFlow.thm1_hall_ineq r0 k t s ht_lt hs_pos (hdiv ▸ ht)
      rw [← hdiv] at hstrict
      omega
  rcases hall_marriage HF hHall with ⟨yOf, hy_inj, hy_edge⟩
  let uOf : Fin r0 → Fin r1 := fun x => Classical.choose (hy_edge x)
  have hu_spec : ∀ x, P.layer 0 1 x (uOf x) ∧ F.pi (uOf x) = yOf x := fun x => Classical.choose_spec (hy_edge x)
  have hu_inj : ∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂ := fun x₁ x₂ heq => by
    apply hy_inj
    rw [← (hu_spec x₁).2, ← (hu_spec x₂).2, heq]
  exact HasNesting.of_rank3_fourchains_and_matching uOf yOf F.M hu_inj hy_inj F.M_inj
    (fun x => (hu_spec x).1) F.M_edge (fun x => (hu_spec x).2 ▸ F.pi_edge (uOf x))

end Griggs
