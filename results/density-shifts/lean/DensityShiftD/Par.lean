import DensityShiftD.Lattice
import DensityShiftD.Boxes
import DensityShiftD.Switch

/-!
# Sizes, the set of switches, and the two counting lemmas
-/

namespace DensityShiftD

open Finset

/-- The integer parameters: `m` spacing, `w = ρE` window, `M = QE` period. -/
structure Par (d : ℕ) where
  m : ℕ
  ρ : ℕ
  Q : ℕ
  hd : 3 ≤ d
  hm : 3 ≤ m
  hρ : 1 ≤ ρ
  hQ : ρ < Q

namespace Par

variable {d : ℕ} (P : Par d)

def E : ℕ := modE d P.m
def w : ℕ := P.ρ * P.E
def M : ℕ := P.Q * P.E

lemma E_ge : 3 ≤ P.E := by
  unfold E modE
  have h1 : P.m ^ 1 ≤ P.m ^ d := Nat.pow_le_pow_right (by have := P.hm; omega)
    (by have := P.hd; omega)
  have := P.hm; rw [pow_one] at h1; omega

lemma E_pos : 0 < P.E := by have := P.E_ge; omega

lemma w_ge : 3 ≤ P.w := by
  have := P.E_ge; have := P.hρ; unfold w; nlinarith

lemma w_lt_M : P.w < P.M := Nat.mul_lt_mul_of_pos_right P.hQ P.E_pos

lemma M_pos : 0 < P.M := lt_trans (by have := P.w_ge; omega) P.w_lt_M

lemma M_div : P.M / P.E = P.Q := Nat.mul_div_cancel _ P.E_pos
lemma w_div : P.w / P.E = P.ρ := Nat.mul_div_cancel _ P.E_pos

/-- The period box. -/
def box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) P.M

/-- The corners of the switches. -/
def I : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Ico (0 : ℤ) (P.w - 1)).filter (Lam P.m)

variable {P}

lemma mem_box {z : Fin d → ℤ} : z ∈ P.box ↔ ∀ i, 0 ≤ z i ∧ z i < P.M := by
  simp only [box, Fintype.mem_piFinset, mem_Ico]

lemma mem_I {z : Fin d → ℤ} : z ∈ P.I ↔ (∀ i, 0 ≤ z i ∧ z i < P.w - 1) ∧ Lam P.m z := by
  simp only [I, mem_filter, Fintype.mem_piFinset, mem_Ico]

variable (P)

include P in
lemma exists_ne (i j : Fin d) : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  have h : ((univ : Finset (Fin d)) \ {i, j}).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.le_card_sdiff ({i, j} : Finset (Fin d)) univ
    have h2 := Finset.card_le_two (a := i) (b := j)
    have := P.hd
    rw [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨k, hk⟩ := h
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hk
  exact ⟨k, hk⟩

/-- Lattice points of the period box with constraints `A l`. -/
lemma lam_box_le (A : Fin d → Finset ℤ) (a : Fin d → ℕ) (k : Fin d)
    (ha : ∀ l, l ≠ k → (A l).card ≤ a l ∨ P.M ≤ a l) :
    (P.box.filter (fun z => Lam P.m z ∧ ∀ l, z l ∈ A l)).card ≤
      (∏ l ∈ univ.erase k, a l) * P.Q := by
  classical
  let J : Fin d → Finset ℤ := fun l => if l = k then Ico (0 : ℤ) P.M else
    if (A l).card ≤ a l then A l else Ico (0 : ℤ) P.M
  have h1 : P.box.filter (fun z => Lam P.m z ∧ ∀ l, z l ∈ A l) ⊆
      (Fintype.piFinset J).filter (Lam P.m) := by
    intro z hz
    rw [mem_filter, mem_box] at hz
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun l => ?_, hz.2.1⟩
    simp only [J]
    split_ifs
    · exact mem_Ico.2 (hz.1 l)
    · exact hz.2.2 l
    · exact mem_Ico.2 (hz.1 l)
  refine (card_le_card h1).trans ((count_le J k P.Q fun r => ?_).trans ?_)
  · simp only [J, if_true]
    have := (line_count (m := P.m) k 0 r P.M).2.2 (Dvd.intro_left _ rfl)
    rw [zero_add] at this
    exact this.trans P.M_div.le
  · refine Nat.mul_le_mul_right _ (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_)
    intro l hl
    have hlk := Finset.ne_of_mem_erase hl
    simp only [J, if_neg hlk]
    split_ifs with h
    · exact h
    · rcases ha l hlk with h2 | h2
      · exact absurd h2 h
      · simpa using h2

/-- The cube `{0,1}^d`. -/
def cube01 (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => {0, 1}

lemma card_cube01 : (cube01 d).card = 2 ^ d := by
  unfold cube01; rw [Fintype.card_piFinset]; simp

lemma sw_mem_cube01 {β : Bool} {X z : Fin d → ℤ} (h : IsSw β X z) : z - X ∈ cube01 d := by
  unfold cube01
  rw [Fintype.mem_piFinset]
  intro i
  rcases h.1 i with h | h <;> simp [h]

/-- Switch cells with constraints `A l`. -/
lemma sw_box_le (S : Finset (Fin d → ℤ)) (β : (Fin d → ℤ) → Bool) (A : Fin d → Finset ℤ)
    (a : Fin d → ℕ) (k : Fin d) (ha : ∀ l, l ≠ k → (A l).card ≤ a l ∨ P.w ≤ a l)
    (hS : ∀ z ∈ S, ∀ l, z l ∈ A l) :
    ∑ X ∈ P.I, (S.filter (IsSw (β X) X)).card ≤
      2 ^ d * ((∏ l ∈ univ.erase k, a l) * P.ρ) := by
  classical
  have h1 : ∀ X, (S.filter (IsSw (β X) X)).card ≤
      ∑ δ ∈ cube01 d, if ∀ l, X l + δ l ∈ A l then 1 else 0 := by
    intro X
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn (fun z => z - X) ?_ ?_
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq] at hz ⊢
      exact ⟨sw_mem_cube01 hz.2, fun l => by
        have := hS z hz.1 l; simpa using this⟩
    · intro z _ z' _ h; simpa using h
  refine (Finset.sum_le_sum fun X _ => h1 X).trans ?_
  rw [Finset.sum_comm, ← card_cube01 (d := d), ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun δ _ => ?_
  rw [← Finset.card_filter]
  let J : Fin d → Finset ℤ := fun l => if l = k then Ico (0 : ℤ) P.w else
    if (A l).card ≤ a l then (A l).image (fun x => x - δ l) else Ico (0 : ℤ) P.w
  have h2 : P.I.filter (fun X => ∀ l, X l + δ l ∈ A l) ⊆
      (Fintype.piFinset J).filter (Lam P.m) := by
    intro z hz
    rw [mem_filter, mem_I] at hz
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun l => ?_, hz.1.2⟩
    have h3 := hz.1.1 l
    simp only [J]
    split_ifs
    · exact mem_Ico.2 (by omega)
    · exact mem_image.2 ⟨_, hz.2 l, by ring⟩
    · exact mem_Ico.2 (by omega)
  refine (card_le_card h2).trans ((count_le J k P.ρ fun r => ?_).trans ?_)
  · simp only [J, if_true]
    have := (line_count (m := P.m) k 0 r P.w).2.2 (Dvd.intro_left _ rfl)
    rw [zero_add] at this
    exact this.trans P.w_div.le
  · refine Nat.mul_le_mul_right _ (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_)
    intro l hl
    have hlk := Finset.ne_of_mem_erase hl
    simp only [J, if_neg hlk]
    split_ifs with h
    · exact card_image_le.trans h
    · rcases ha l hlk with h2 | h2
      · exact absurd h2 h
      · simpa using h2

/-- Products of the shape that occurs for one constrained coordinate. -/
lemma prod_one {i k : Fin d} (h : k ≠ i) (x y : ℕ) :
    ∏ l ∈ univ.erase k, (if l = i then x else y) = x * y ^ (d - 2) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ i⟩), if_pos rfl,
    Finset.prod_congr rfl (g := fun _ => y)
      (fun l hl => if_neg (Finset.ne_of_mem_erase hl)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ i⟩),
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  rfl

/-- The same for two constrained coordinates. -/
lemma prod_two {i j k : Fin d} (hij : i ≠ j) (h : k ≠ i) (h' : k ≠ j) (x x' y : ℕ) :
    ∏ l ∈ univ.erase k, (if l = i then x else if l = j then x' else y) =
      x * x' * y ^ (d - 3) := by
  have hi : i ∈ univ.erase k := Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ i⟩
  have hj : j ∈ (univ.erase k).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_erase.2 ⟨h'.symm, Finset.mem_univ j⟩⟩
  rw [← Finset.mul_prod_erase _ _ hi, if_pos rfl, ← Finset.mul_prod_erase _ _ hj,
    if_neg hij.symm, if_pos rfl,
    Finset.prod_congr rfl (g := fun _ => y) (fun l hl => by
      rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
        if_neg (Finset.ne_of_mem_erase hl)]), Finset.prod_const,
    Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, mul_assoc]
  rfl

end Par

end DensityShiftD
