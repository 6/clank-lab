import Energy

/-! One local identity permits arbitrarily many insertions.
The cut is after 24 entries. Only columns 16 through 23 of the
original low convolution straddle the cut. The high convolution
has already ended there. -/
namespace HJ.Bridge
noncomputable section
open Finset

def base (A B : Word) (x : Vec) (i : ℕ) : ℝ :=
  (low A x i)^2 - (low B x i)^2

def insertAt (m : ℕ) (W : Vec →ₗ[ℝ] Vec) : Vec →ₗ[ℝ] Vec where
  toFun x i := if i < 24 then x i else if i < 24+m then W x (i-24) else x (i-m)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> rfl
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> rfl

theorem before (m : ℕ) (W : Vec →ₗ[ℝ] Vec) (x : Vec) {i : ℕ} (h : i < 24) :
    insertAt m W x i = x i := by simp [insertAt, h]

theorem after (m : ℕ) (W : Vec →ₗ[ℝ] Vec) (x : Vec) {i j : ℕ}
    (hi : 24 ≤ i) (hj : j = i+m) : insertAt m W x j = x i := by
  simp [insertAt, hj, show ¬ i+m < 24 by omega, show ¬ i+m < 24+m by omega]

theorem inj (m : ℕ) (W : Vec →ₗ[ℝ] Vec) : Function.Injective (insertAt m W) := by
  intro x y h
  funext i
  by_cases hi : i < 24
  · rw [← before m W x hi, ← before m W y hi, h]
  · rw [← after m W x (i:=i) (j:=i+m) (by omega) rfl,
        ← after m W y (i:=i) (j:=i+m) (by omega) rfl, h]

variable {k : ℕ} (m : ℕ) (W : Vec →ₗ[ℝ] Vec) (A B R S : Word) (x : Vec)

theorem padded (hk : 56 ≤ k) (hx : pad (k+16) x) :
    pad (k+m+16) (insertAt m W x) := by
  intro j hj
  rw [after m W x (i:=j-m) (by omega) (by omega)]
  exact hx _ (by omega)

theorem high_zero (R : Word) (x : Vec) (hx : pad (k+16) x) {i : ℕ}
    (hi : 16 ≤ i) : high k R x i = 0 := by
  apply sum_eq_zero
  intro h _
  rw [hx (i+k+h) (by omega), mul_zero]

theorem away (hx : pad (k+16) x) {i : ℕ} (hi : 16 ≤ i) :
    term k A B R S x i = base A B x i := by
  simp only [term, base, high_zero _ x hx hi, add_zero]

theorem early (hk : 56 ≤ k) {i : ℕ} (hi : i < 16) :
    term (k+m) A B R S (insertAt m W x) i = term k A B R S x i := by
  have lo (P : Word) : low P (insertAt m W x) i = low P x i := by
    apply sum_congr rfl
    intro h hh
    have := mem_range.mp hh
    rw [before m W x (by omega)]
  have far (P : Word) : high (k+m) P (insertAt m W x) i = high k P x i := by
    apply sum_congr rfl
    intro h _
    rw [after m W x (i:=i+k+h) (by omega) (by omega)]
  simp only [term, lo, far]

theorem late (i : ℕ) :
    base A B (insertAt m W x) (16+(8+m)+i) = base A B x (16+8+i) := by
  have lo (P : Word) : low P (insertAt m W x) (16+(8+m)+i) = low P x (16+8+i) := by
    apply sum_congr rfl
    intro h _
    rw [after m W x (i:=16+8+i+h) (by omega) (by omega)]
  simp only [base, lo]

def localLaw (m : ℕ) (W : Vec →ₗ[ℝ] Vec) (A B : Word) (x : Vec) : Prop :=
  ∑ i ∈ range (8+m), base A B (insertAt m W x) (16+i) =
  ∑ i ∈ range 8, base A B x (16+i)

theorem parts (hx : pad (k+16) x) (r l : ℕ) (hlen : k+16 = 16+r+l) :
    energy k A B R S x =
      (∑ i ∈ range 16, term k A B R S x i) +
      (∑ i ∈ range r, base A B x (16+i)) +
      (∑ i ∈ range l, base A B x (16+r+i)) := by
  unfold energy
  rw [hlen, sum_range_add, sum_range_add]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i _
    exact away A B R S x hx (by omega)
  · apply sum_congr rfl
    intro i _
    exact away A B R S x hx (by omega)

theorem preserve (hk : 56 ≤ k) (hx : pad (k+16) x) (law : localLaw m W A B x) :
    energy (k+m) A B R S (insertAt m W x) = energy k A B R S x := by
  rw [parts A B R S _ (padded m W x hk hx) (8+m) (k-8) (by omega),
      parts A B R S x hx 8 (k-8) (by omega)]
  unfold localLaw at law
  rw [law]
  have e : ∑ i ∈ range 16, term (k+m) A B R S (insertAt m W x) i =
           ∑ i ∈ range 16, term k A B R S x i := by
    apply sum_congr rfl
    intro i hi
    exact early m W A B R S x hk (mem_range.mp hi)
  simp only [e, late]

def guarded (k : ℕ) (A B R S : Word) (G : Vec → Prop) : Prop :=
  ∃ F : (Fin 3 → ℝ) →ₗ[ℝ] Vec, Function.Injective F ∧
    ∀ v, pad (k+16) (F v) ∧ energy k A B R S (F v) ≤ 0 ∧ G (F v)

theorem propagate (G : Vec → Prop)
    (step : ∀ y, G y → localLaw m W A B y ∧ G (insertAt m W y))
    (hk : 56 ≤ k) (start : guarded k A B R S G) (t : ℕ) :
    guarded (k+t*m) A B R S G := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    obtain ⟨F, hi, hF⟩ := ih
    refine ⟨(insertAt m W).comp F, (inj m W).comp hi, ?_⟩
    intro v
    obtain ⟨hp, he, hg⟩ := hF v
    obtain ⟨law, hg'⟩ := step (F v) hg
    exact ⟨padded m W _ (by omega) hp,
      (preserve m W A B R S _ (by omega) hp law).le.trans he, hg'⟩

theorem transport (G : Vec → Prop)
    (step : ∀ y, G y → localLaw m W A B y ∧ G (insertAt m W y))
    (hk : 56 ≤ k) (start : guarded k A B R S G) (t : ℕ) :
    plane (k+t*m) A B R S := by
  obtain ⟨F, hi, hF⟩ := propagate m W A B R S G step hk start t
  exact ⟨F, hi, fun v => ⟨(hF v).1, (hF v).2.1⟩⟩

#print axioms transport
end
end HJ.Bridge
