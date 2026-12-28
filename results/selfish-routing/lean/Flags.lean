import Law

/-! Bounds for counts in overlapping windows of offsets. No
independence between different windows or different tests. -/
namespace Traffic.V2.Law
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} (P : Law α)

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma yes {p : Prop} (h : p) : flag p = 1 := by simp [flag, h]

@[simp] lemma no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag, h]

lemma nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> simp

def chance (p : α → Prop) := P.avg (fun a => flag (p a))

lemma chance_nn (p : α → Prop) : 0 ≤ P.chance p :=
  sum_nonneg fun a ha => mul_nonneg (P.prob a ha) (nn _)

lemma sub {p q : α → Prop} (h : ∀ a ∈ P.S, p a → q a) : P.chance p ≤ P.chance q := by
  apply P.mono
  intro a ha
  by_cases hp : p a
  · rw [yes hp, yes (h a ha hp)]
  · rw [no hp]
    exact nn _

lemma either (p q : α → Prop) :
    P.chance (fun a => p a ∨ q a) ≤ P.chance p + P.chance q := by
  unfold chance
  rw [← add]
  apply P.mono
  intro a _
  by_cases hp : p a <;> by_cases hq : q a <;> simp [flag, hp, hq]

theorem union (s : Finset ι) (p : ι → α → Prop) :
    P.chance (fun a => ∃ i ∈ s, p i a) ≤ ∑ i ∈ s, P.chance (p i) := by
  unfold chance
  rw [← linear]
  apply P.mono
  intro a _
  by_cases h : ∃ i ∈ s, p i a
  · rw [yes h]
    obtain ⟨i, hi, hp⟩ := h
    rw [← yes hp]
    exact single_le_sum (f := fun j => flag (p j a)) (fun j _ => nn _) hi
  · rw [no h]
    exact sum_nonneg fun _ _ => nn _

def hits (s : Finset ι) (p : α → Prop) (x : ι → α) : ℕ :=
  (s.filter (fun i => p (x i))).card

variable [Fintype ι] [DecidableEq ι]

lemma binomial (s : Finset ι) (p : α → Prop) (t : ℝ) :
    (P.iid ι).avg (fun x => t ^ hits s p x) =
      (1 + (t - 1) * P.chance p) ^ s.card := by
  let f (a : α) := 1 + (t - 1) * flag (p a)
  have hf (x : ι → α) : t ^ hits s p x = ∏ i ∈ s, f (x i) := by
    rw [hits, ← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hp : p (x i) <;> simp [f, flag, hp]
  simp_rw [hf]
  rw [window]
  unfold f chance
  rw [add, const, scale]

theorem many (s : Finset ι) (p : α → Prop) (J : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (P.iid ι).chance (fun x => J ≤ hits s p x) ≤
      (1 + (t - 1) * P.chance p) ^ s.card / t ^ J := by
  have ht' : 0 < t := by linarith
  rw [le_div_iff₀ (by positivity : 0 < t ^ J), mul_comm, chance, ← scale, ← binomial]
  apply mono
  intro x _
  by_cases hx : J ≤ hits s p x
  · rw [yes hx, mul_one]
    exact pow_le_pow_right₀ ht hx
  · rw [no hx, mul_zero]
    exact pow_nonneg ht'.le _

theorem few (s : Finset ι) (p : α → Prop) (J : ℕ) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
    (P.iid ι).chance (fun x => hits s p x ≤ J) ≤
      (1 + (t - 1) * P.chance p) ^ s.card / t ^ J := by
  rw [le_div_iff₀ (by positivity : 0 < t ^ J), mul_comm, chance, ← scale, ← binomial]
  apply mono
  intro x _
  by_cases hx : hits s p x ≤ J
  · rw [yes hx, mul_one]
    exact pow_le_pow_of_le_one ht.le hle hx
  · rw [no hx, mul_zero]
    exact pow_nonneg ht.le _

end
end Traffic.V2.Law

#print axioms Traffic.V2.Law.union
#print axioms Traffic.V2.Law.binomial
#print axioms Traffic.V2.Law.many
#print axioms Traffic.V2.Law.few
