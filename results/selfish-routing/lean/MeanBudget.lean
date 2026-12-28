import SortBudget

/-! Condition only the left hand side on good offsets. The probability
bounds on the exceptional positions may be unconditional. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw Law
noncomputable section

theorem rare {α : Type} {m : ℕ} (P : Law α)
    (S : α → Finset (Fin m)) {r : ℝ} (hr : ∀ i, P.chance (fun x => i ∈ S x) ≤ r)
    {f : Profile m} (hf : ∀ i, 0 ≤ f i) :
    P.avg (fun x => ∑ i ∈ S x, f i) ≤ r * ∑ i, f i := by
  have he (x : α) : (∑ i ∈ S x, f i) = ∑ i, f i * flag (i ∈ S x) := by
    classical
    simp [flag, mul_ite]
  simp_rw [he]
  rw [P.linear univ (fun i x => f i * flag (i ∈ S x)), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [P.scale, mul_comm r]
  exact mul_le_mul_of_nonneg_left (hr i) (hf _)

theorem rare_size {α : Type} {m : ℕ} (P : Law α)
    (S : α → Finset (Fin m)) {r : ℝ} (hr : ∀ i, P.chance (fun x => i ∈ S x) ≤ r) :
    P.avg (fun x => ((S x).card:ℝ)) ≤ r * m := by
  simpa using rare P S hr (f := fun _ => 1) (fun _ => zero_le_one)

lemma allow_nn {D m b U A e H : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hu : 0 ≤ U) (ha : 0 ≤ A) (he : 0 ≤ e) (hh : 0 ≤ H) :
    0 ≤ allowance D m b U A e H := by
  unfold allowance
  positivity

variable (d : Data) (Y : Prices d.g.m)

def offsets := d.P.iid (Fin d.g.m)
def spent (good : (Fin d.g.m → ℕ) → Prop) :=
  d.offsets.avg (fun x => flag (good x) * d.total_gain x Y)

theorem mean (good : (Fin d.g.m → ℕ) → Prop) (S : (Fin d.g.m → ℕ) → Finset (Fin d.g.m))
    {r A b : ℝ} (hr : ∀ i, d.offsets.chance (fun x => i ∈ S x) ≤ r)
    (ha : 0 ≤ A) (hb : 0 ≤ b)
    (f : Profile d.g.m) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ x ∈ d.offsets.S, good x → d.total_gain x Y ≤
       allowance d.T.D d.g.m b d.T.U A (S x).card (∑ i ∈ S x, f i)) :
    d.spent Y good ≤ allowance d.T.D d.g.m b d.T.U A (r*d.g.m) (r*∑ i, f i) := by
  let cost x := allowance d.T.D d.g.m b d.T.U A (S x).card (∑ i ∈ S x, f i)
  refine le_trans (b := d.offsets.avg cost) (d.offsets.mono ?_) ?_
  · intro x hx
    by_cases hg : good x
    · rw [yes hg, one_mul]
      exact h x hx hg
    · rw [no hg, zero_mul]
      exact allow_nn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb (Nat.cast_nonneg _) ha
        (Nat.cast_nonneg _) (sum_nonneg fun i _ => hf i)
  · unfold cost allowance
    rw [Law.add, Law.add, Law.const, Law.scale, Law.scale]
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
      (rare_size d.offsets S hr) (by positivity)) _)
      (mul_le_mul_of_nonneg_left (rare d.offsets S hr hf) (by positivity))

end
end Traffic.V2.Dyadic.Data
#print axioms Traffic.V2.Dyadic.Data.rare
#print axioms Traffic.V2.Dyadic.Data.rare_size
#print axioms Traffic.V2.Dyadic.Data.mean
