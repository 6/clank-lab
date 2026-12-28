import Tests

/-! Finite independent offsets. The support can be a clipped grid on ℤ.
Resampling a coordinate is proved by swapping it with a fresh draw. -/
namespace Traffic.V2
open Finset
noncomputable section

structure Law (α : Type) where
  S : Finset α
  μ : α → ℝ
  prob : ∀ x ∈ S, 0 ≤ μ x
  mass : ∑ x ∈ S, μ x = 1

namespace Law
variable {α ι : Type} (P : Law α)

def avg (f : α → ℝ) : ℝ := ∑ a ∈ P.S, P.μ a * f a

lemma mono {f g : α → ℝ} (h : ∀ a ∈ P.S, f a ≤ g a) : P.avg f ≤ P.avg g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (P.prob a ha)

@[simp]
lemma const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.mass, one_mul]

lemma add (f g : α → ℝ) :
    P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma scale (c : ℝ) (f : α → ℝ) : P.avg (fun a => c * f a) = c * P.avg f := by
  simp only [avg, mul_left_comm (P.μ _) c, ← mul_sum]

lemma linear (s : Finset ι) (f : ι → α → ℝ) :
    P.avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, P.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

variable (ι) [Fintype ι] [DecidableEq ι]

def iid : Law (ι → α) where
  S := Fintype.piFinset (fun _ => P.S)
  μ x := ∏ i, P.μ (x i)
  prob x hx := prod_nonneg fun i _ => P.prob _ (Fintype.mem_piFinset.mp hx i)
  mass := by
    rw [sum_prod_piFinset (ι := ι) P.S (fun _ => P.μ)]
    simp [P.mass]

variable {ι}

lemma mem {x : ι → α} : x ∈ (P.iid ι).S ↔ ∀ i, x i ∈ P.S :=
  Fintype.mem_piFinset

theorem factors (f : ι → α → ℝ) :
    (P.iid ι).avg (fun x => ∏ i, f i (x i)) = ∏ i, P.avg (f i) := by
  simp only [avg, iid, ← prod_mul_distrib]
  exact sum_prod_piFinset P.S (fun i a => P.μ a * f i a)

theorem window (s : Finset ι) (f : α → ℝ) :
    (P.iid ι).avg (fun x => ∏ i ∈ s, f (x i)) = P.avg f ^ s.card := by
  have h := P.factors (ι := ι) (fun i a => if i ∈ s then f a else 1)
  have h₁ (i : ι) : P.avg (fun a => if i ∈ s then f a else 1) =
      if i ∈ s then P.avg f else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [h₁, ← prod_filter] at h
  simpa [filter_mem_eq_inter] using h

open Function

def swap (i : ι) (x : (ι → α) × α) : (ι → α) × α := (update x.1 i x.2, x.1 i)

lemma swap_mem (i : ι) (x : (ι → α) × α) (hx : x ∈ (P.iid ι).S ×ˢ P.S) :
    swap i x ∈ (P.iid ι).S ×ˢ P.S := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  have he := P.mem.mp hx₁
  refine mem_product.mpr ⟨P.mem.mpr ?_,he i⟩
  intro j
  by_cases hij : j = i
  · simpa [swap, hij] using hx₂
  · simpa [swap, update_of_ne hij] using he j

omit [Fintype ι] in
lemma swap_swap (i : ι) (x : (ι → α) × α) : swap i (swap i x) = x := by
  simp [swap]

lemma swap_weight (i : ι) (x : ι → α) (a : α) :
    (P.iid ι).μ (update x i a) * P.μ (x i) = (P.iid ι).μ x * P.μ a := by
  simp only [iid]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => P.μ (x j))
    (mem_univ i), update_self, mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem refresh (i : ι) (f : (ι → α) → ℝ) :
    (P.iid ι).avg f =
      (P.iid ι).avg (fun x => P.avg (fun a => f (update x i a))) := by
  let Q := P.iid ι
  let s := Q.S ×ˢ P.S
  have h (t : ((ι → α) × α) → ℝ) :
      (∑ x ∈ s, Q.μ x.1 * P.μ x.2 * t x) =
      Q.avg (fun x => P.avg (fun a => t (x,a))) := by
    simp only [s, sum_product, avg, mul_sum, mul_assoc]
  have h' : (∑ x ∈ s, Q.μ x.1 * P.μ x.2 * f x.1) =
      ∑ x ∈ s, Q.μ x.1 * P.μ x.2 * f (swap i x).1 := by
    apply sum_bij' (fun x _ => swap i x) (fun x _ => swap i x)
      (P.swap_mem i) (P.swap_mem i) (fun x _ => swap_swap i x) (fun x _ => swap_swap i x)
    intro x _
    rw [swap_swap]
    simp only [swap, Q, P.swap_weight]
  rw [h (fun x => f x.1), h (fun x => f (swap i x).1)] at h'
  simpa only [const, Q, swap] using h'

theorem marginal (i : ι) (f : α → ℝ) :
    (P.iid ι).avg (fun x => f (x i)) = P.avg f := by
  rw [P.refresh i]
  simp

end Law
end
end Traffic.V2

#print axioms Traffic.V2.Law.factors
#print axioms Traffic.V2.Law.window
#print axioms Traffic.V2.Law.refresh
#print axioms Traffic.V2.Law.marginal

namespace Traffic.V2.Law
open Finset
noncomputable section
variable {α : Type} (P : Law α)

def uniform (s : Finset α) (hs : s.Nonempty) : Law α where
  S := s
  μ _ := 1 / s.card
  prob _ _ := by positivity
  mass := by
    have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
    simp [hn]

def joint {β : α → Type} (Q : ∀ a, Law (β a)) : Law (Sigma β) where
  S := P.S.sigma (fun a => (Q a).S)
  μ x := P.μ x.1 * (Q x.1).μ x.2
  prob x hx := mul_nonneg (P.prob _ (mem_sigma.mp hx).1)
    ((Q _).prob _ (mem_sigma.mp hx).2)
  mass := by
    rw [sum_sigma]
    simp_rw [← mul_sum, Law.mass, mul_one, P.mass]

theorem joint_avg {β : α → Type} (Q : ∀ a, Law (β a)) (f : Sigma β → ℝ) :
    (P.joint Q).avg f = P.avg (fun a => (Q a).avg (fun b => f ⟨a,b⟩)) := by
  simp only [avg, joint, sum_sigma, mul_sum, mul_assoc]

theorem refresh_pair {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι)
    (f : (ι → α) → ℝ) :
    (P.iid ι).avg f = (P.iid ι).avg (fun x =>
      P.avg fun a => P.avg fun b => f (Function.update (Function.update x i a) j b)) :=
  (P.refresh j f).trans (P.refresh i _)

end
end Traffic.V2.Law

#print axioms Traffic.V2.Law.joint_avg
#print axioms Traffic.V2.Law.refresh_pair
