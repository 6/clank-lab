import Law

/-! Independent finite laws with a possibly different distribution at each coordinate. -/
namespace Traffic.V2.TripleLaw
open Finset Function
noncomputable section

variable {α β ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Law α)

def prod : Law (ι → α) where
  S := Fintype.piFinset (fun i => (P i).S)
  μ x := ∏ i, (P i).μ (x i)
  prob x hx := prod_nonneg fun i _ => (P i).prob _ (Fintype.mem_piFinset.mp hx i)
  mass := by
    rw [← prod_univ_sum (fun i => (P i).S) (fun i => (P i).μ)]
    simp [Law.mass]

lemma mem {x : ι → α} : x ∈ (prod P).S ↔ ∀ i, x i ∈ (P i).S :=
  Fintype.mem_piFinset

theorem factors (f : ι → α → ℝ) :
    (prod P).avg (fun x => ∏ i, f i (x i)) = ∏ i, (P i).avg (f i) := by
  simp only [Law.avg, prod, ← prod_mul_distrib]
  exact (prod_univ_sum (fun i => (P i).S) (fun i a => (P i).μ a * f i a)).symm

private lemma swap_mem (i : ι) (x : (ι → α) × α) (hx : x ∈ (prod P).S ×ˢ (P i).S) :
    Law.swap i x ∈ (prod P).S ×ˢ (P i).S := by
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  have he := (mem P).mp hx₁
  refine mem_product.mpr ⟨(mem P).mpr ?_, he i⟩
  intro j
  by_cases hij : j = i
  · simpa [Law.swap, hij] using hx₂
  · simpa [Law.swap, update_of_ne hij] using he j

private lemma swap_weight (i : ι) (x : ι → α) (a : α) :
    (prod P).μ (update x i a) * (P i).μ (x i) = (prod P).μ x * (P i).μ a := by
  simp only [prod]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => (P j).μ (x j))
    (mem_univ i), update_self, mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem refresh (i : ι) (f : (ι → α) → ℝ) :
    (prod P).avg f =
      (prod P).avg (fun x => (P i).avg (fun a => f (update x i a))) := by
  let R := prod P
  let s := R.S ×ˢ (P i).S
  have h (t : ((ι → α) × α) → ℝ) :
      (∑ x ∈ s, R.μ x.1 * (P i).μ x.2 * t x) =
      R.avg (fun x => (P i).avg (fun a => t (x,a))) := by
    simp only [s, sum_product, Law.avg, mul_sum, mul_assoc]
  have h' : (∑ x ∈ s, R.μ x.1 * (P i).μ x.2 * f x.1) =
      ∑ x ∈ s, R.μ x.1 * (P i).μ x.2 * f (Law.swap i x).1 := by
    apply sum_bij' (fun x _ => Law.swap i x) (fun x _ => Law.swap i x)
      (swap_mem P i) (swap_mem P i) (fun x _ => Law.swap_swap i x)
      (fun x _ => Law.swap_swap i x)
    intro x _
    rw [Law.swap_swap]
    simp only [Law.swap, R, swap_weight]
  rw [h (fun x => f x.1), h (fun x => f (Law.swap i x).1)] at h'
  simpa only [Law.const, R, Law.swap] using h'

/-- Repeated indices are allowed. The last update at each index wins. -/
theorem refresh_three (i j k : ι) (f : (ι → α) → ℝ) :
    (prod P).avg f = (prod P).avg (fun x =>
      (P i).avg fun a => (P j).avg fun b => (P k).avg fun c =>
        f (update (update (update x i a) j b) k c)) :=
  (refresh P k f).trans ((refresh P j _).trans (refresh P i _))

omit [DecidableEq ι] in
/-- Expand a test function on any finite set covering the image of the support. -/
private lemma expand [DecidableEq α] (R : Law β) (G : β → ι → α)
    (s : Finset (ι → α)) (hs : ∀ x ∈ R.S, G x ∈ s) (f : (ι → α) → ℝ) :
    R.avg (fun x => f (G x)) =
      ∑ y ∈ s, f y * R.avg (fun x => ∏ i, if G x i = y i then 1 else 0) := by
  simp_rw [← R.scale]
  rw [← R.linear s (fun y x => f y * ∏ i, if G x i = y i then 1 else 0)]
  unfold Law.avg
  refine sum_congr rfl fun x hx => ?_
  have atom (y : ι → α) :
      (∏ i, if G x i = y i then (1 : ℝ) else 0) = if G x = y then 1 else 0 := by
    rw [Fintype.prod_boole]
    simp only [funext_iff]
  simp [atom, hs x hx]

/-- Coordinatewise images of independent samples have the product of the image laws. -/
theorem transformation (Q : Law β) (F : ι → β → α)
    (h : ∀ i (g : α → ℝ), Q.avg (fun a => g (F i a)) = (P i).avg g)
    (f : (ι → α) → ℝ) :
    (Q.iid ι).avg (fun x => f (fun i => F i (x i))) = (prod P).avg f := by
  classical
  let G := fun (x : ι → β) i => F i (x i)
  let s := (Q.iid ι).S.image G ∪ (prod P).S
  have hG (x) (hx : x ∈ (Q.iid ι).S) : G x ∈ s :=
    mem_union_left _ (mem_image_of_mem G hx)
  have hP (x) (hx : x ∈ (prod P).S) : id x ∈ s := mem_union_right _ hx
  refine (expand (Q.iid ι) G s hG f).trans (Eq.trans ?_ (expand (prod P) id s hP f).symm)
  refine sum_congr rfl fun y _ => congrArg (f y * ·) ?_
  let g := fun i (a : α) => if a = y i then (1 : ℝ) else 0
  refine (Q.factors (fun i a => g i (F i a))).trans (Eq.trans ?_ (factors P g).symm)
  exact prod_congr rfl fun i _ => h i (g i)

end
end Traffic.V2.TripleLaw

#print axioms Traffic.V2.TripleLaw.prod
#print axioms Traffic.V2.TripleLaw.mem
#print axioms Traffic.V2.TripleLaw.factors
#print axioms Traffic.V2.TripleLaw.refresh
#print axioms Traffic.V2.TripleLaw.refresh_three
#print axioms Traffic.V2.TripleLaw.transformation
