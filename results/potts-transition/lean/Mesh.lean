import CutKernel

/- Transfer a finite power-sum inequality off
   the Gaussian grid without taking real roots. -/
namespace Potts.Cut
namespace Grid

theorem unit {x : Rat} (hx : 1 ≤ x) (k : Nat) : 1 ≤ x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hx (by grind : 0 ≤ x^k)
    grind

theorem mono {x y : Rat} (hx : 1 ≤ x) (h : x ≤ y) (k : Nat) : x^k ≤ y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := unit hx k
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (by grind))
      (Rat.mul_le_mul_of_nonneg_right ih (by grind))

theorem expMono {x : Rat} (hx : 1 ≤ x) {j k : Nat} (h : j ≤ k) : x^j ≤ x^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [power_add]
  have := unit hx j
  have := Rat.mul_le_mul_of_nonneg_left (unit hx l) (by grind : 0 ≤ x^j)
  grind

theorem mul_pow (x y : Rat) (k : Nat) : (x*y)^k = x^k * y^k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Rat.pow_succ,ih]; grind

private theorem small {g f : Rat} (hg : 0 ≤ g) (hf : g < f) (n : Nat) :
    ∃ μ : Rat, 1 < μ ∧ μ^n*g < f := by
  induction n generalizing f with
  | zero => exact ⟨2,by decide,by simpa⟩
  | succ n ih =>
    let t := (g+f)/2
    have ht : g < t := by unfold t; grind
    have ht' : t < f := by unfold t; grind
    obtain ⟨a,ha,hs⟩ := ih ht
    let b := f/t
    have hb : 1 < b := by
      have := Rat.div_mul_cancel (a := f) (by grind : t ≠ 0)
      apply Classical.byContradiction
      intro h
      have := Rat.mul_le_mul_of_nonneg_right (by grind : b ≤ 1) (by grind : 0 ≤ t)
      unfold b at *
      grind
    let c := min a b
    have hc : 1 < c := by unfold c; rw [Rat.min_def]; split <;> grind
    refine ⟨c,hc,?_⟩
    rw [Rat.pow_succ,show c^n*c*g = (c^n*g)*c by grind]
    have hca : c ≤ a := by unfold c; rw [Rat.min_def]; split <;> grind
    have hcb : c ≤ b := by unfold c; rw [Rat.min_def]; split <;> grind
    have := Rat.mul_le_mul_of_nonneg_right (mono (by grind) hca n) hg
    have := Rat.mul_lt_mul_of_pos_right (by grind : c^n*g < t) (by grind : 0 < c)
    have := Rat.mul_le_mul_of_nonneg_left hcb (by grind : 0 ≤ t)
    have : b*t = f := Rat.div_mul_cancel (by grind)
    grind

private theorem large {μ : Rat} (hm : 1 < μ) (r : Rat) : ∃ k : Nat, r ≤ μ^k := by
  have inc (k : Nat) : (k : Rat)*(μ-1) ≤ μ^k := by
    induction k with
    | zero => simp; decide
    | succ k ih =>
      have := Rat.mul_le_mul_of_nonneg_right (unit (by grind : 1 ≤ μ) k) (by grind : 0 ≤ μ-1)
      rw [Rat.pow_succ]
      grind
  let x := r/(μ-1)
  refine ⟨x.ceil.natAbs, Rat.le_trans ?_ (inc _)⟩
  have he : x*(μ-1) = r := Rat.div_mul_cancel (by grind)
  have h : x ≤ (x.ceil.natAbs : Rat) := by
    have h' := Rat.intCast_le_intCast.mpr (show x.ceil ≤ (x.ceil.natAbs : Int) by omega)
    exact Rat.le_trans Rat.le_ceil h'
  have := Rat.mul_le_mul_of_nonneg_right h (by grind : 0 ≤ μ-1)
  grind

private theorem bracket {μ r : Rat} {D : Nat} (hm : 1 < μ) (hr : 1 ≤ r) (hd : 0 < D) :
    ∃ b : Rat, 1 ≤ b ∧ r ≤ b^D ∧ b^D ≤ μ^D*r := by
  have hu : 1 ≤ μ := by grind
  obtain ⟨k,hk⟩ := large hm r
  have : r ≤ (μ^k)^D := Rat.le_trans hk (by
    simpa using expMono (unit hu k) (show 1 ≤ D from hd))
  clear hk
  induction k with
  | zero =>
    simp at this
    refine ⟨1,by decide,by simpa,?_⟩
    have := Rat.mul_le_mul_of_nonneg_left hr (by have := unit hu D; grind : 0 ≤ μ^D)
    have := mono (by decide : (1:Rat) ≤ 1) hu D
    grind
  | succ k ih =>
    by_cases h : r ≤ (μ^k)^D
    · exact ih h
    refine ⟨_,unit hu _,this,?_⟩
    rw [Rat.pow_succ, mul_pow, Rat.mul_comm]
    have := unit hu D
    exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)

def poly (xs : List Nat) (x : Rat) := (xs.map fun i => x^i).sum

private theorem nonneg (xs : List Nat) {r : Rat} (hr : 1 ≤ r) : 0 ≤ poly xs r := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    have := unit hr a
    change 0 ≤ r^a + poly xs r
    grind

private theorem lower (xs : List Nat) {r s : Rat} (hr : 1 ≤ r) (h : r ≤ s) :
    poly xs r ≤ poly xs s := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    have := mono hr h a
    change r^a + poly xs r ≤ s^a + poly xs s
    grind

private theorem upper (xs : List Nat) {K : Nat} (hk : ∀ i ∈ xs, i ≤ K)
    {r μ : Rat} (hr : 1 ≤ r) (hm : 1 ≤ μ) :
    poly xs (μ*r) ≤ μ^K * poly xs r := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    have hl := ih (fun i hi => hk i (List.mem_cons_of_mem a hi))
    have hu := Rat.mul_le_mul_of_nonneg_right (expMono hm (hk a (by simp)))
      (by have := unit hr a; grind : 0 ≤ r^a)
    change (μ*r)^a + poly xs (μ*r) ≤ μ^K * (r^a + poly xs r)
    rw [mul_pow,Rat.mul_add]
    grind

theorem iterate (x : Rat) (D k : Nat) : (x^D)^k = x^(D*k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,ih,Nat.mul_succ,power_add]

/-- Only the mesh and the two exponent lists are fixed. No condition
    on the Gibbs law at nearby odds may be needed by the premise. -/
theorem off_grid (xs ys : List Nat) {D : Nat} (hd : 0 < D)
    (grid : ∀ b : Rat, 1 ≤ b → poly xs (b^D) ≤ poly ys (b^D))
    (r : Rat) (hr : 1 ≤ r) : poly xs r ≤ poly ys r := by
  apply Classical.byContradiction
  intro h
  obtain ⟨μ,hm,hlt⟩ := small (nonneg ys hr) (by grind : poly ys r < poly xs r) (D*ys.sum)
  obtain ⟨b,hb,hlo,hhi⟩ := bracket (D := D) hm hr hd
  have hh : ∀ i ∈ ys, i ≤ ys.sum := by
    clear h hlt grid
    intro i hi
    obtain ⟨l,r',he⟩ := List.append_of_mem hi
    rw [he,List.sum_append,List.sum_cons]
    omega
  rw [← iterate] at hlt
  have le : poly xs r ≤ (μ^D)^ys.sum * poly ys r := calc
    _ ≤ poly xs (b^D) := lower xs hr hlo
    _ ≤ poly ys (b^D) := grid b hb
    _ ≤ poly ys (μ^D*r) := lower ys (unit hb D) hhi
    _ ≤ _ := upper ys hh hr (unit (by grind) D)
  exact absurd le (by grind)

#print axioms off_grid
end Grid
end Potts.Cut
