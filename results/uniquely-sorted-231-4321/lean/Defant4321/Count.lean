import Defant4321.Series

namespace Defant4321
namespace Count

open Defant4321.Algebra

noncomputable def deg (n h : Nat) : Bool →₀ ℕ := Finsupp.single false n + Finsupp.single true h

@[simp] theorem deg_length (n h : Nat) : deg n h false = n := by simp [deg]
@[simp] theorem deg_height (n h : Nat) : deg n h true = h := by simp [deg]

theorem deg_eta (m : Bool →₀ ℕ) : deg (m false) (m true) = m := by
  ext b
  cases b <;> simp

theorem deg_add (n h i t : Nat) : deg n h + deg i t = deg (n+i) (h+t) := by
  ext b
  cases b <;> simp

theorem coeff_ext {f g : B}
    (h : ∀ n t, MvPowerSeries.coeff (deg n t) f = MvPowerSeries.coeff (deg n t) g) :
    f = g := by
  apply MvPowerSeries.ext
  intro m
  rw [← deg_eta m]
  apply h

theorem coeff_mul (f g : B) (n h : Nat) :
    MvPowerSeries.coeff (deg n h) (f*g) =
      ∑ i ∈ Finset.range (n+1), ∑ t ∈ Finset.range (h+1),
        MvPowerSeries.coeff (deg i t) f *
          MvPowerSeries.coeff (deg (n-i) (h-t)) g := by
  rw [MvPowerSeries.coeff_mul]
  rw [← Finset.sum_product (f := fun p : Nat × Nat =>
    MvPowerSeries.coeff (deg p.1 p.2) f *
      MvPowerSeries.coeff (deg (n-p.1) (h-p.2)) g)]
  symm
  refine Finset.sum_nbij'
    (fun p : Nat × Nat => (deg p.1 p.2, deg (n-p.1) (h-p.2)))
    (fun p : (Bool →₀ ℕ) × (Bool →₀ ℕ) => (p.1 false, p.1 true))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,t⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_antidiagonal, deg_add, Nat.add_sub_of_le (by omega : i ≤ n),
      Nat.add_sub_of_le (by omega : t ≤ h)]
  · intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    have hn := congrArg (fun m : Bool →₀ ℕ => m false) hp'
    have ht := congrArg (fun m : Bool →₀ ℕ => m true) hp'
    simp only [Finsupp.add_apply, deg_length, deg_height] at hn ht
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro p _
    simp
  · intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    have hn := congrArg (fun m : Bool →₀ ℕ => m false) hp'
    have ht := congrArg (fun m : Bool →₀ ℕ => m true) hp'
    simp only [Finsupp.add_apply, deg_length, deg_height] at hn ht
    have e₁ : n-p.1 false = p.2 false := by omega
    have e₂ : h-p.1 true = p.2 true := by omega
    simp [e₁, e₂, deg_eta]
  · intros
    rfl

end Count
end Defant4321

namespace Defant4321.Count
open Defant4321.Algebra

@[simp] theorem deg_zero_left (h : Nat) : deg 0 h = Finsupp.single true h := by
  simp [deg]

@[simp] theorem deg_zero_right (n : Nat) : deg n 0 = Finsupp.single false n := by
  simp [deg]

theorem deg_sub (n h i t : Nat) : deg n h - deg i t = deg (n-i) (h-t) := by
  ext b
  cases b <;> simp

theorem deg_le_deg (n h i t : Nat) : deg n h ≤ deg i t ↔ n ≤ i ∧ h ≤ t := by
  constructor
  · intro he
    exact ⟨by simpa using he false, by simpa using he true⟩
  · rintro ⟨hn, ht⟩ b
    cases b <;> simp [hn, ht]

theorem deg_eq_zero (n h : Nat) : deg n h = 0 ↔ n = 0 ∧ h = 0 := by
  constructor
  · intro he
    exact ⟨by simpa using congrArg (fun m : Bool →₀ ℕ => m false) he,
      by simpa using congrArg (fun m : Bool →₀ ℕ => m true) he⟩
  · rintro ⟨rfl,rfl⟩
    simp [deg]

theorem coeff_mul_left_x (f : B) (n h : Nat) :
    MvPowerSeries.coeff (deg n h) (x*f) =
      if n = 0 then 0 else MvPowerSeries.coeff (deg (n-1) h) f := by
  rw [x, MvPowerSeries.X_def, ← deg_zero_right, MvPowerSeries.coeff_monomial_mul]
  simp only [deg_le_deg, deg_sub, Nat.zero_le, and_true, one_mul, Nat.sub_zero]
  cases n <;> simp

theorem coeff_mul_left_u (f : B) (n h : Nat) :
    MvPowerSeries.coeff (deg n h) (u*f) =
      if h = 0 then 0 else MvPowerSeries.coeff (deg n (h-1)) f := by
  rw [u, MvPowerSeries.X_def, ← deg_zero_left, MvPowerSeries.coeff_monomial_mul]
  simp only [deg_le_deg, deg_sub, Nat.zero_le, true_and, one_mul, Nat.sub_zero]
  cases h <;> simp

theorem coeff_lift (a : S) (n h : Nat) :
    MvPowerSeries.coeff (deg n h) (lift a) =
      if h = 0 then PowerSeries.coeff n a else 0 := by
  change MvPowerSeries.coeff (deg n h)
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.X false) a) = _
  rw [congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X false)) a,
    PowerSeries.coeff_subst_single, deg_length]
  cases h with
  | zero => simp
  | succ h =>
    have hne : deg n (h+1) ≠ Finsupp.single false n := by
      intro he
      have hc := congrArg (fun m : Bool →₀ ℕ => m true) he
      simp at hc
    simp [hne]

theorem coeff_u_square (n h : Nat) :
    MvPowerSeries.coeff (deg n h) (u^2) = if n = 0 ∧ h = 2 then 1 else 0 := by
  rw [u, MvPowerSeries.coeff_X_pow]
  have he : deg n h = Finsupp.single true 2 ↔ n = 0 ∧ h = 2 := by
    constructor
    · intro he
      exact ⟨by simpa using congrArg (fun m : Bool →₀ ℕ => m false) he,
        by simpa using congrArg (fun m : Bool →₀ ℕ => m true) he⟩
    · rintro ⟨rfl,rfl⟩
      simp
  simp [he]

theorem coeff_heightOne (f : B) (n : Nat) :
    PowerSeries.coeff n (heightOne f) = MvPowerSeries.coeff (deg n 1) f :=
  PowerSeries.coeff_mk _ _

abbrev Counts := Nat → Nat → Nat → Nat

noncomputable def series (C : Counts) (d : Nat) : B :=
  fun m => if m false = 0 then 0 else (C d (m false) (m true) : ℚ)

@[simp] theorem coeff_series (C : Counts) (d n h : Nat) :
    MvPowerSeries.coeff (deg n h) (series C d) =
      if n = 0 then 0 else (C d n h : ℚ) := by
  simp [series, MvPowerSeries.coeff_apply]

noncomputable def preLeft (C : Counts) (d : Nat) : B :=
  fun m =>
    if m true = 0 then 0
    else if m false = 0 then (if m true = 1 then 1 else 0)
    else (C d (m false) (m true+1) : ℚ)

@[simp] theorem coeff_preLeft (C : Counts) (d n h : Nat) :
    MvPowerSeries.coeff (deg n h) (preLeft C d) =
      if h = 0 then 0 else if n = 0 then (if h = 1 then 1 else 0) else (C d n (h+1) : ℚ) := by
  simp [preLeft, MvPowerSeries.coeff_apply]

theorem coeff_unitSeries (C : Counts) (empty : ∀ d h, C d 0 h = if h = 0 then 1 else 0)
    (d n h : Nat) : MvPowerSeries.coeff (deg n h) (1 + series C d) = (C d n h : ℚ) := by
  simp only [map_add, MvPowerSeries.coeff_one, deg_eq_zero, coeff_series]
  cases n <;> cases h <;> simp [empty]

theorem preLeft_u (C : Counts) (zeroHeight : ∀ d n, C d (n+1) 0 = 0)
    (d : Nat) : u * preLeft C d =
      u^2 + series C d - u * lift (heightOne (series C d)) := by
  apply coeff_ext
  intro n h
  rw [map_sub, map_add, coeff_mul_left_u, coeff_mul_left_u, coeff_u_square, coeff_series]
  cases h with
  | zero => cases n <;> simp [zeroHeight]
  | succ h =>
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, coeff_preLeft, coeff_lift,
      coeff_heightOne, coeff_series]
    rcases h with _ | (_ | h) <;> cases n <;> simp

end Defant4321.Count

namespace Defant4321.Count
open Defant4321.Algebra

def MaxSplit (C : Counts) : Prop :=
  ∀ d n h, C (d+1) (n+1) h =
    (if 0 < h then C d n (h-1) else 0) +
      ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range (h+1),
        if t = 0 then 0 else C (d+1) (i+1) (t+1) * C d (n-(i+1)) (h-t)

theorem count_product (C : Counts) (empty : ∀ d h, C d 0 h = if h = 0 then 1 else 0)
    (split : MaxSplit C) (d : Nat) : series C (d+1) =
      x * (preLeft C (d+1) * (1+series C d)) := by
  apply coeff_ext
  intro n h
  cases n with
  | zero => simp only [coeff_mul_left_x, coeff_series, ite_true]
  | succ n =>
    rw [coeff_mul_left_x]
    simp only [coeff_series, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [coeff_mul, Finset.sum_range_succ']
    simp only [coeff_preLeft, coeff_unitSeries C empty, ite_true,
      Nat.sub_zero, Nat.add_one_ne_zero, ite_false]
    have first : (∑ t ∈ Finset.range (h+1),
        ((if t = 0 then 0 else if t = 1 then 1 else 0) : ℚ) * (C d n (h-t) : ℚ)) =
        ↑(if 0 < h then C d n (h-1) else 0) := by
      trans (∑ t ∈ Finset.range (h+1), if t = 1 then (C d n (h-t) : ℚ) else 0)
      · apply Finset.sum_congr rfl
        intro t _
        rcases t with _ | (_ | t) <;> simp
      · rw [Finset.sum_ite_eq']
        cases h <;> simp
    rw [first, split]
    push_cast
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = 0 <;> simp [ht]

theorem count_kernel (C : Counts) (empty : ∀ d h, C d 0 h = if h = 0 then 1 else 0)
    (zeroHeight : ∀ d n, C d (n+1) 0 = 0) (split : MaxSplit C) (d : Nat) :
    Kernel (series C (d+1)) (series C d) := by
  have h := congrArg (u * ·) (count_product C empty split d)
  have h' : u * series C (d+1) = x * ((u * preLeft C (d+1)) * (1+series C d)) := by
    calc
      _ = u * (x * (preLeft C (d+1) * (1+series C d))) := h
      _ = _ := by ring
  rw [preLeft_u C zeroHeight] at h'
  unfold Kernel
  linear_combination h'

end Defant4321.Count

namespace Defant4321.Count
open Defant4321.Algebra

theorem coeff_u (n h : Nat) :
    MvPowerSeries.coeff (deg n h) u = if n = 0 ∧ h = 1 then 1 else 0 := by
  have he : deg n h = Finsupp.single true 1 ↔ n = 0 ∧ h = 1 := by
    constructor
    · intro he
      exact ⟨by simpa using congrArg (fun m : Bool →₀ ℕ => m false) he,
        by simpa using congrArg (fun m : Bool →₀ ℕ => m true) he⟩
    · rintro ⟨rfl,rfl⟩
      simp
  simp [u, MvPowerSeries.coeff_X, he]

theorem series_one (C : Counts) (empty : ∀ d h, C d 0 h = if h = 0 then 1 else 0)
    (split : MaxSplit C) (capZero : ∀ n h, C 0 (n+1) h = 0) :
    series C 1 = x*u := by
  have hz : series C 0 = 0 := by
    apply coeff_ext
    intro n h
    cases n <;> simp only [coeff_series, map_zero, capZero, Nat.add_one_ne_zero, ite_false,
      ite_true, Nat.cast_zero]
  have hp := count_product C empty split 0
  rw [hz, add_zero, mul_one] at hp
  apply coeff_ext
  intro n
  induction n with
  | zero =>
    intro h
    simp only [coeff_series, coeff_mul_left_x, ite_true]
  | succ n ih =>
    intro h
    calc
      _ = MvPowerSeries.coeff (deg n h) (preLeft C 1) := by
        rw [hp, coeff_mul_left_x]
        simp
      _ = MvPowerSeries.coeff (deg n h) u := by
        rw [coeff_preLeft, coeff_u]
        cases n with
        | zero => cases h <;> simp
        | succ n =>
          have hi := ih (h+1)
          simp only [coeff_series, coeff_mul_left_x, Nat.add_one_ne_zero, ite_false,
            Nat.add_sub_cancel, coeff_u] at hi
          simp [hi]; tauto
      _ = _ := by rw [coeff_mul_left_x]; simp

theorem count_odd (C : Counts) (empty : ∀ d h, C d 0 h = if h = 0 then 1 else 0)
    (zeroHeight : ∀ d n, C d (n+1) 0 = 0) (split : MaxSplit C)
    (capZero : ∀ n h, C 0 (n+1) h = 0) (k : Nat) :
    C 3 (2*k+1) 1 = a056010 k := by
  have h₂ := count_kernel C empty zeroHeight split 1
  rw [series_one C empty split capZero] at h₂
  have h₃ := count_kernel C empty zeroHeight split 2
  have he := kernel_three h₂ h₃ sequence_equation
  have hc := congrArg (PowerSeries.coeff (2*k+1)) he
  rw [coeff_heightOne, coeff_series, coeff_rootOf_odd] at hc
  simp only [show 2*k+1 ≠ 0 by omega, ite_false] at hc
  exact_mod_cast hc

end Defant4321.Count
