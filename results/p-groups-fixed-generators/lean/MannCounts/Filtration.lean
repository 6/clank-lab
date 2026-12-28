import Mathlib

/-! # Augmentation filtration and dimension subgroups

`ψ : F →* R` is a group acting inside an algebra `R` over a commutative ring `k`,
with `ψ F` spanning `R`. -/

namespace Mann

open Submodule
open scoped commutatorElement

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {F : Type*} [Group F]

/-- The span of all `ψ g - 1`. -/
def aug (k : Type*) [CommRing k] {R : Type*} [Ring R] [Algebra k R] {F : Type*} [Group F]
    (ψ : F →* R) : Submodule k R :=
  span k (Set.range fun g => ψ g - 1)

/-- Powers of the augmentation ideal, starting with the whole ring at `0`. -/
def filt (k : Type*) [CommRing k] {R : Type*} [Ring R] [Algebra k R] {F : Type*} [Group F]
    (ψ : F →* R) : ℕ → Submodule k R
  | 0 => ⊤
  | n + 1 => filt k ψ n * aug k ψ

/-- `ψ F` spans `R`. -/
def Spans (k : Type*) [CommRing k] {R : Type*} [Ring R] [Algebra k R] {F : Type*} [Group F]
    (ψ : F →* R) : Prop := span k (Set.range ψ) = ⊤

variable {ψ : F →* R}

theorem sub_one_mem_aug (g : F) : ψ g - 1 ∈ aug k ψ := subset_span ⟨g, rfl⟩

theorem aug_mul_top (h : Spans k ψ) : aug k ψ * ⊤ ≤ ⊤ * aug k ψ := by
  rw [← h, aug, span_mul_span, span_le]
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
  have : (ψ g - 1) * ψ x = ψ x * (ψ (x⁻¹ * g * x) - 1) := by
    rw [mul_sub, sub_mul, ← map_mul, ← map_mul]; simp [mul_assoc]
  change (ψ g - 1) * ψ x ∈ _
  rw [this]
  exact mul_mem_mul (subset_span ⟨x, rfl⟩) (sub_one_mem_aug _)

theorem filt_mul_top (h : Spans k ψ) (n : ℕ) : filt k ψ n * ⊤ ≤ filt k ψ n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    change filt k ψ n * aug k ψ * ⊤ ≤ filt k ψ n * aug k ψ
    rw [mul_assoc]
    refine (mul_le_mul_right (aug_mul_top h) (filt k ψ n)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left ih _

theorem filt_mul (h : Spans k ψ) (m n : ℕ) : filt k ψ m * filt k ψ n ≤ filt k ψ (m + n) := by
  induction n with
  | zero => exact filt_mul_top h m
  | succ n ih =>
    change filt k ψ m * (filt k ψ n * aug k ψ) ≤ filt k ψ (m + n) * aug k ψ
    rw [← mul_assoc]
    exact mul_le_mul_left ih _

theorem filt_anti (h : Spans k ψ) : Antitone (filt k ψ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  exact (mul_le_mul_right (le_top : aug k ψ ≤ ⊤) _).trans (filt_mul_top h n)

theorem mul_mem_filt (h : Spans k ψ) {m n : ℕ} {a b : R} (ha : a ∈ filt k ψ m)
    (hb : b ∈ filt k ψ n) : a * b ∈ filt k ψ (m + n) :=
  filt_mul h m n (mul_mem_mul ha hb)

theorem mul_mem_left' (h : Spans k ψ) {n : ℕ} (a : R) {b : R} (hb : b ∈ filt k ψ n) :
    a * b ∈ filt k ψ n := by
  have := mul_mem_filt h (m := 0) (a := a) mem_top hb
  rwa [zero_add] at this

theorem mul_mem_right' (h : Spans k ψ) {n : ℕ} {a : R} (b : R) (ha : a ∈ filt k ψ n) :
    a * b ∈ filt k ψ n :=
  mul_mem_filt h (n := 0) ha mem_top

theorem pow_mem_filt (h : Spans k ψ) {m : ℕ} {a : R} (ha : a ∈ filt k ψ m) (e : ℕ) :
    a ^ e ∈ filt k ψ (e * m) := by
  induction e with
  | zero => rw [zero_mul]; exact mem_top
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact mul_mem_filt h ih ha

theorem sub_one_mem_filt_one (g : F) : ψ g - 1 ∈ filt k ψ 1 := by
  have := mul_mem_mul (mem_top : (1 : R) ∈ (⊤ : Submodule k R)) (sub_one_mem_aug (k := k) (ψ := ψ) g)
  rwa [one_mul] at this

/-- The dimension subgroups of `ψ`. -/
def dimS (h : Spans k ψ) (n : ℕ) : Subgroup F where
  carrier := {g | ψ g - 1 ∈ filt k ψ n}
  one_mem' := by simp [zero_mem]
  mul_mem' := fun {a b} ha hb => by
    have : ψ (a * b) - 1 = ψ a * (ψ b - 1) + (ψ a - 1) := by rw [map_mul]; noncomm_ring
    change ψ (a * b) - 1 ∈ filt k ψ n
    rw [this]
    exact add_mem (mul_mem_left' h _ hb) ha
  inv_mem' := fun {a} ha => by
    have : ψ a⁻¹ - 1 = - (ψ a⁻¹ * (ψ a - 1)) := by rw [mul_sub, ← map_mul]; simp
    change ψ a⁻¹ - 1 ∈ filt k ψ n
    rw [this]
    exact neg_mem (mul_mem_left' h _ ha)

variable (h : Spans k ψ)

theorem mem_dimS {n : ℕ} {g : F} : g ∈ dimS h n ↔ ψ g - 1 ∈ filt k ψ n := Iff.rfl

theorem dimS_zero : dimS h 0 = ⊤ := top_unique fun _ _ => (trivial : _ ∈ (⊤ : Submodule k R))
theorem dimS_one : dimS h 1 = ⊤ := top_unique fun g _ => sub_one_mem_filt_one g

theorem dimS_anti : Antitone (dimS h) := fun _ _ hmn _ hg => filt_anti h hmn hg

theorem dimS_comm {a b : ℕ} {x y : F} (hx : x ∈ dimS h a) (hy : y ∈ dimS h b) :
    ⁅x, y⁆ ∈ dimS h (a + b) := by
  have : ψ ⁅x, y⁆ - 1 = ((ψ x - 1) * (ψ y - 1) - (ψ y - 1) * (ψ x - 1)) * ψ (x⁻¹ * y⁻¹) := by
    have e1 : (ψ x - 1) * (ψ y - 1) - (ψ y - 1) * (ψ x - 1) = ψ (x * y) - ψ (y * x) := by
      rw [map_mul, map_mul]; noncomm_ring
    rw [e1, sub_mul, ← map_mul, ← map_mul, commutatorElement_def]
    simp [mul_assoc]
  change ψ ⁅x, y⁆ - 1 ∈ filt k ψ (a + b)
  rw [this]
  refine mul_mem_right' h _ (sub_mem (mul_mem_filt h hx hy) ?_)
  rw [add_comm]; exact mul_mem_filt h hy hx

instance dimS_normal (n : ℕ) : (dimS h n).Normal := by
  refine ⟨fun g hg x => ?_⟩
  have h1 : ⁅x, g⁆ ∈ dimS h n := by
    have := dimS_comm h (a := 0) (b := n) (x := x) (y := g) (by rw [dimS_zero]; trivial) hg
    rwa [zero_add] at this
  have h2 : x * g * x⁻¹ = ⁅x, g⁆ * g := by simp [commutatorElement_def]
  rw [h2]; exact mul_mem h1 hg

theorem dimS_commutator (n : ℕ) : ⁅dimS h n, (⊤ : Subgroup F)⁆ ≤ dimS h (n + 1) := by
  rw [Subgroup.commutator_le]
  intro x hx y _
  exact dimS_comm h hx (by rw [dimS_one]; trivial)

theorem sub_one_pow (p : ℕ) [Fact p.Prime] [CharP R p] (g : F) : (ψ g - 1) ^ p = ψ (g ^ p) - 1 := by
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, map_pow]

theorem dimS_pow (p : ℕ) [Fact p.Prime] [CharP R p] {n : ℕ} {x : F} (hx : x ∈ dimS h n) :
    x ^ p ∈ dimS h (p * n) := by
  change ψ (x ^ p) - 1 ∈ filt k ψ (p * n)
  rw [← sub_one_pow]
  exact pow_mem_filt h hx p

/-! ### Change of algebra -/

section map
variable {R' : Type*} [Ring R'] [Algebra k R'] (π : R →ₐ[k] R')

theorem filt_map (hπ : Function.Surjective π) (n : ℕ) :
    filt k ((π : R →* R').comp ψ) n = (filt k ψ n).map π.toLinearMap := by
  induction n with
  | zero => simpa [filt] using (LinearMap.range_eq_top.2 hπ).symm
  | succ n ih =>
    change filt k _ n * aug k _ = (filt k ψ n * aug k ψ).map _
    rw [Submodule.map_mul, ih]
    congr 1
    rw [aug, aug, map_span, ← Set.range_comp]
    congr 2; ext g; simp

end map

end Mann
