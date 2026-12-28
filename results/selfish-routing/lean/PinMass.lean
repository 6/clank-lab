import Tails
import Densities

/-! The uniform pin and the lower bound on interior offset weights for the
reverse comparison. Natural levels match the clock indices. Their integer
image is the entire closed band, since its lower endpoint is positive. -/
namespace Traffic.V2.PinMass
noncomputable section
open Finset Real Offsets

variable {r τ : ℝ}

def levels (r τ : ℝ) : Finset ℕ :=
  Icc ⌈r / τ⌉₊ ⌊(3 * r / 2) / τ⌋₊

theorem mem_levels (hτ : 0 < τ) (hs : τ ≤ r / 6) {l : ℕ} :
    l ∈ levels r τ ↔ r ≤ l * τ ∧ l * τ ≤ 3 * r / 2 := by
  have hr : 0 < r := by linarith
  rw [levels, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ (3 * r / 2) / τ),
    div_le_iff₀ hτ, le_div_iff₀ hτ]

/-- The interval length is r/2. Losing one mesh step still leaves r/3. -/
theorem card_lower (hτ : 0 < τ) (hs : τ ≤ r / 6) :
    r ≤ 3 * τ * ((levels r τ).card : ℝ) := by
  have hr : 0 < r := by linarith
  let a := ⌈r / τ⌉₊
  let b := ⌊(3 * r / 2) / τ⌋₊
  have ha : (a : ℝ) < r / τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : 3 * r / 2 < ((b : ℝ) + 1) * τ :=
    (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have hc : b + 1 ≤ (levels r τ).card + a := by
    rw [levels, Nat.card_Icc]
    unfold a b
    omega
  have hd : (b : ℝ) + 1 ≤ ((levels r τ).card : ℝ) + a := by exact_mod_cast hc
  have he := mul_lt_mul_of_pos_right ha hτ
  rw [add_mul, div_mul_cancel₀ _ hτ.ne'] at he
  linarith only [hs, he, hb, mul_le_mul_of_nonneg_right hd hτ.le]

theorem levels_nonempty (hτ : 0 < τ) (hs : τ ≤ r / 6) : (levels r τ).Nonempty := by
  have hc := card_lower hτ hs
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  linarith

def natLaw (hτ : 0 < τ) (hs : τ ≤ r / 6) : Law ℕ :=
  Law.uniform _ (levels_nonempty hτ hs)

theorem nat_weight_le (hτ : 0 < τ) (hs : τ ≤ r / 6) (l : ℕ) :
    (natLaw hτ hs).μ l ≤ 3 * τ / r := by
  have hr : 0 < r := by linarith
  have hc : 0 < ((levels r τ).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (levels_nonempty hτ hs))
  change 1 / ((levels r τ).card : ℝ) ≤ _
  rw [div_le_div_iff₀ hc hr, one_mul]
  exact card_lower hτ hs

def levelLaw (hτ : 0 < τ) (hs : τ ≤ r / 6) : Law ℤ :=
  Law.uniform _ ((levels_nonempty hτ hs).image (fun l : ℕ => (l : ℤ)))

theorem levelLaw_nonempty (hτ : 0 < τ) (hs : τ ≤ r / 6) :
    (levelLaw hτ hs).S.Nonempty :=
  (levels_nonempty hτ hs).image _

theorem mem_levelLaw (hτ : 0 < τ) (hs : τ ≤ r / 6) {l : ℤ} :
    l ∈ (levelLaw hτ hs).S ↔ r ≤ l * τ ∧ l * τ ≤ 3 * r / 2 := by
  change l ∈ (levels r τ).image (fun n : ℕ => (n : ℤ)) ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [Int.cast_natCast]
    exact (mem_levels hτ hs).mp hn
  · intro h
    have hl : 0 ≤ (l : ℝ) := by
      apply le_of_mul_le_mul_right _ hτ
      linarith [h.1]
    have he := Int.toNat_of_nonneg (show 0 ≤ l by exact_mod_cast hl)
    refine ⟨l.toNat, (mem_levels hτ hs).mpr ?_, he⟩
    rwa [← Int.cast_natCast, he]

theorem weight_le (hτ : 0 < τ) (hs : τ ≤ r / 6) (l : ℤ) :
    (levelLaw hτ hs).μ l ≤ 3 * τ / r := by
  change 1 / (((levels r τ).image (fun n : ℕ => (n : ℤ))).card : ℝ) ≤ _
  rw [card_image_of_injective _ Nat.cast_injective]
  exact nat_weight_le hτ hs 0

/-- Worst right-tail density in the pin window, allowing one unit for
rounding and using κ/(γ + κ) ≥ 1/2. -/
def c (δ r : ℝ) : ℝ :=
  let γ := 1 / δ ^ 2
  exp (-γ) * (γ / 2 * exp (γ * (-δ / 4 - (1 - log r))))

variable {δ κ ν : ℝ} {K u : ℕ}

theorem c_pos (hδ : 0 < δ) (r : ℝ) : 0 < c δ r := by
  dsimp only [c]
  positivity

/-- In particular for 0 < r ≤ 1. Only the point bounds are needed. -/
theorem right_mass_lower (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν)
    (hdecay : 1 / δ ^ 2 ≤ κ) (hmesh : ν ≤ 1)
    (hu : 0 < u) (hu' : u < 2 * K)
    (hx : -δ/4 ≤ point ν K u) (hx' : point ν K u ≤ 1 - log r) :
    ν * c δ r ≤ (Offsets.law K hδ hκ hν).μ u := by
  let γ := 1 / δ ^ 2
  have hγ : 0 < γ := by unfold γ; positivity
  have hcoef : γ / 2 ≤ γ * κ / (γ + κ) := by
    rw [le_div_iff₀ (by positivity : 0 < γ + κ)]
    change γ ≤ κ at hdecay
    linarith only [mul_le_mul_of_nonneg_left hdecay hγ.le]
  have hf : γ / 2 * exp (γ * (-δ / 4 - (1 - log r))) ≤
      f γ κ (-δ / 4) (point ν K u) := by
    rw [f_right hγ hκ hx]
    exact mul_le_mul hcoef (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hx' _) hγ.le))
      (exp_pos _).le (by positivity)
  have he : exp (-γ) ≤ exp (-γ * ν) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hmesh hγ.le]
  refine le_trans ?_ (mass_bounds (m := -δ / 4) hγ hκ hν hu hu').1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he hf (by positivity) (exp_pos _).le) hν.le

/-- In particular for 0 < r ≤ 1. Only the point bounds are needed. -/
theorem mass_lower (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν)
    (hdecay : 1 / δ ^ 2 ≤ κ) (hmesh : ν ≤ 1)
    (hu : 0 < u) (hu' : u < 2 * K)
    (hx : 0 ≤ point ν K u) (hx' : point ν K u ≤ 1 - log r) :
    ν * c δ r ≤ (Offsets.law K hδ hκ hν).μ u :=
  right_mass_lower hδ hκ hν hdecay hmesh hu hu' (by linarith) hx'

end
end Traffic.V2.PinMass

#print axioms Traffic.V2.PinMass.mem_levels
#print axioms Traffic.V2.PinMass.card_lower
#print axioms Traffic.V2.PinMass.levels_nonempty
#print axioms Traffic.V2.PinMass.nat_weight_le
#print axioms Traffic.V2.PinMass.levelLaw_nonempty
#print axioms Traffic.V2.PinMass.mem_levelLaw
#print axioms Traffic.V2.PinMass.weight_le
#print axioms Traffic.V2.PinMass.c_pos
#print axioms Traffic.V2.PinMass.right_mass_lower
#print axioms Traffic.V2.PinMass.mass_lower
