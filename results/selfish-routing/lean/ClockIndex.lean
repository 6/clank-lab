import ChargeMean

/-! The offset atom at which a moving step ties a fixed step,
including the two different tie conventions. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule Function
noncomputable section
variable (d : Data) (x : Fin d.g.m → ℕ) (j : ℕ)
    (a b : Keys.Label d.g.m)

/-- Height of a step on the integer clock, apart from its offset. -/
def height (l : ℕ) : ℤ := ⌈log (l * d.C.τ) / d.C.ν⌉
def position : ℤ := d.height a.2 + (j:ℤ) * a.1.val
/-- Vary a and hold b fixed. This index is allowed to lie outside the support. -/
def tie : ℤ := (x b.1 : ℤ) + d.position j b - d.position j a

theorem at_clock :
    keyTime d.C x j a = ((x a.1 : ℝ) - d.clip + d.position j a) * d.C.ν := by
  unfold keyTime y Band.roundedLog
  change ((x a.1 : ℝ) - d.clip) * d.C.ν + (d.height a.2:ℝ) * d.C.ν +
    (j * d.C.ν) * a.1.val = _
  simp only [position, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

theorem gap_update (hne : a.1 ≠ b.1) (u : ℕ) :
    keyTime d.C (update x a.1 u) j b - keyTime d.C (update x a.1 u) j a =
      ((d.tie x j a b : ℝ) - u) * d.C.ν := by
  rw [at_clock, at_clock, update_self, update_of_ne (Ne.symm hne), tie]
  push_cast
  ring

theorem forward_band (hb : b.1 < a.1) (u : ℕ) :
    let x' := update x a.1 u
    let t := keyTime d.C x' j b - keyTime d.C x' j a
    0 < t ∧ t ≤ ((a.1.val:ℝ) - b.1.val)*d.C.ν ↔
      (u:ℤ) ∈ Ico (d.tie x j a b - (a.1.val - b.1.val : ℕ)) (d.tie x j a b) := by
  dsimp only
  have hν := d.sizes.hν
  rw [d.gap_update x j a b hb.ne', mul_pos_iff_of_pos_right hν, sub_pos,
    mul_le_mul_iff_left₀ hν, mem_Ico, Int.natCast_sub hb.le]
  rw [and_comm]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · rw [sub_le_comm] at hl
      exact_mod_cast hl
    · exact_mod_cast hu
  · rintro ⟨hl,hu⟩
    rw [sub_le_comm]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem reverse_band (hb : b.1 < a.1) (u : ℕ) :
    let x' := update x b.1 u
    let t := keyTime d.C x' j b - keyTime d.C x' j a
    0 < t ∧ t ≤ ((a.1.val:ℝ) - b.1.val)*d.C.ν ↔
      (u:ℤ) ∈ Ioc (d.tie x j b a) (d.tie x j b a + (a.1.val - b.1.val : ℕ)) := by
  dsimp only
  have hν := d.sizes.hν
  rw [← neg_sub, d.gap_update x j b a hb.ne, ← neg_mul, neg_sub,
    mul_pos_iff_of_pos_right hν, sub_pos, mul_le_mul_iff_left₀ hν, mem_Ioc,
    Int.natCast_sub hb.le, sub_le_iff_le_add']
  exact_mod_cast Iff.rfl

def width (l : ℕ) : ℤ := d.height (l+1) - d.height l

theorem level_band (hne : a.1 ≠ b.1) (u : ℕ) :
    let x' := update x a.1 u
    keyTime d.C x' j a < keyTime d.C x' j b ∧
      keyTime d.C x' j b ≤ keyTime d.C x' j (a.1,a.2+1) ↔
      (u:ℤ) ∈ Ico (d.tie x j a b - d.width a.2) (d.tie x j a b) := by
  dsimp only
  have hν := d.sizes.hν
  rw [← sub_pos, d.gap_update x j a b hne, ← sub_nonpos,
    d.gap_update x j (a.1,a.2+1) b hne, mul_pos_iff_of_pos_right hν, sub_pos,
    ← not_lt, mul_pos_iff_of_pos_right hν, not_lt, sub_nonpos, mem_Ico]
  have e : d.tie x j (a.1,a.2+1) b = d.tie x j a b - d.width a.2 := by
    simp only [tie, width, position]
    ring
  rw [e, and_comm]
  exact_mod_cast Iff.rfl

/-- The clearance test concerns only the frozen coordinates. -/
def clearAt : Prop :=
  ∀ c ∈ E d.C x, c.1 ≠ a.1 → c.1 ≠ b.1 →
    3 * (d.g.m:ℝ) * d.C.ν < |keyTime d.C x j c - keyTime d.C x j b|

theorem clearAt_update (hne : a.1 ≠ b.1) (u : ℕ) (h : d.clearAt x j a b) :
    d.clearAt (update x a.1 u) j a b := by
  intro c hc hca hcb
  rw [memE, y, update_of_ne hca] at hc
  have he : c ∈ E d.C x := (memE ..).mpr hc
  simp only [keyTime, y, update_of_ne hca, update_of_ne hne.symm]
  exact h c he hca hcb

theorem forward_cross (hb : b.1 < a.1) (u k : ℕ) (h : d.clearAt x j a b)
    (he : a ∈ E d.C (update x a.1 u)) (he' : b ∈ E d.C x)
    (hs : Margins.block d.C.D k a.1 = Margins.block d.C.D k b.1)
    (hu : (u:ℤ) ∈ Ico (d.tie x j a b - (a.1.val - b.1.val : ℕ)) (d.tie x j a b)) :
    Crossing d.C (update x a.1 u) k j a b := by
  obtain ⟨hp,hl⟩ := (d.forward_band x j a b hb u).mpr hu
  refine ⟨he,?_,hb,hs,hp,hl,b,Or.inr rfl,d.clearAt_update x j a b hb.ne' u h⟩
  rw [memE, y, update_of_ne hb.ne]
  exact (memE ..).mp he'

theorem reverse_cross (hb : b.1 < a.1) (u k : ℕ) (h : d.clearAt x j b a)
    (he : a ∈ E d.C x) (he' : b ∈ E d.C (update x b.1 u))
    (hs : Margins.block d.C.D k a.1 = Margins.block d.C.D k b.1)
    (hu : (u:ℤ) ∈ Ioc (d.tie x j b a) (d.tie x j b a + (a.1.val - b.1.val : ℕ))) :
    Crossing d.C (update x b.1 u) k j a b := by
  obtain ⟨hp,hl⟩ := (d.reverse_band x j a b hb u).mpr hu
  refine ⟨?_,he',hb,hs,hp,hl,a,Or.inl rfl,?_⟩
  · rw [memE, y, update_of_ne hb.ne']
    exact (memE ..).mp he
  · exact fun c hc hca hcb => d.clearAt_update x j b a hb.ne u h c hc hcb hca

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.at_clock
#print axioms Traffic.V2.Dyadic.Data.gap_update
#print axioms Traffic.V2.Dyadic.Data.forward_band
#print axioms Traffic.V2.Dyadic.Data.reverse_band
#print axioms Traffic.V2.Dyadic.Data.level_band
#print axioms Traffic.V2.Dyadic.Data.clearAt_update
#print axioms Traffic.V2.Dyadic.Data.forward_cross
#print axioms Traffic.V2.Dyadic.Data.reverse_cross
