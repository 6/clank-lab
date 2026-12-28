import LogWidth
import NeighborMass

/-! Exact CDF masses of two adjacent cells at a common time. -/
namespace Traffic.V2.WidthMass
noncomputable section
open Real Offsets LogWidth

/-- Clock boundary for level l. The order reverses when subtracting from T. -/
def edge (T τ ν : ℝ) (l : ℕ) : ℝ :=
  T - Band.roundedLog ν ((l : ℝ) * τ)

/-- The exact mass between consecutive clock boundaries, without clipping. -/
def mass (γ κ m T τ ν : ℝ) (l : ℕ) : ℝ :=
  cdf γ κ m (edge T τ ν l) - cdf γ κ m (edge T τ ν (l + 1))

/-- All three neighbor estimates for a single pair of cells. -/
structure Bounds (γ κ m T τ ν : ℝ) (l : ℕ) : Prop where
  nonneg : 0 ≤ mass γ κ m T τ ν l
  next_nonneg : 0 ≤ mass γ κ m T τ ν (l + 1)
  right : m ≤ edge T τ ν (l + 2) →
    (l : ℝ) * τ * mass γ κ m T τ ν l ≤
      ((l : ℝ) * τ + τ) * mass γ κ m T τ ν (l + 1)
  excess :
    (l : ℝ) * τ * mass γ κ m T τ ν l -
      ((l : ℝ) * τ + τ) * mass γ κ m T τ ν (l + 1) ≤
        4 * κ * τ * mass γ κ m T τ ν l
  drop :
    ((l : ℝ) * τ + τ) * (mass γ κ m T τ ν (l + 1) - mass γ κ m T τ ν l) ≤
      8 * γ * τ * mass γ κ m T τ ν (l + 1)

variable {γ κ m T τ ν ξ : ℝ} {l : ℕ}

/-- A sufficient condition for the entire pair to lie on the right of the mode. -/
theorem right_edge (hτ : 0 < τ) (hν : 0 < ν)
    (he : (↑(l + 2) : ℝ) * τ ≤ exp (T - m - ν)) :
    m ≤ edge T τ ν (l + 2) := by
  have hh := (log_le_iff_le_exp (by positivity : 0 < (↑(l + 2) : ℝ) * τ)).2 he
  unfold edge
  linarith only [hh, (Band.roundedLog_bounds hν ((↑(l + 2) : ℝ) * τ)).2]

theorem Bounds.right_of_exp (b : Bounds γ κ m T τ ν l) (hτ : 0 < τ) (hν : 0 < ν)
    (he : (↑(l + 2) : ℝ) * τ ≤ exp (T - m - ν)) :
    (l : ℝ) * τ * mass γ κ m T τ ν l ≤
      ((l : ℝ) * τ + τ) * mass γ κ m T τ ν (l + 1) :=
  b.right (right_edge hτ hν he)

private theorem compare_pair {p A B : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hs : 32 * (1 + γ + κ) * τ ≤ ξ) (hp : ξ ≤ p)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : p * A - (p + τ) * B ≤ 4 * κ * τ * A)
    (hd : (p + τ) * (B - A) ≤ 8 * γ * τ * B) :
    A / 2 ≤ B ∧ B ≤ 2 * A := by
  have ht := hs.trans hp
  have hg := mul_pos hγ hτ
  have hk := mul_pos hκ hτ
  have hq : 0 < p + τ := by linarith only [ht, hg, hk, hτ]
  have hu : p + τ ≤ 2 * (p - 4 * κ * τ) := by linarith only [ht, hg, hk, hτ]
  have hv : 16 * γ * τ ≤ p + τ := by linarith only [ht, hg, hk, hτ]
  constructor
  · apply le_of_mul_le_mul_left _ hq
    linarith only [hx, mul_le_mul_of_nonneg_right hu ha]
  · apply le_of_mul_le_mul_left _ hq
    linarith only [hd, mul_le_mul_of_nonneg_right hv hb]

/-- Above the lower cutoff the two masses are within a factor of two,
including pairs crossing the mode. -/
theorem Bounds.comparable (b : Bounds γ κ m T τ ν l)
    (hγ : 0 < γ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hs : 32 * (1 + γ + κ) * τ ≤ ξ) (hp : ξ ≤ (l : ℝ) * τ) :
    mass γ κ m T τ ν l / 2 ≤ mass γ κ m T τ ν (l + 1) ∧
      mass γ κ m T τ ν (l + 1) ≤ 2 * mass γ κ m T τ ν l :=
  compare_pair hγ hκ hτ hs hp b.nonneg b.next_nonneg b.excess b.drop

private theorem width_eq (T τ ν : ℝ) (l : ℕ) :
    edge T τ ν l - edge T τ ν (l + 1) = W τ ν l := by
  unfold edge W
  ring

/-- One mesh threshold works for every pair starting in [1,L], uniformly
in the time, the mode, and both positive rates. -/
theorem exists_mesh (hτ : 0 < τ) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, 0 < ν → ν < ε → ∀ l : ℕ, 1 ≤ l → l ≤ L →
      ∀ γ κ m T : ℝ, 0 < γ → 0 < κ → Bounds γ κ m T τ ν l := by
  obtain ⟨ε, hε, hmesh⟩ := LogWidth.exists_mesh hτ (L + 1)
  refine ⟨ε, hε, ?_⟩
  intro ν hν hνε l hl hlL γ κ m T hγ hκ
  obtain ⟨hlo, hhi, hdec, hw⟩ := hmesh ν hν hνε l hl (Nat.le_succ_of_le hlL)
  have hn := (hmesh ν hν hνε (l + 1) (Nat.succ_pos l) (Nat.succ_le_succ hlL)).1
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlp : 0 < (l : ℝ) := by linarith only [hl']
  have htp : τ ≤ (l : ℝ) * τ := le_mul_of_one_le_left hτ.le hl'
  have hxy : edge T τ ν (l + 2) ≤ edge T τ ν (l + 1) := by
    apply sub_nonneg.mp
    rw [width_eq]
    exact le_trans (by positivity) hn
  have hyz : edge T τ ν (l + 1) ≤ edge T τ ν l := by
    apply sub_nonneg.mp
    rw [width_eq]
    exact le_trans (by positivity) hlo
  have hba : edge T τ ν (l + 1) - edge T τ ν (l + 2) ≤
      edge T τ ν l - edge T τ ν (l + 1) := by
    rw [width_eq, width_eq]
    exact hdec
  have hscale : (l : ℝ) * τ * (edge T τ ν l - edge T τ ν (l + 1)) ≤
      ((l : ℝ) * τ + τ) * (edge T τ ν (l + 1) - edge T τ ν (l + 2)) := by
    rw [width_eq, width_eq]
    rw [Nat.cast_succ] at hw
    linarith only [mul_le_mul_of_nonneg_right hw hτ.le]
  have hspan : edge T τ ν l - edge T τ ν (l + 1) ≤ 2 * τ / ((l : ℝ) * τ) := by
    rw [width_eq, mul_div_mul_right _ _ hτ.ne']
    exact hhi
  exact ⟨(cdf_diff hγ hκ hyz).1, (cdf_diff hγ hκ hxy).1,
    neighbor_right hγ hκ hxy hyz hτ htp hscale,
    neighbor_excess hγ hκ hxy hyz hτ htp hba hscale hspan,
    neighbor_drop hγ hκ hxy hyz hτ htp hba hspan⟩

end
end Traffic.V2.WidthMass

#print axioms Traffic.V2.WidthMass.exists_mesh
#print axioms Traffic.V2.WidthMass.right_edge
#print axioms Traffic.V2.WidthMass.Bounds.right_of_exp
#print axioms Traffic.V2.WidthMass.Bounds.comparable
