import KeyRow
import Isolated

/-! Recover a clock interval from the height of a later site just before a label. -/
namespace Traffic.V2.Schedule
open Finset
noncomputable section

/-- The initial height is one step. The labels in an initial segment start at level two. -/
private theorem row_threshold {m L : ℕ} {i : Fin m} {S : Finset (Keys.Label m)}
    {P : ℕ → Prop}
    (hmem : ∀ u l, (u, l) ∈ S ↔ u = i ∧ 2 ≤ l ∧ l ≤ L ∧ P l)
    (hdown : ∀ {l t}, 2 ≤ l → l ≤ t → t ≤ L → P t → P l)
    {n : ℕ} (hn : 2 ≤ n) (hnL : n ≤ L) :
    n ≤ #S + 1 ↔ P n := by
  constructor
  · intro h
    by_contra hno
    have sub : S ⊆ Stairs.levels i (n - 2) := by
      rintro ⟨u, l⟩ hl
      obtain ⟨hu, hlo, hhi, hp⟩ := (hmem u l).mp hl
      have hlt : l < n := lt_of_not_ge fun hnl => hno (hdown hn hnl hhi hp)
      exact Stairs.mem_levels.mpr ⟨hu, hlo, by omega⟩
    have hc := card_le_card sub
    rw [Stairs.levels, card_map, card_range] at hc
    omega
  · intro hp
    have sub : Stairs.levels i (n - 1) ⊆ S := by
      rintro ⟨u, l⟩ hl
      obtain ⟨hu, hlo, hhi⟩ := Stairs.mem_levels.mp hl
      have hln : l ≤ n := by omega
      exact (hmem u l).mpr ⟨hu, hlo, hln.trans hnL, hdown hlo hln hnL hp⟩
    have hc := card_le_card sub
    rw [Stairs.levels, card_map, card_range] at hc
    omega

variable {g : Grid} {α : Type} {C : Config g α} {x : Fin g.m → α}
  {k j : ℕ} {a b : Keys.Label g.m}

/-- In the same block the earlier site wins ties. Thus equality at the lower
endpoint excludes the band, while equality at the upper endpoint includes it. -/
theorem beforeKey_band_iff (r : Regular C) (hf : fineClock C)
    (ha : 2 ≤ a.2) (haL : a.2 < C.L) (hb : b ∈ E C x)
    (hlt : b.1 < a.1) (hs : Margins.block C.D k a.1 = Margins.block C.D k b.1)
    (hd : C.D ≤ a.1.val) (z : ℝ) (q : ℕ) :
    beforeKey C (mesh C z k j q) x b a.1 = (a.2 : ℝ) * C.τ ↔
      keyTime C x j a < keyTime C x j b ∧
      keyTime C x j b ≤ keyTime C x j (a.1, a.2 + 1) := by
  let S := (E C x).filter fun c => c.1 = a.1 ∧
    Keys.key C.D k (y C x) (j * C.ν) c < Keys.key C.D k (y C x) (j * C.ν) b
  let P := fun l => keyTime C x j (a.1, l) < keyTime C x j b
  have hmem : ∀ u l, (u, l) ∈ S ↔ u = a.1 ∧ 2 ≤ l ∧ l ≤ C.L ∧ P l := by
    intro u l
    rw [show (u, l) ∈ S ↔ _ from mem_filter, memE, Keys.before]
    simp only
    constructor
    · rintro ⟨⟨⟨_, hlo, hhi⟩, _⟩, rfl, hkey⟩
      refine ⟨rfl, hlo, hhi, ?_⟩
      rcases hkey with h | ⟨_, h | ⟨_, h⟩⟩
      · exact (h.ne hs).elim
      · exact h
      · have htie : toLex b < toLex (a.1, l) := Prod.Lex.lt_iff.mpr (Or.inl hlt)
        exact (htie.asymm h).elim
    · rintro ⟨rfl, hlo, hhi, hp⟩
      -- Removing the larger clock shift keeps the later site's base time below the cutoff.
      have hshift := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (show b.1.val ≤ a.1.val from hlt.le) : (b.1.val : ℝ) ≤ a.1.val)
        (mul_nonneg (Nat.cast_nonneg j) hf.1.le)
      have hy : y C x (a.1, l) ≤ h C := by
        have hyb := ((memE C x b).mp hb).2
        change y C x (a.1, l) + (j * C.ν) * a.1.val < y C x b + (j * C.ν) * b.1.val at hp
        linarith only [hp, hshift, hyb]
      exact ⟨⟨⟨hd, hlo, hhi⟩, hy⟩, rfl, Or.inr ⟨hs, Or.inl hp⟩⟩
  have hdown : ∀ {l t}, 2 ≤ l → l ≤ t → t ≤ C.L → P t → P l := by
    intro l t hl hlt' ht hp
    rcases hlt'.eq_or_lt with rfl | hlt'
    · exact hp
    have hsep := Band.roundedLog_separated (by omega : 0 < l) hlt' ht r.ht hf.1 hf.2
    have hν := hf.1
    have hlog := sub_pos.mp (lt_of_le_of_lt (by positivity) hsep)
    exact lt_trans (add_lt_add_left (add_lt_add_right hlog _) _) hp
  have h₁ : a.2 ≤ #S + 1 ↔ keyTime C x j a < keyTime C x j b :=
    row_threshold hmem hdown ha haL.le
  have h₂ : a.2 + 1 ≤ #S + 1 ↔ P (a.2 + 1) :=
    row_threshold hmem hdown (by omega) haL
  change start C (mesh C z k j q) a.1 + (#S : ℝ) * C.τ = _ ↔ _
  rw [start, ite_eq_right (not_lt.mpr hd), add_comm, ← add_one_mul, ← Nat.cast_add_one,
    mul_left_inj' r.ht.ne', Nat.cast_inj, ← h₁, ← not_lt (a := keyTime C x j (a.1, a.2 + 1))]
  change #S + 1 = a.2 ↔ a.2 ≤ #S + 1 ∧ ¬ P (a.2 + 1)
  rw [← h₂]
  omega

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.beforeKey_band_iff
