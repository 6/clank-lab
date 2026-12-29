import Oler
import Consequences

/-! Theorem 1 and numerical consequences of the lower bound. -/
namespace TrianglePacking
open Filter Topology

theorem tight (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ c m) :
    Tendsto (fun m => L (T m+c m) - ((m : ℝ)-1)) atTop (𝓝 0) ↔
    Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0) :=
  main_of_oler oler c hc

theorem fixed {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun m => L (T m+c) - ((m : ℝ)-1)) atTop (𝓝 0) :=
  fixed_cost oler hc

theorem full {m : ℕ} (hm : 1 ≤ m) : L (T m) = (m : ℝ) - 1 := oler.full hm

theorem one_disk (m : ℕ) : 1 / ((m : ℝ)+1) ≤ L (T m+1) - ((m : ℝ)-1) := oler.one m

theorem Fits.side_nonneg {n : ℕ} {x : ℝ} (h : Fits n x) (hn : 0 < n) : 0 ≤ x := by
  obtain ⟨P,rfl,hw,-⟩ := h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hn
  obtain ⟨hy,hl,hr⟩ := hw a ha
  have hx : 0 ≤ √3*x := by linarith
  exact nonneg_of_mul_nonneg_right hx (by positivity : 0 < √3)

/-- In a feasible packing with a positive increment, the excess condition
in the pattern comparisons follows from the geometry alone. -/
theorem Fits.excess_nonneg {m c : ℕ} {s : ℝ} (h : Fits (T m+c) ((m : ℝ)-1+s))
    (hc : 1 ≤ c) : 0 ≤ s := by
  have hl := (oler.lower m c).1
  unfold cost at hl
  linarith [h.L_le (h.side_nonneg (by omega))]

theorem all_q_packings :
    ∃ p₀ : ℕ, ∀ p q : ℕ, p₀ ≤ p → 1 ≤ q →
      let m := (p+1)*(q+1)-2
      ∀ (s : ℝ) (u w e : ℕ → ℝ), Fits (T m+q) ((m : ℝ)-1+s) →
        Pattern p q s u w e → L (T m+q) < (m : ℝ)-1+s := by
  obtain ⟨p₀,h⟩ := all_q
  refine ⟨p₀,fun p q hp hq s u w e hf pat => ?_⟩
  have hlt := h p q hp hq s u w e (hf.excess_nonneg hq) pat
  unfold cost at hlt
  linarith

end TrianglePacking
