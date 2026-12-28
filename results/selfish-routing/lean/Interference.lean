import ClockIndex
import Collision

/-! Discard failures of clearance only after taking the expectation.
The charge can restrict the offsets arbitrarily, provided it never
uses a clipped bin at a third site. -/
namespace Traffic.V2.Dyadic.Data
open Finset Law Schedule Function
open scoped Classical
noncomputable section
variable (d : Data) (j : ℕ) (a b : Keys.Label d.g.m)

def interiorExcept (x : Fin d.g.m → ℕ) :=
  ∀ i, i ≠ a.1 → i ≠ b.1 → 0 < x i ∧ x i < 2*d.clip

def interference (x : Fin d.g.m → ℕ) :=
  d.interiorExcept a b x ∧ ¬d.clearAt x j a b

def errorRate :=
  (d.g.m:ℝ) * d.C.L * ((2 * ((3*d.g.m:ℕ):ℝ) + 1) * (1/d.δ^2) * d.C.ν)

theorem interference_chance :
    d.offsets.chance (d.interference j a b) ≤ d.errorRate := by
  refine le_trans (d.offsets.sub ?_)
    (Collision.offsets_partners d.C d.clip d.hd d.hκ d.sizes.hν rfl b j (3*d.g.m))
  intro x _ hx
  obtain ⟨hi,hc⟩ := hx
  unfold clearAt at hc
  push Not at hc
  obtain ⟨c,he,hca,hcb,h⟩ := hc
  refine ⟨c,he,hcb,(hi c.1 hca hcb).1,(hi c.1 hca hcb).2,?_⟩
  rw [abs_sub_comm]
  simpa using h

theorem interior_update {x : Fin d.g.m → ℕ} (u : ℕ) :
    d.interiorExcept a b (update x a.1 u) ↔ d.interiorExcept a b x := by
  constructor <;> intro h i ha hb
  · have hh := h i ha hb
    rwa [update_of_ne ha] at hh
  · rw [update_of_ne ha]
    exact h i ha hb

theorem charge_clear (F G : (Fin d.g.m → ℕ) → ℝ) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hg : ∀ x, 0 ≤ G x)
    (hf : ∀ x, F x ≤ M) (hi : ∀ x, 0 < F x → d.interiorExcept a b x)
    (h : ∀ x ∈ d.offsets.S, d.interiorExcept a b x → d.clearAt x j a b →
      d.P.avg (fun u => F (update x a.1 u)) ≤
        c * d.P.avg (fun u => G (update x a.1 u))) :
    d.offsets.avg F ≤ c * d.offsets.avg G + M * d.errorRate := by
  refine d.refresh_bound a.1 F G (fun x => M * flag (d.interference j a b x)) _ _ ?_ ?_
  · rw [Law.scale]
    exact mul_le_mul_of_nonneg_left (d.interference_chance j a b) hM
  intro x hx
  have h₀ : 0 ≤ c * d.P.avg (fun u => G (update x a.1 u)) :=
    mul_nonneg hc (sum_nonneg fun u hu => mul_nonneg (d.P.prob u hu) (hg _))
  have h₁ := mul_nonneg hM (nn (d.interference j a b x))
  by_cases ht : d.interiorExcept a b x
  · by_cases he : d.clearAt x j a b
    · exact (h x hx ht he).trans (le_add_of_nonneg_right h₁)
    rw [yes (show d.interference j a b x from ⟨ht,he⟩), mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left h₀)
    calc
      _ ≤ d.P.avg (fun _ => M) := d.P.mono fun _ _ => hf _
      _ = _ := d.P.const M
  · refine le_trans ?_ (add_nonneg h₀ h₁)
    calc
      _ ≤ d.P.avg (fun _ => 0) := by
        apply d.P.mono
        intro u _
        exact le_of_not_gt fun hu => ht ((d.interior_update a b u).mp (hi _ hu))
      _ = _ := d.P.const 0

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.interference_chance
#print axioms Traffic.V2.Dyadic.Data.interior_update
#print axioms Traffic.V2.Dyadic.Data.charge_clear
