import TripleLaw
import Resample

/-! Bound a tested average by resampling only the edited coordinates.
A fiber needs an estimate only if some live point in it passes the test. -/

namespace Traffic.V2.TripleLaw
open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem live_iff (P : ι → Law α) {x : ι → α} :
    (prod P).live x ↔ ∀ i, (P i).live (x i) := by
  constructor
  · rintro ⟨hx, hp⟩ i
    have hi := (mem P).mp hx i
    refine ⟨hi, ((P i).prob _ hi).lt_of_ne ?_⟩
    intro hz
    apply hp.ne'
    change (∏ j, (P j).μ (x j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz.symm
  · intro h
    refine ⟨(mem P).mpr fun i => (h i).1, ?_⟩
    exact Finset.prod_pos fun i _ => (h i).2

private theorem live_update (P : ι → Law α) {x : ι → α} {i : ι} {a : α}
    (hx : (prod P).live x) (ha : (P i).live a) :
    (prod P).live (update x i a) := by
  apply (live_iff P).mpr
  intro u
  by_cases hu : u = i
  · subst u
    rw [update_self]
    exact ha
  · rw [update_of_ne hu]
    exact (live_iff P).mp hx u

/-- The resampling operator preserves the average and only compares values
at live points related to the original point by R. -/
private theorem tested_avg {ω : Type} (Q : Law ω) (R : ω → ω → Prop)
    (K : (ω → ℝ) → ω → ℝ)
    (refreshK : ∀ g, Q.avg g = Q.avg (K g))
    (constK : ∀ c x, K (fun _ => c) x = c)
    (monoK : ∀ x, Q.live x → ∀ g h : ω → ℝ, (∀ y, Q.live y → R x y → g y ≤ h y) →
      K g x ≤ K h x)
    (f : ω → ℝ) (test : ω → Prop) {err : ℝ} (herr : 0 ≤ err) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, Q.live x → (∃ y, Q.live y ∧ test y ∧ R x y) → K f x ≤ err) :
    Q.avg (fun x => Law.flag (test x) * f x) ≤ err := by
  rw [refreshK]
  refine le_trans (Q.mono_live (g := fun _ => err) ?_) (Q.const err).le
  intro x hx
  by_cases hit : ∃ y, Q.live y ∧ test y ∧ R x y
  · refine le_trans (monoK x hx _ f ?_) (h x hx hit)
    intro y _ _
    by_cases hy : test y
    · rw [Law.yes hy, one_mul]
    · rw [Law.no hy, zero_mul]
      exact hf y
  · refine le_trans (monoK x hx _ (fun _ => 0) ?_) ((constK 0 x).le.trans herr)
    intro y hy hr
    have hn : ¬test y := fun ht => hit ⟨y, hy, ht, hr⟩
    rw [Law.no hn, zero_mul]

variable (P : ι → Law ℕ)

/-- Resample coordinate i on each fiber meeting the live part of the test. -/
theorem edit_avg (i : ι) (f : (ι → ℕ) → ℝ) (test : (ι → ℕ) → Prop)
    {err : ℝ} (herr : 0 ≤ err) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, (prod P).live x →
      (∃ y, (prod P).live y ∧ test y ∧ ∀ u, u ≠ i → x u = y u) →
      (P i).avg (fun a => f (update x i a)) ≤ err) :
    (prod P).avg (fun x => Law.flag (test x) * f x) ≤ err := by
  refine tested_avg (prod P) (fun x y => ∀ u, u ≠ i → x u = y u)
    (fun g x => (P i).avg (fun a => g (update x i a)))
    (refresh P i) (fun c _ => (P i).const c) ?_ f test herr hf h
  intro x hx g k hg
  apply (P i).mono_live
  intro a ha
  apply hg _ (live_update P hx ha)
  intro u hu
  rw [update_of_ne hu]

/-- Average first over a at i, then over b at j, updating i before j. -/
theorem edit_avg_pair (i j : ι) (_hij : i ≠ j)
    (f : (ι → ℕ) → ℝ) (test : (ι → ℕ) → Prop)
    {err : ℝ} (herr : 0 ≤ err) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, (prod P).live x →
      (∃ y, (prod P).live y ∧ test y ∧ ∀ u, u ≠ i → u ≠ j → x u = y u) →
      (P i).avg (fun a => (P j).avg (fun b => f (update (update x i a) j b))) ≤ err) :
    (prod P).avg (fun x => Law.flag (test x) * f x) ≤ err := by
  refine tested_avg (prod P) (fun x y => ∀ u, u ≠ i → u ≠ j → x u = y u)
    (fun g x => (P i).avg (fun a => (P j).avg (fun b => g (update (update x i a) j b))))
    (fun g => (refresh P j g).trans (refresh P i _)) ?_ ?_ f test herr hf h
  · intro c x
    simp only [Law.const]
  · intro x hx g k hg
    apply (P i).mono_live
    intro a ha
    apply (P j).mono_live
    intro b hb
    apply hg _ (live_update P (live_update P hx ha) hb)
    intro u hui huj
    rw [update_of_ne huj, update_of_ne hui]

end Traffic.V2.TripleLaw

#print axioms Traffic.V2.TripleLaw.live_iff
#print axioms Traffic.V2.TripleLaw.edit_avg
#print axioms Traffic.V2.TripleLaw.edit_avg_pair
