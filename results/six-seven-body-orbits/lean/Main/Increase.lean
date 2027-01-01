import Binding.Replacement
import Main.Decay

/-! Summation in the proof of Theorem 1. A fast crossing must be paid
for by an outgoing integral. For a slow crossing we charge elapsed time.
The pointwise inequalities and fast integral estimate remain inputs. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter Binding
open scoped Topology

variable {n r : ℕ}

def slow (n : ℕ) (v : ℝ) := v ^ (1.20 : ℝ) / (s n v * v^2)

lemma total_duration {V : Fin r → Visit n} {stop : ℝ}
    (h : ∀ i, left V i ≤ right V stop i) :
    (∑ i, ((V i).exit - (V i).entry)) ≤ stop := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (right V stop)] at ht
  simp only [right, left, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero,
    Fin.cons_succ] at ht
  rw [Finset.sum_sub_distrib]
  linarith

variable [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def charge (G : ℝ → ℝ) (v K : ℝ) (q u : ℝ → Config (Fin n))
    (b : Visit n) (fast : ℝ) : Prop :=
  let B := fun t => count hm G v (q t) (u t)
  let H := fun t => b.triple.Hstar hm (q t) (u t) / v^2
  B b.exit - B b.entry ≤ K * (|H b.exit - H b.entry| +
    (b.exit - b.entry) * slow n v + fast)

def CrossingEstimate (G : ℝ → ℝ) (M T C : ℝ) (η : ℝ → ℝ) : Prop :=
  ∃ (K : ℝ) (δ : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
    0 < K ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ {r : ℕ} (V : Fin r → Visit n) (stop : ℝ) (q u : ℝ → Config (Fin n)),
        (q 0, u 0) = z → Schedule hm v C (η v) T stop q u V →
          ∃ fast : Fin r → ℝ, (∀ i, 0 ≤ fast i) ∧ (∑ i, fast i) ≤ δ v ∧
            ∀ i, charge hm G v K q u (V i) (fast i)

theorem total_increase {G : ℝ → ℝ} {v C T stop K L η δ ρ : ℝ}
    {q u : ℝ → Config (Fin n)} {V : Fin r → Visit n} {B : Fin (r+1) → ℝ → ℝ}
    (hv : 0 < v) (hK : 0 < K) (hL : 0 < L)
    (hs : Schedule hm v C η T stop q u V)
    (hr : Replacement hm G v stop (L * endpoint n v) δ q u V B)
    {fast : Fin r → ℝ} (hfast : (∑ i, fast i) ≤ ρ)
    (hc : ∀ i, charge hm G v K q u (V i) (fast i)) :
    1 ≤ max δ 0 + K * (max η 0 + T * slow n v + ρ) +
      (2*C*L) * ((1 + T*v/s n v) * endpoint n v) := by
  have ho : ∀ i, (V i).entry ≤ (V i).exit := by
    intro i
    obtain ⟨_,⟨h,h'⟩,_⟩ := (hs.visits i).deep
    exact h.le.trans h'.le
  have hh := variation_abs_sum ho hs.variation
  have hd := (total_duration hs.ordered).trans hs.stop_mem.2
  have hp := s_pos n hv
  have hslow : 0 ≤ slow n v := by unfold slow; positivity
  have he : 0 ≤ endpoint n v := by unfold endpoint; positivity
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  dsimp only at hb
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hb
  refine (replacement_increase hm hs.ordered hr).trans (add_le_add (add_le_add le_rfl
    (hb.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add hh (mul_le_mul_of_nonneg_right hd hslow)) hfast) hK.le))) ?_)
  exact (mul_le_mul_of_nonneg_right hs.count
    (show 0 ≤ 2 * (L * endpoint n v) by positivity)).trans_eq (by ring)

end SixSeven
