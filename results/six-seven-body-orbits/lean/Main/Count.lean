import Main.Separation
import Binding.Tidal
import Binding.Lipschitz

noncomputable section
namespace SixSeven
open NBody Binding

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma swap_energy (q u : Config (Fin n)) (i j : Fin n) :
    binding hm q u i j = binding hm q u j i := by
  simp only [binding,massesAt,PairMass.energy,PairMass.μ,PairMass.total,newton]
  rw [norm_sub_rev (u j),norm_sub_rev (q j),mul_comm (m i),add_comm (m i)]

omit [Setting] in
lemma pair_sum {i j : Fin n} (hij : i < j) (f : Fin n → Fin n → ℝ)
    (h : ∀ l b, l < b → ¬ (l = i ∧ b = j) → f l b = 0) :
    (∑ l, ∑ b ∈ Finset.Ioi l, f l b) = f i j := by
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_eq_single_of_mem j (Finset.mem_Ioi.mpr hij)
      fun b hb hne => h i b (Finset.mem_Ioi.mp hb) fun hp => hne hp.2
  · exact fun l _ hne => Finset.sum_eq_zero fun b hb =>
      h l b (Finset.mem_Ioi.mp hb) fun hp => hne hp.1
  · simp

lemma count_single (t : Triple n) {q : Config (Fin n)} (u : Config (Fin n))
    {v R : ℝ} (hα : α = 1) (hv : 0 < v) (ha : t.Apart q R)
    (hr : ∀ i j, (massesAt hm i j).hardRadius / v^2 < R)
    {G : ℝ → ℝ} (hG : Cutoff G) :
    count hm G v q u = G (t.e hm q u / v^2) := by
  let f := fun l b => G (binding hm q u l b / v^2)
  have h (l b : Fin n) (hl : l < b) (hp : ¬ t.Pair l b) : f l b = 0 := by
    apply hG.zero
    by_contra! he
    have hb := (div_lt_iff₀ (sq_pos_of_pos hv)).mp he
    have hs := hard_length hm hα hv (i := l) (j := b) (q := q) (u := u) (by linarith [sq_nonneg v])
    exact (hr l b).not_ge ((ha l b hl.ne hp).trans hs)
  rcases t.hij.lt_or_gt with h'|h'
  · exact pair_sum h' f (fun l b hl hn => h l b hl (by
      rintro (h|⟨rfl,rfl⟩)
      · exact hn h
      · exact hl.not_ge h'.le))
  · rw [Triple.e, swap_energy hm q u t.i t.j]
    exact pair_sum h' f (fun l b hl hn => h l b hl (by
      rintro (⟨rfl,rfl⟩|h)
      · exact hl.not_ge h'.le
      · exact hn h))

end SixSeven
