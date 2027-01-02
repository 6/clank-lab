import Poly

namespace BlackBox
open Separation Separation.Batch Finset
open scoped Classical
noncomputable section
variable {X : Type} {n q : ℕ} {o : Family 1 n → X → Bool}

lemma one (hn : 0 < n) (ho : Local o) (a : Tree X (V n) q) :
    (∑ x : Space 1 n, ind (Wins a (o (full x)) (full x 0))) ≤
      (Fintype.card (Space 1 n):ℚ) * (2 * ((q:ℚ)+1) / n) := by
  let T := test ho (fun _ => a)
  have sub (x : Space 1 n) : failed T 0 x → 1 ≤ (misses T x).card :=
    fun h => card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have ht := tail T hn 1 ∅ (fun _ => True) (by intro; intros; rfl)
  have hb : mass (failed T 0) ≤ (Fintype.card (Space 1 n):ℚ)*(((q:ℚ)+1)/n) := by
    refine (mass_mono sub).trans ?_
    simpa [mass] using ht
  refine (mass_mono (r:=fun x => T.good 0 (full x))
    (fun x h => ⟨h,x 0,rfl⟩)).trans ((half T hn 0).trans ?_)
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by ring_nf; exact le_rfl)

/-- The strategy can be arbitrarily large, with no description bound.
It is fixed before the input. The observation interface can return any
bit with a one-row certificate at each assignment. -/
theorem direct (hn : 0 < n) (ho : Local o) {C : Type} [Fintype C]
    (p : C → ℚ) (hp : ∀ c, 0 ≤ p c) (hm : ∑ c, p c = 1)
    (a : C → Tree X (V n) q) :
    ∃ x : Space 1 n,
      chance p (fun c => Wins (a c) (o (full x)) (full x 0)) ≤ 2*((q:ℚ)+1)/n := by
  let f := fun x c => Wins (a c) (o (full x)) (full x 0)
  have hs : (∑ x, chance p (f x)) ≤ ∑ _x : Space 1 n, 2*((q:ℚ)+1)/n := by
    have h := sum_le_sum (s:=univ) fun c _ => mul_le_mul_of_nonneg_left
      (one hn ho (a c)) (hp c)
    rw [← sum_mul,hm,one_mul] at h
    simp only [mul_sum,ind,mul_ite,mul_one,mul_zero] at h
    unfold chance f
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul]
    exact h
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨x,hx⟩

#print axioms direct
end
end BlackBox
