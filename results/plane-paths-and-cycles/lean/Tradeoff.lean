import Ship

namespace TwoAnchors
open Finset

/-- Every table of four-vertex tests satisfying the local rotation axioms
    has the path/cycle tradeoff. Both caps count vertices. -/
theorem tradeoff {V : Type} (S : Finset V) {R : Ranks V} {t : Table V}
    (num : Numbered R S.card) (g : Chart R t) {c p : ℕ} (hc : 1 ≤ c) (hp : c ≤ p)
    (cap : CycleCap S t c) (top : PathCap S t p) :
    S.card ≤ 2^137 * c^3 * p := by
  by_contra! large
  have hn : limit c p < S.card := large
  obtain ⟨h,_,size⟩ := room hc hp hn
  obtain ⟨K,clean,cov,rich⟩ := paint num (Rear t)
    (fun o ho x _ ob => rearOrders num g ho ob hc cap) hc hp hn
  obtain ⟨o,ho,b,_,ob,v,X,T,strips,rows,degree⟩ := block num cov clean h
  have s : Scene S R t o b X T := ⟨strips,num,g,ho,ob⟩
  exact s.contradiction cap top (s.witness hc hp cap size rich rows degree)

theorem path_bound {V : Type} (S : Finset V) {R : Ranks V} {t : Table V}
    (num : Numbered R S.card) (g : Chart R t) {p : ℕ} (hp : 1 ≤ p) (top : PathCap S t p) :
    S.card ≤ 2^137 * p^4 := by
  have cap : CycleCap S t p := fun w m h => top w m h.toPath
  have h := tradeoff S num g hp le_rfl cap top
  rw [pow_succ p 3,← mul_assoc]
  exact h

#print axioms tradeoff
#print axioms path_bound
end TwoAnchors
