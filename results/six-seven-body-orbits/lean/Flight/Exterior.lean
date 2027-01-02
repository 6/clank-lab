import Flight.Cap

/-! # Passing from the collapsed graph back to particle distances -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Network
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  {p : Scene d hm} {a : Plan} {b : ℝ}

namespace Prefix
variable (h : Prefix p a b)
include h

lemma distance {i j : Node d} (hl : link i j) :
    2*a.sep ≤ ‖node d hm (p.q b) i - node d hm (p.q b) j‖ := by
  have hr : 0 < 2*(turnFactor*a.R) :=
    mul_pos two_pos (mul_pos turn_pos (zero_lt_one.trans_le h.margin.large))
  apply le_of_mul_le_mul_left _ hr
  rw [mul_comm _ (2*a.sep)]
  exact (h.far.trans (h.minimum hl).le).trans
    ((h.bounds b (right_mem_Icc.mpr h.time.1)).2.2 i j hl).floor

lemma dist_g {l} (hi : l ≠ d.i) (hj : l ≠ d.j) :
    2*a.sep ≤ ‖p.q b l - d.g hm (p.q b)‖ := by
  by_cases hk : l = d.k
  · subst l
    change _ ≤ ‖d.y hm (p.q b)‖
    linarith only [h.close,h.track_cost.1 b (right_mem_Icc.mpr h.time.1),
      mul_nonneg h.time.1 (show 0 ≤ p.w from p.escape.wpos.le)]
  exact h.distance (i := .inl ⟨l,hi,hj,hk⟩) (j := .inr false) ⟨by simp,.inl trivial⟩

lemma dist_pair {l k} (hi : l ≠ d.i) (hj : l ≠ d.j) (hk : k = d.i ∨ k = d.j) :
    a.sep ≤ ‖p.q b l - p.q b k‖ := by
  have he : ‖p.q b k - d.g hm (p.q b)‖ ≤ ‖d.x (p.q b)‖ := by
    rcases hk with rfl|rfl
    · simpa [Triple.g,Triple.x,PairMass.center] using
        (d.mx hm).left_norm (p.q b d.j - p.q b d.i)
    unfold Triple.g
    rw [PairMass.right_center]
    simpa [Triple.x] using (d.mx hm).right_norm (p.q b d.j - p.q b d.i)
  linarith only [h.dist_g hi hj,he,h.binary_size (right_mem_Icc.mpr h.time.1),h.tiny,
    norm_sub_le_norm_sub_add_norm_sub (p.q b l) (p.q b k) (d.g hm (p.q b))]

lemma off : OffPair d (p.q b) a.sep := by
  intro i j hij hn hn'
  by_cases hi : i = d.i ∨ i = d.j
  · exact h.dist_pair (by grind) (by grind) hi
  by_cases hj : j = d.i ∨ j = d.j
  · rw [norm_sub_rev]
    exact h.dist_pair (by grind) (by grind) hj
  have ho {k l} (hk : d.Outside k) (hl : ¬(l = d.i ∨ l = d.j)) (hne : k ≠ l) :
      a.sep ≤ ‖p.q b k - p.q b l‖ := by
    have hs : a.sep ≤ 2*a.sep := by linarith only [h.sep_pos]
    by_cases he : l = d.k
    · subst l
      exact hs.trans (h.distance (i := .inl ⟨k,hk⟩) (j := .inr true) ⟨by simp,.inl trivial⟩)
    exact hs.trans (h.distance (i := .inl ⟨k,hk⟩) (j := .inl ⟨l,by unfold Triple.Outside;grind⟩)
      ⟨by simp [hne],.inl trivial⟩)
  by_cases he : j = d.k
  · rw [norm_sub_rev]
    exact ho (by unfold Triple.Outside;grind) hj hij
  exact ho (by unfold Triple.Outside;grind) hi hij.symm

end Prefix

def binaryCollapse (d : Triple n) (hm : ∀ i, 0 < m i) (u : Config (Fin n)) : Config (Fin n) :=
  fun i => if i = d.i ∨ i = d.j then d.g hm u else u i

lemma at_node (d : Triple n) (i : Fin n) :
    ∃ j : Node d, ∀ u, binaryCollapse d hm u i = node d hm u j := by
  by_cases e : i = d.i ∨ i = d.j
  · exact ⟨.inr false,fun u => by simp [binaryCollapse,e,node]⟩
  by_cases f : i = d.k
  · exact ⟨.inr true,fun u => by rw [binaryCollapse,ite_eq_right e,f]; rfl⟩
  exact ⟨.inl ⟨i,by unfold Triple.Outside;grind⟩,fun u => by rw [binaryCollapse,ite_eq_right e]; rfl⟩

lemma kin_binary (d : Triple n) (hm : ∀ i, 0 < m i) (u : Config (Fin n)) :
    kinetic m u - kinetic m (binaryCollapse d hm u) =
      ‖d.px hm u‖^2 / (2*(d.mx hm).μ) := by
  rw [Triple.px,Triple.canonical_norm]
  unfold kinetic
  rw [← Finset.sum_sub_distrib]
  refine (d.sum_inside _ (fun l hl => ?_)).trans ?_
  · simp [binaryCollapse,hl.1,hl.2.1]
  simp only [binaryCollapse,true_or,or_true,ite_true,d.hik.symm,d.hjk.symm,or_self,ite_false]
  have hh := (d.mx hm).jacobi_norm (u d.i) (u d.j)
  dsimp [Triple.g,Triple.mx,massesAt,PairMass.total,Triple.x] at hh ⊢
  linarith

end SixSeven.Flight
