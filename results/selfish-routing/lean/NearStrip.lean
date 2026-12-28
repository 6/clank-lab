import PairBill

/-! An affected site only pays for emitters in a short interval.
Use the sparse bound on that one interval, including for rows with
large individual heights. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset ExRoads LevelWeights
variable {d : Data} {a : Scale d} {K J L n B u q : ℕ}
  {c b t : ℝ} {x : Fin d.g.m → ℕ}

def nearSlots (n q u : ℕ) := (range n).filter fun l => u ≤ l+q ∧ l ≤ u+q

def Scale.nearWidth (a : Scale d) (K q : ℕ) :=
  (2+2*a.params.c) * (2*(q:ℝ)+1) + K

theorem Scale.width_pos (a : Scale d) (K q : ℕ) : 0 < a.nearWidth K q := by
  have := a.params.hc
  unfold nearWidth
  positivity

theorem Scale.short_height (m : d.MarginsOK K (J+5) L c b t)
    (hx : a.params.Ready d.T.D x) (hs : a.screen K J x)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ d.g.m) :
    (∑ l ∈ strip d.g.m i j, a.params.row d.T.D (1/4) x l) ≤ ((j:ℝ)-i) + K := by
  let p := a.params.row d.T.D (1/4) x
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  have hp (l : Fin d.g.m) : p l ≤ d.T.U := by
    unfold p Params.row
    split
    · linarith
    next h =>
      refine le_trans ?_ a.params.cap_eq.le
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hx l (le_of_not_gt h)).2)
        a.params.ht.le
  have hb := d.T.step_pos.le.trans d.tick_bounds.2.1
  have hc := m.ca.trans (m.at'.trans m.top.le)
  have hd := m.bc.trans hc
  have hj' : (0:ℝ) ≤ j-i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  have hsl : 2*(J:ℝ)*d.T.U ≤ K*(c-d.b) := by
    exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith)
      (show (0:ℝ) ≤ d.T.U by linarith)) m.slack
  have sp : Sparse p K J d.b := hs
  rcases le_total K (j-i) with h|h
  · refine (sp.long_sum m.width hp hb m.bc hu hsl hj h).trans ?_
    exact (mul_le_of_le_one_right hj' hc).trans (le_add_of_nonneg_right (by positivity))
  refine (sp.short_sum hp hb (by linarith) hi hj h).trans ?_
  apply add_le_add (mul_le_of_le_one_right hj' hd)
  have hk := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) K)
    (show c-d.b ≤ 1 by linarith only [hb,hc])
  linarith only [hsl,hk,Nat.cast_nonneg (α := ℝ) K]

theorem fits.near_width (h : d.fits n B) (hu : u < n)
    (m : d.MarginsOK K (J+5) L c b t) (hx : a.params.Ready d.T.D x)
    (hs : a.screen K J x) (q : ℕ) :
    (∑ l ∈ nearSlots n q u, (1+2*a.params.c+a.params.p (x (d.atSlot n B l)))) ≤
      a.nearWidth K q := by
  let e := d.atSlot n B
  let i := (e u).val - q
  let j := min d.g.m ((e u).val + q + 1)
  let p := a.params.row d.T.D (1/4) x
  have he := (e u).isLt
  have hi : i ≤ j := by unfold i j; omega
  have hj : j ≤ d.g.m := min_le_left _ _
  have hw : (j:ℝ)-i ≤ 2*(q:ℝ)+1 := by
    rw [← Nat.cast_sub hi]
    exact_mod_cast (show j-i ≤ 2*q+1 by unfold i j; omega)
  have hh : (∑ l ∈ nearSlots n q u, (1+2*a.params.c+a.params.p (x (e l)))) ≤
      ∑ v ∈ strip d.g.m i j, (1+2*a.params.c+p v) := by
    refine sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
    · intro l hl s hs' heq
      have h₁ := mem_range.mp (mem_filter.mp hl).1
      have h₂ := mem_range.mp (mem_filter.mp hs').1
      have heq' := congrArg Fin.val heq
      unfold e at heq'
      rw [h.val h₁,h.val h₂] at heq'
      omega
    · intro v hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
      obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hl
      have hlt := (e l).isLt
      apply mem_strip.mpr
      unfold i j
      unfold e at hlt ⊢
      rw [h.val (mem_range.mp hl)] at hlt ⊢
      rw [h.val hu]
      omega
    · intro l hl
      exact le_of_eq (by
        rw [show p (e l) = a.params.p (x (e l)) from
          h.row_at a (1/4) x l (mem_range.mp (mem_filter.mp hl).1)])
    · intro v _ _
      have hp : 0 ≤ p v := by
        unfold p Params.row
        split
        · norm_num
        exact a.params.p_nn _
      linarith only [a.params.hc,hp]
  refine hh.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_strip hj,Nat.cast_sub hi]
  have hb := Scale.short_height m hx hs hi hj
  change (∑ l ∈ strip d.g.m i j, p l) ≤ _ at hb
  unfold Scale.nearWidth
  linarith only [hb,hw,mul_le_mul_of_nonneg_right hw a.params.hc.le]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.short_height
#print axioms Traffic.V2.Dyadic.Data.fits.near_width
