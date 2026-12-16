import FrameLift

/- Carry the comparison of adjacent rows across
   the square. Only the row lifts and the four corners of each closed
   rectangle enter the calculation. -/
namespace Marin.Paths
open Set Rigidity
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 650000
local notation "M₀" => Mat (PowerSeries ℂ)

variable (r : Root) (m : ℂ) {x y : X} {p q : Path x y} {U W : I → M₀}

private lemma adjacent (u : FrameLift r m p U) (w : FrameLift r m q W)
    (e : U 0 = W 0) {t : ℕ → I} (start : t 0 = 0) (inc : Monotone t)
    {n : ℕ} (stop : t n = 1)
    (cover : ∀ k, ∃ B : Patch, MapsTo p (Icc (t k) (t (k+1))) B.dom ∧
      MapsTo q (Icc (t k) (t (k+1))) B.dom) : U 1 = W 1 := by
  have across (k) : ∀ C : Patch, p (t k) ∈ C.dom → q (t k) ∈ C.dom →
      W (t k) = C.move r m (p (t k)) (q (t k)) (U (t k)) := by
    induction k with
    | zero =>
      intro C _ _
      rw [start,p.source,q.source,C.recover,e]
    | succ k ih =>
      intro C hc kc
      obtain ⟨B,h,k'⟩ := cover k
      have ab := inc k.le_succ
      have ha := h (left_mem_Icc.mpr ab)
      have ka := k' (left_mem_Icc.mpr ab)
      rw [Patch.change r m hc kc (h (right_mem_Icc.mpr ab)) (k' (right_mem_Icc.mpr ab)),
        u B _ _ ab le_top h,w B _ _ ab le_top k',ih B ha ka,B.chain,B.chain]
  obtain ⟨B,h,k⟩ := cover n
  have f := across n B (h (left_mem_Icc.mpr (inc n.le_succ)))
    (k (left_mem_Icc.mpr (inc n.le_succ)))
  rwa [stop,p.target,q.target,B.recover,eq_comm] at f

theorem lift_homotopic (h : p.Homotopic q) (u : FrameLift r m p U)
    (w : FrameLift r m q W) (e : U 0 = W 0) : U 1 = W 1 := by
  obtain ⟨F⟩ := h
  obtain ⟨t,start,inc,⟨n,done⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (c := fun B : Patch => F ⁻¹' B.dom) (fun B => B.op.preimage F.continuous)
      (fun z _ => mem_iUnion.mpr (Patch.cover (F z)))
  have stop := done n le_rfl
  choose V lifts init using fun s => lift_exists r m (F.eval s).continuous (U 0)
  have row (k) : U 1 = V (t k) 1 := by
    induction k with
    | zero =>
      rw [start]
      have hv := lifts 0
      rw [F.eval_zero] at hv
      exact congrFun (lift_unique r m p.continuous u hv (init 0).symm) 1
    | succ k ih =>
      refine ih.trans (adjacent r m (lifts (t k)) (lifts (t (k+1)))
        ((init _).trans (init _).symm) start inc stop ?_)
      intro j
      obtain ⟨B,hB⟩ := sub k j
      have le := inc k.le_succ
      exact ⟨B,fun _ hz => hB ⟨left_mem_Icc.mpr le,hz⟩,
        fun _ hz => hB ⟨right_mem_Icc.mpr le,hz⟩⟩
  have last := row n
  rw [stop] at last
  have hv := lifts 1
  rw [F.eval_one] at hv
  exact last.trans (congrFun (lift_unique r m q.continuous hv w ((init 1).trans e)) 1)

#print axioms lift_homotopic
end
end Marin.Paths
