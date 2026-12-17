import Star
import BlockRank
import ScalarDirect

namespace Width.Star
open GreedyRanks Finset
noncomputable section
variable {n h k : ℕ}
local notation "M" => Challenge.MatrixN n

def Leg (B : M) (l : List ℂ) : Prop :=
  2 ≤ l.length ∧ r B l 0 = n ∧ r B l l.length = 0 ∧
  (∀ j, j < l.length → r B l (j+1) < r B l j) ∧
  (∀ j, j+1 < l.length → r B l (j+1) - r B l (j+2) ≤ r B l j - r B l (j+1)) ∧
  B.trace = ∑ j ∈ range l.length, l.getD j 0 * ((r B l j - r B l (j+1) : ℕ) : ℂ)

theorem block_leg (D : Mat ℂ n) (hk : 2 ≤ k) (bl : Blocks D k) (c : ℂ) (hc : c ≠ 0) :
    ∃ l, Leg (c • Matrix.of D) l ∧ r (c • Matrix.of D) l 1 = n - n/k := by
  obtain ⟨d,l,hd,hn,hl,hr,ht⟩ := block_ranks D bl c hc
  refine ⟨l,⟨by omega,?_,?_,?_,?_,ht⟩,?_⟩
  · rw [hr _ (by omega),Nat.sub_zero,hn]
  · rw [hl,hr _ le_rfl,Nat.sub_self,zero_mul]
  · intro j hj
    rw [hr _ (by omega),hr _ (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  · intro j hj
    have step (s) (hs : s < k) :
        r (c • Matrix.of D) l s - r (c • Matrix.of D) l (s+1) = d := by
      rw [hr _ hs.le,hr _ hs,← Nat.sub_mul,show k-s-(k-(s+1)) = 1 by omega,one_mul]
    exact le_of_eq ((step (j+1) (by omega)).trans (step j (by omega)).symm)
  · have hd' : n/k = d := by rw [hn,Nat.mul_div_cancel_left _ (by omega)]
    rw [hr _ (by omega),Nat.sub_mul,one_mul,← hn,hd']

theorem last_leg (T : Mat ℂ n) (ht : ¬ ∃ c, T = scalar c) :
    ∃ l, Leg (-Matrix.of T) l ∧ 0 < r (-Matrix.of T) l 1 := by
  obtain ⟨l,hl⟩ := exists_greedy (-Matrix.of T)
  have hh : 2 ≤ l.length := two_le_length hl (by
    rintro ⟨c,hc⟩
    refine ht ⟨-c,?_⟩
    have eq := neg_eq_iff_eq_neg.mp hc
    funext i j
    change Matrix.of T i j = _
    rw [eq]
    by_cases h : i = j <;> simp [scalar,diag,h])
  exact ⟨l,⟨hh,hl.start,hl.stop,hl.drop_pos,hl.drop_mono,hl.trace⟩,
    Nat.zero_lt_of_lt (hl.drop_pos 1 hh)⟩

theorem central_count (hk : 2 ≤ k) (bl : Blocks (n := n) (K := ℂ) D k)
    (hh : h = if k = 2 then 4 else 3) : 2*n ≤ h*(n-n/k) := by
  obtain ⟨d,_,_,hd,hn,_⟩ := bl
  have hd' : n/k = d := by rw [hn,Nat.mul_div_cancel_left _ (by omega)]
  rw [hd',hh]
  split
  · rename_i h2; rw [h2] at hn; omega
  · have le : 3*d ≤ n := hn ▸ Nat.mul_le_mul_right d (by omega : 3 ≤ k)
    omega

theorem assemble (D T : Mat ℂ n) (hk : 2 ≤ k) (bl : Blocks D k)
    (ht : ¬ ∃ c, T = scalar c) (hh : h = if k = 2 then 4 else 3)
    (c : Fin h → ℂ) (hc : ∀ i, c i ≠ 0) :
    ∃ ξ, Chains ξ (Fin.snoc (α := fun _ => M)
        (fun i => c i • Matrix.of D) (-Matrix.of T)) := by
  choose l hl h1 using fun i => block_leg D hk bl (c i) (hc i)
  obtain ⟨t,ht,hpos⟩ := last_leg T ht
  let ξ := Fin.snoc (α := fun _ => List ℂ) l t
  let A := Fin.snoc (α := fun _ => M) (fun i => c i • Matrix.of D) (-Matrix.of T)
  have good (i : Fin (h+1)) : Leg (A i) (ξ i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [A,ξ]
    · simpa [A,ξ] using hl i
  refine ⟨ξ,fun i => (good i).1,fun i => (good i).2.1,fun i => (good i).2.2.1,
    fun i => (good i).2.2.2.1,fun i => (good i).2.2.2.2.1,fun i => (good i).2.2.2.2.2,?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [ξ,Fin.snoc_castSucc,Fin.snoc_last,h1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (central_count hk bl hh).trans_lt (Nat.lt_add_of_pos_right hpos)

end
end Width.Star
