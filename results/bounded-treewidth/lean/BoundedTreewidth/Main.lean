import BoundedTreewidth.Connected
import BoundedTreewidth.Fixed
import BoundedTreewidth.MainLab

/-!
# The main theorems, from the published ones
-/

namespace BTW

open Published
open scoped ENNReal
open Filter Topology

variable {t : ℕ}

/-- Bounded tree-width satisfies every condition of Definition 10. -/
theorem unlabelledSubcritical (ht : 1 ≤ t) : UnlabelledSubcritical (widthG t) := by
  obtain ⟨h0, h1, hR, z, hz1, hz⟩ := blocksBeyond ht
  set r := crit (widthClass t) with hr
  have hrt : r ≠ ⊤ := h1.ne_top
  obtain ⟨w, hw1, hwz⟩ := exists_between hz1
  have hwt : w ≠ ⊤ := hwz.ne_top
  obtain ⟨x, hrx, hx1, hx2, hx⟩ := exists_beyond ht h0 h1 hR hw1
  have hR0 : Rgf (widthClass t) r ≠ 0 := fun h => h0 (le_antisymm (h ▸ le_Rgf ht r) zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [radius_f]; exact h0
  · rw [radius_f, f_eq]
    refine ⟨w * Rgf (widthClass t) r, x, ?_, hrx, ?_⟩
    · calc Rgf (widthClass t) r = 1 * Rgf (widthClass t) r := (one_mul _).symm
        _ < _ := (ENNReal.mul_lt_mul_iff_left hR0 hR).2 hw1
    · refine ZB'_finite hz hwz (fun j hj => ?_) ?_
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · simp only [hj1, ite_false, f_eq]
          exact hx j (by omega)
      · simp only [ite_true]
        exact mul_ne_zero (zero_lt_one.trans hw1).ne' hR0
  · rw [radius_f]
    refine hrx.trans_le (le_sSup (radius_A ht h0 hrt (h0.bot_lt.trans hrx).ne' hx1 hx2 ?_))
    refine blocks_finite hz hz1 fun j _ => ?_
    rw [one_pow, one_mul]
  · rw [radius_f]
    refine hrx.trans_le (le_sSup (ne_top_of_le_ne_top (blocks_finite hz hwz
      (s := fun j => if j = 1 then 0 else Rgf (widthClass t) (x ^ j)) fun j hj => ?_)
      ((q_le x).trans (ENNReal.tsum_le_tsum fun k => ?_))))
    · by_cases hj1 : j = 1
      · simp [hj1]
      · simp only [hj1, ite_false]
        exact hx j (by omega)
    · refine le_mul_of_one_le_left zero_le ?_
      exact_mod_cast (by omega : 1 ≤ k + 1)

theorem unlRooted_pos (ht : 1 ≤ t) (n : ℕ) (hn : 1 ≤ n) : 0 < unlRooted (widthG t) n := by
  have h := labConn_pos ht n hn
  obtain ⟨⟨G, hG⟩⟩ : Nonempty {G : SimpleGraph (Fin n) // widthG t _ G ∧ G.Connected} :=
    (Nat.card_pos_iff.1 h).1
  have : Nonempty (Quotient (rootedSetoid (widthG t) n)) := ⟨Quotient.mk _ ⟨(G, ⟨0, hn⟩), hG⟩⟩
  exact Nat.card_pos

/-- **[Theorem 1]** The numbers of unlabelled graphs and of unlabelled connected graphs of
tree-width at most `t`. The published Theorem 13 is the only hypothesis. -/
theorem mainUnlabelled (h13 : DFKKRTheorem13) : MainUnlabelled := by
  intro t ht
  obtain ⟨c, ρ, hc, hρ, h⟩ :=
    h13 (widthG t) (blockStable ht) (unlabelledSubcritical ht) ⟨1, unlRooted_pos ht⟩
  exact ⟨ρ, hρ, ⟨c, hc, h⟩,
    connected_of_all (stars ht) (fun n => ((expCount t).choose_spec n).1) hc hρ h⟩

end BTW
