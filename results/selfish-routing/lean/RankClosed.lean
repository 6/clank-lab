import RankLimit

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Filter Topology

variable {a : Point G} {u : ℕ → ℝ → Node G} {p q : Point G} {z w : ℝ}

theorem At.div (h : At u z p) (v : G.V) :
    Tendsto (fun n => G.div (u n z).X v) along (𝓝 (G.div p.X v)) := by
  unfold Network.div
  refine tendsto_finsetSum _ fun e _ => ?_
  by_cases ht : G.tail e = v <;> by_cases he : G.head e = v <;>
    simp only [ite_eq_left, ht, he] <;>
    exact Tendsto.sub (by first | exact h.x e | exact tendsto_const_nhds)
      (by first | exact h.x e | exact tendsto_const_nhds)

theorem At.via (h : At u z p) (g : Grids a u) (v : G.V) : Via G (Active G p.L) v := by
  have hev : ∀ᶠ n in along, ∀ e, Active G (u n z).L e → Active G p.L e := by
    refine eventually_all.mpr ?_
    intro e
    by_cases he : Active G p.L e
    · exact Eventually.of_forall fun _ _ => he
    have lt := lt_of_not_ge he
    have hh := ((h.l (G.head e)).sub ((h.l (G.tail e)).add_const (G.delay e))).eventually
      (gt_mem_nhds (sub_neg.mpr lt))
    filter_upwards [hh] with n hn hn'
    exact (not_lt_of_ge hn' (sub_neg.mp hn)).elim
  obtain ⟨n, hn⟩ := hev.exists
  exact ((g.good n z).via v).mono fun e he => hn e he.2

theorem At.valid (h : At u z p) (g : Grids a u) (hz : 1 ≤ z) : Valid p z := by
  have H := (sample_lim hz).mono_left finer
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (h.l G.src) (H.div_const G.rate)
    (Eventually.of_forall fun n => (g.good n z).src), ?_, h.via g⟩
  intro v
  have lim : Tendsto (fun n => G.flux (sample n z) v) along (𝓝 (G.flux z v)) := by
    have test (w : G.V) : Tendsto (fun n => if v = w then sample n z else 0)
        along (𝓝 (if v = w then z else 0)) := by
      by_cases e : v = w
      · simp only [ite_eq_left e]; exact H
      simp only [ite_eq_right e]; exact tendsto_const_nhds
    exact (test G.src).sub (test G.dst)
  exact tendsto_nhds_unique_of_eventuallyEq (h.div v) lim
    (Eventually.of_forall fun n => (g.good n z).div v)

theorem At.inc (h : At u z p) (k : At u w q) (g : Grids a u) (hz : 1 ≤ z) (hw : z ≤ w)
    (v : G.V) : p.L v ≤ q.L v ∧ q.L v ≤ p.L v + speed G * (w-z) := by
  have gap := ((sample_lim (hz.trans hw)).sub (sample_lim hz)).mono_left finer
  exact ⟨le_of_tendsto_of_tendsto' (h.l v) (k.l v) fun n => ((g.move n z w hw).l v).1,
    le_of_tendsto_of_tendsto' (k.l v) ((h.l v).add (gap.const_mul (speed G)))
      fun n => ((g.move n z w hw).l v).2⟩

theorem At.pair (h : At u z p) (k : At u w q) (g : Grids a u) (hz : 1 ≤ z) (hw : z ≤ w) :
    Pair p q := by
  refine ⟨fun v => (h.inc k g hz hw v).1, fun e => ?_⟩
  have b (n) := (g.move n z w hw).bound e
  have f := (k.x e).sub (h.x e)
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds f (fun n => (b n).nn),
    le_of_tendsto_of_tendsto' f
      ((tendsto_const_nhds.max ((k.r e).sub
        ((h.r e).max ((h.l (G.tail e)).add_const (G.delay e))))).const_mul (G.cap e))
      (fun n => (b n).hi),
    le_of_tendsto_of_tendsto'
      (((k.r e).sub ((h.r e).max ((k.l (G.tail e)).add_const (G.delay e)))).const_mul (G.cap e))
      f (fun n => (b n).lo)⟩

end
end Traffic.Forever

#print axioms Traffic.Forever.At.div
#print axioms Traffic.Forever.At.via
#print axioms Traffic.Forever.At.valid
#print axioms Traffic.Forever.At.pair
