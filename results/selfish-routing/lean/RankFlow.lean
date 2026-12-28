import RankArc

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

variable {A B : G.Curves} {t : ℝ}

theorem path_lb (svc : G.Service A B) (ht : 0 ≤ t) {v : G.V} {r : ℝ}
    (path : G.Reaches A B t v r) : t ≤ r := by
  induction path with
  | start => exact le_rfl
  | @step e _ _ ih =>
    exact (ih.trans (le_add_of_nonneg_right (G.delayNN e))).trans (exit_ge svc e (ht.trans ih))

/-- Cross the boundary of the reached set at its minimum missing
time. This works even if optimal walks have nonoptimal prefixes. -/
theorem route (svc : G.Service A B) (ht : 0 ≤ t) (l : G.V → ℝ)
    (ear : ∀ v, G.Reaches A B t v (l v) ∧ ∀ r, G.Reaches A B t v r → l v ≤ r) :
    ∀ v, Via G (Active G l) v := by
  classical
  intro w
  by_contra hw
  let U := Finset.univ.filter (fun v => ¬ Via G (Active G l) v)
  obtain ⟨v, hv, hm⟩ := Finset.exists_min_image U l
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have aux {u : G.V} {r : ℝ} (path : G.Reaches A B t u r) (hr : r ≤ l v) :
      Via G (Active G l) u := by
    induction path with
    | start => exact .start
    | @step e r path ih =>
      by_contra hu
      have he := exit_ge svc e (ht.trans (path_lb svc ht path))
      have eq := hr.trans (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
      exact hu (.step (ih (((le_add_of_nonneg_right (G.delayNN e)).trans he).trans hr))
        ((add_le_add ((ear _).2 r path) (le_refl _)).trans (he.trans eq)))
  exact (Finset.mem_filter.mp hv).2 (aux (ear v).1 le_rfl)

theorem rankDiv (cons : G.Conserves A B) {z : ℝ} (hz : z ≤ 1)
    (l : G.V → ℝ) (nn : ∀ v, 0 ≤ l v)
    (src : l G.src = z / G.rate) (dst : l G.dst = z)
    (match_ : ∀ e, A e (l (G.tail e)) = B e (l (G.head e))) (v : G.V) :
    G.div (fun e => A e (l (G.tail e))) v = G.flux z v := by
  unfold Network.div Network.flux
  refine Eq.trans ?_ ((cons (l v) (nn v) v).trans ?_)
  · apply Finset.sum_congr rfl
    intro e _
    congr 1
    · split <;> simp_all only
    · dsimp only
      rw [match_ e]
      split <;> simp_all only
  · congr 1
    · split
      · subst v
        rw [src, mul_div_cancel₀ _ G.ratePos.ne', min_eq_left hz]
      rfl
    split
    · subst v
      rw [dst, min_eq_left hz]
    rfl

theorem initialRanks (G : Network) (eq : G.Equilibrium) : ∃ p : ℝ → Point G, Initial p := by
  obtain ⟨A, B, L, svc, cons, hc, start, _, lab⟩ := eq
  let p : ℝ → Point G := fun z => ⟨fun v => L v z, fun e => A e (L (G.tail e) z)⟩
  have nn (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (v : G.V) : 0 ≤ L v z :=
    (div_nonneg hz.1 G.ratePos.le).trans
      (path_lb svc (div_nonneg hz.1 G.ratePos.le) ((lab z hz.1 hz.2).2.2.1 v).1)
  have late (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (e : G.E) :
      L (G.head e) z ≤ G.exitAt A B e (L (G.tail e) z) :=
    ((lab z hz.1 hz.2).2.2.1 _).2 _ (.step ((lab z hz.1 hz.2).2.2.1 _).1)
  refine ⟨p, ⟨?_, ?_, fun v => (hc v).1⟩, fun z hz => (lab z hz.1 hz.2).2.1, start, ?_⟩
  · intro z hz
    obtain ⟨hs, hd, ear, match_⟩ := lab z hz.1 hz.2
    exact ⟨hs, rankDiv cons hz.2 _ (nn z hz) hs hd match_,
      route svc (div_nonneg hz.1 G.ratePos.le) _ ear⟩
  · intro a ha b hb h
    have hm (v : G.V) := (hc v).2.monotoneOn ha hb h
    exact ⟨hm, fun e => rankBounds svc e (nn a ha _) (nn a ha _) (hm _) (hm _)
      ((lab a ha.1 ha.2).2.2.2 e) ((lab b hb.1 hb.2).2.2.2 e) (late b hb e)⟩
  intro e
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := late 0 hz e
  have hb : 0 ≤ B e (L (G.tail e) 0 + G.delay e) :=
    (svc e).2.1.1.ge.trans (cumulative_mono (svc e).2.1 le_rfl
      (add_nonneg (nn 0 hz _) (G.delayNN e)))
  unfold Network.exitAt at h
  exact h.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((start e).le.trans hb)) (G.capPos e).le))

end
end Traffic.Forever

#print axioms Traffic.Forever.route
#print axioms Traffic.Forever.rankDiv
#print axioms Traffic.Forever.initialRanks
