import Packet

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Finset

def Ready (G : Network) (l : G.V → ℝ) (R : G.E → ℝ) (e : G.E) : Prop :=
  R e ≤ l (G.head e) ∧ Active G l e

def Feasible (G : Network) (t : ℝ) (B : G.E → ℝ) (l : G.V → ℝ) : Prop :=
  l G.src = t ∧ ∀ e, l (G.head e) ≤ max (B e) (l (G.tail e) + G.delay e)

theorem le_label {t : ℝ} {B : G.E → ℝ} {l u : G.V → ℝ}
    (hl : Feasible G t B l) (hs : t ≤ u G.src) {v : G.V}
    (p : Via G (Ready G u B) v) : l v ≤ u v := by
  induction p with
  | start => exact hl.1.le.trans hs
  | @step e _ he ih =>
    exact (hl.2 e).trans (max_le he.1 ((add_le_add ih le_rfl).trans he.2))

private theorem max_valid {t : ℝ} {B : G.E → ℝ} {l : G.V → ℝ}
    (hl : Feasible G t B l) (greatest : ∀ x, Feasible G t B x → ∀ v, x v ≤ l v) :
    ∀ v, Via G (Ready G l B) v := by
  classical
  intro w
  by_contra hw
  let R := Via G (Ready G l B)
  let U := univ.filter (fun v => ¬ R v)
  have mem (v) (h : ¬ R v) : v ∈ U := mem_filter.mpr ⟨mem_univ _, h⟩
  obtain ⟨v, hv, hm⟩ := U.exists_min_image l ⟨w, mem w hw⟩
  -- Raise the *minimum* missing layer. On every internal edge
  -- both labels then rise by the same amount.
  let S := fun u => R u ∨ l v < l u
  let F := univ.filter (fun e => S (G.tail e) ∧ ¬ S (G.head e))
  let gap := fun e => max (B e) (l (G.tail e) + G.delay e) - l (G.head e)
  have pos (e) (h : e ∈ F) : 0 < gap e := by
    obtain ⟨hs, hn⟩ := (mem_filter.mp h).2
    apply sub_pos.mpr
    by_contra! he
    obtain ⟨hb, hd⟩ := max_le_iff.mp he
    rcases hs with hr | ht
    · exact hn (Or.inl (.step hr ⟨hb, hd⟩))
    exact hn (Or.inr (ht.trans_le ((le_add_of_nonneg_right (G.delayNN e)).trans hd)))
  obtain ⟨ε, hε, hg⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ e ∈ F, ε ≤ gap e := by
    by_cases ne : F.Nonempty
    · obtain ⟨e, he, hm⟩ := F.exists_min_image gap ne
      exact ⟨_, pos e he, hm⟩
    exact ⟨1, one_pos, fun e he => (ne ⟨e, he⟩).elim⟩
  let x := fun v => if S v then l v else l v + ε
  have hu (v) : l v ≤ x v := by
    unfold x
    split
    · exact le_rfl
    exact le_add_of_nonneg_right hε.le
  have minL (u : G.V) (hn : ¬ S u) : l u = l v :=
    le_antisymm (le_of_not_gt (fun h => hn (Or.inr h)))
      (hm u (mem u (fun hr => hn (Or.inl hr))))
  have k : Feasible G t B x := by
    refine ⟨(ite_eq_left (show S G.src from Or.inl .start)).trans hl.1, fun e => ?_⟩
    by_cases h : S (G.head e)
    · exact (ite_eq_left h).le.trans ((hl.2 e).trans
        (max_le_max le_rfl (add_le_add (hu _) le_rfl)))
    change (if S _ then _ else _) ≤ _
    rw [ite_eq_right h]
    by_cases he : S (G.tail e)
    · have a := hg e (mem_filter.mpr ⟨mem_univ _, he, h⟩)
      unfold gap at a
      exact (le_sub_iff_add_le'.mp a).trans (max_le_max le_rfl (add_le_add (hu _) le_rfl))
    refine le_trans ?_ (le_max_right _ _)
    simp only [x, ite_eq_right he, minL _ h, minL _ he]
    exact le_add_of_nonneg_right (G.delayNN e)
  have a := greatest x k v
  have h : ¬ S v := fun s => s.elim (mem_filter.mp hv).2 (lt_irrefl _)
  simp only [x, ite_eq_right h, add_le_iff_nonpos_right] at a
  exact hε.not_ge a

theorem earliest {t : ℝ} {B : G.E → ℝ} {l u : G.V → ℝ}
    (hl : Feasible G t B l) (hs : t ≤ u G.src) (path : ∀ v, Via G (Ready G u B) v) :
    ∃ y, Feasible G t B y ∧ (∀ v, Via G (Ready G y B) v) ∧
      ∀ v, l v ≤ y v ∧ y v ≤ u v := by
  let A := fun v => {r : ℝ | ∃ x, Feasible G t B x ∧ x v = r}
  let y := fun v => sSup (A v)
  have ne (v) : (A v).Nonempty := ⟨_, l, hl, rfl⟩
  have bound (v) : ∀ r ∈ A v, r ≤ u v := by
    rintro _ ⟨x, hx, rfl⟩
    exact le_label hx hs (path v)
  have great (x) (hx : Feasible G t B x) (v) : x v ≤ y v :=
    le_csSup (s := A v) ⟨u v, bound v⟩ ⟨x, hx, rfl⟩
  have hy : Feasible G t B y := by
    refine ⟨le_antisymm (csSup_le (ne _) ?_) (hl.1.ge.trans (great l hl _)), ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1.le
    intro e
    apply csSup_le (ne _)
    rintro _ ⟨x, hx, rfl⟩
    exact (hx.2 e).trans (max_le_max le_rfl (add_le_add (great x hx _) le_rfl))
  exact ⟨y, hy, max_valid hy great, fun v => ⟨great l hl v, csSup_le (ne v) (bound v)⟩⟩

end
end Traffic.Forever

#print axioms Traffic.Forever.le_label
#print axioms Traffic.Forever.earliest
