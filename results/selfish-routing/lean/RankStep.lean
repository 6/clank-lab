import GridState

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

variable {u : Node G} {h z : ℝ}

private theorem updateClock (hu : Good u z h) (hh : 0 ≤ h)
    (B : G.E → ℝ) (lo : ∀ e, u.R e ≤ B e)
    (hi : ∀ e, B e ≤ u.L (G.head e) + h / G.cap e) :
    ∃ y, Feasible G ((z+h) / G.rate) B y ∧ (∀ v, Via G (Ready G y B) v) ∧
      ∀ v, u.L v ≤ y v ∧ y v ≤ u.L v + speed G * h := by
  let t := (z+h) / G.rate
  let l := fun v => if v = G.src then t else u.L v
  let w := fun v => u.L v + speed G * h
  have hL (v) : u.L v ≤ l v := by
    unfold l
    split
    next e =>
      rw [e, hu.src]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hh) G.ratePos.le
    exact le_rfl
  have hl : Feasible G t B l := by
    refine ⟨ite_eq_left rfl, fun e => ?_⟩
    exact (ite_eq_right (G.noEnter e)).le.trans (((hu.lo e).trans (lo e)).trans (le_max_left ..))
  have hs : t ≤ w G.src := by
    unfold w t
    rw [hu.src, add_div]
    apply add_le_add le_rfl
    simpa only [div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right (speed_rate G) hh
  have hp (v) : Via G (Ready G w B) v := by
    refine (hu.via v).mono ?_
    intro e he
    refine ⟨(hi e).trans (add_le_add le_rfl ?_), ?_⟩
    · simpa only [div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right (speed_edge G e) hh
    change u.L _ + _ + _ ≤ u.L _ + _
    have k : u.L (G.tail e) + G.delay e ≤ u.L (G.head e) := he.2
    linarith only [k]
  obtain ⟨y, hy, hpy, hb⟩ := earliest hl hs hp
  exact ⟨y, hy, hpy, fun v => ⟨(hL v).trans (hb v).1, (hb v).2⟩⟩

private theorem charge {c d x x' r b l f : ℝ}
    (hc : 0 < c) (hf : 0 ≤ f) (hfit : f ≠ 0 → x + d ≤ r)
    (hb : b = r + f/c) (hl : l ≤ max b (x'+d)) :
    Bounds c d x r x' (max b l) f := by
  have h : c * (b-r) = f := by
    rw [hb, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  refine ⟨hf, ?_, ?_⟩
  · by_cases h₀ : f = 0
    · rw [h₀]; exact mul_nonneg hc.le (le_max_left ..)
    rw [max_eq_left (hfit h₀)]
    exact h.ge.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (le_max_left b l) r).trans (le_max_right ..)) hc.le)
  have hm := max_le (le_max_left b (x'+d)) hl
  rcases le_total b (x'+d) with k | k
  · rw [max_eq_right k] at hm
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr (hm.trans (le_max_right ..)))).trans hf
  rw [max_eq_left k] at hm
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hm (le_max_left ..)) hc.le).trans h.le

theorem advance (hu : Good u z h) (hh : 0 ≤ h) :
    ∃ w, Good w (z+h) h ∧ Move u w h := by
  obtain ⟨f, hf, hd⟩ := packet hh (hu.via G.dst)
  let B := fun e => u.R e + f e / G.cap e
  have lo (e) : u.R e ≤ B e :=
    le_add_of_nonneg_right (div_nonneg (hf e).1 (G.capPos e).le)
  have hi (e) : B e ≤ u.L (G.head e) + h / G.cap e := by
    by_cases h₀ : f e = 0
    · simpa only [B, h₀, zero_div, add_zero] using hu.hi e
    exact add_le_add (((hf e).2.2 h₀).1)
      (div_le_div_of_nonneg_right (hf e).2.1 (G.capPos e).le)
  obtain ⟨y, hy, path, inc⟩ := updateClock hu hh B lo hi
  let w : Node G := ⟨⟨y, fun e => u.X e + f e⟩, fun e => max (B e) (y (G.head e))⟩
  refine ⟨w, ⟨hy.1, ?_, fun _ => le_max_right .., ?_, ?_⟩,
    ⟨inc, fun e => (lo e).trans (le_max_left ..), ?_, ?_⟩⟩
  · intro v
    change G.div (fun e => u.X e + f e) v = _
    rw [div_add, hu.div, hd]
    unfold Network.flux
    split_ifs <;> ring
  · intro e
    exact max_le ((hi e).trans (add_le_add (inc _).1 le_rfl))
      (le_add_of_nonneg_right (div_nonneg hh (G.capPos e).le))
  · intro v
    exact (path v).mono fun e he => ⟨max_le he.1 le_rfl, he.2⟩
  · intro e
    change u.X e + f e - u.X e ≤ h
    rw [add_sub_cancel_left]
    exact (hf e).2.1
  · intro e
    change Bounds _ _ _ _ _ _ (u.X e + f e - u.X e)
    rw [add_sub_cancel_left]
    exact charge (G.capPos e) (hf e).1
      (fun hn => (((hf e).2.2 hn).2 : u.L (G.tail e) + G.delay e ≤ _).trans (hu.lo e))
      rfl (hy.2 e)

end
end Traffic.Forever

#print axioms Traffic.Forever.advance
