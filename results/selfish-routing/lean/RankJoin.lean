import Horizon

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

theorem Bounds.cap {c d x y x' y' f : ℝ} (h : Bounds c d x y x' y' f)
    (hc : 0 ≤ c) (hy : y ≤ y') : f ≤ c * (y'-y) :=
  h.hi.trans (mul_le_mul_of_nonneg_left
    (max_le (sub_nonneg.mpr hy) (sub_le_sub_left (le_max_left ..) _)) hc)

theorem Bounds.add {c d x y x' y' x'' y'' f g : ℝ}
    (h : Bounds c d x y x' y' f) (k : Bounds c d x' y' x'' y'' g)
    (hc : 0 ≤ c) (hx : x ≤ x') (hx' : x' ≤ x'') (hy : y ≤ y') (hy' : y' ≤ y'') :
    Bounds c d x y x'' y'' (f+g) := by
  refine ⟨add_nonneg h.nn k.nn, ?_, ?_⟩
  · rcases le_total (max y (x+d)) y' with m | m
    · have hf := h.hi
      rw [max_eq_right (sub_nonneg.mpr m)] at hf
      rw [max_eq_right (sub_nonneg.mpr (m.trans hy'))]
      linarith only [hf, k.cap hc hy']
    · have hf := h.hi
      rw [max_eq_left (sub_nonpos.mpr m), mul_zero] at hf
      have hm := max_le_max hy (add_le_add hx (le_refl d))
      exact (add_le_of_nonpos_left hf).trans (k.hi.trans (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (sub_le_sub_left hm y'')) hc))
  · rcases le_total y' (x''+d) with m | m
    · have hg := k.lo
      rw [max_eq_right m] at hg
      rw [max_eq_right (hy.trans m)]
      exact hg.trans (le_add_of_nonneg_left h.nn)
    have hg := k.lo
    rw [max_eq_left m] at hg
    have hm := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (max_le_max (le_refl y) (add_le_add hx' (le_refl d))) y') hc
    linarith only [hg, hm, h.lo]

theorem Pair.trans {a b c : Point G} (h : Pair a b) (k : Pair b c) :
    Pair a c := by
  refine ⟨fun v => (h.mono v).trans (k.mono v), fun e => ?_⟩
  have m := (h.bound e).add (k.bound e) (G.capPos e).le
    (h.mono _) (k.mono _) (h.mono _) (k.mono _)
  rwa [sub_add_sub_cancel'] at m

theorem Piece.congr {p r : ℝ → Point G} {I : Set ℝ} (hp : Piece p I)
    (eq : EqOn r p I) : Piece r I := by
  refine ⟨fun z hz => ?_, fun a ha b hb h => ?_, fun v =>
    (hp.cont v).congr (fun z hz => congrArg (fun u : Point G => u.L v) (eq hz))⟩
  · rw [eq hz]; exact hp.valid z hz
  rw [eq ha, eq hb]; exact hp.pair a ha b hb h

theorem join (G : Network) (p q : ℝ → Point G)
    (hp : Initial p) (eq : q 1 = p 1) (hq : Piece q (Ici 1)) :
    ∃ r : ℝ → Point G, Initial r ∧ Piece r (Ici 0) := by
  let r := fun z => if z ≤ 1 then p z else q z
  have left : EqOn r p (Icc 0 1) := fun _ hz => ite_eq_left hz.2
  have right : EqOn r q (Ici 1) := by
    intro z hz
    by_cases h : z ≤ 1
    · obtain rfl := le_antisymm h hz
      exact (ite_eq_left (le_refl (1 : ℝ))).trans eq.symm
    exact ite_eq_right h
  have h₀ := hp.first.congr left
  have h₁ := hq.congr right
  have e₀ : r 0 = p 0 := left (left_mem_Icc.mpr zero_le_one)
  refine ⟨r, ⟨h₀, fun z hz => ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [left hz]; exact hp.dst z hz
  · rw [e₀]; exact hp.zero
  · rw [e₀]; exact hp.free
  · intro z hz
    rcases le_total z 1 with h | h
    · exact h₀.valid z ⟨hz, h⟩
    exact h₁.valid z h
  · intro a ha b hb h
    rcases le_total b 1 with k | k
    · exact h₀.pair a ⟨ha, h.trans k⟩ b ⟨hb, k⟩ h
    rcases le_total 1 a with m | m
    · exact h₁.pair a m b k h
    exact (h₀.pair a ⟨ha, m⟩ 1 ⟨zero_le_one, le_rfl⟩ m).trans
      (h₁.pair 1 self_mem_Ici b k k)
  · intro v
    refine ((h₀.cont v).union_of_isClosed (h₁.cont v) isClosed_Icc isClosed_Ici).mono ?_
    intro z hz
    rcases le_total z 1 with h | h
    · exact Or.inl ⟨hz, h⟩
    exact Or.inr h

end
end Traffic.Forever

#print axioms Traffic.Forever.Bounds.add
#print axioms Traffic.Forever.Pair.trans
#print axioms Traffic.Forever.join
