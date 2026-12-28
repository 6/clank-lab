import PinTrace

/-! Compare to one simultaneous table at the first label
in the interval. No tie-free hypothesis is needed. -/
namespace Traffic.V2.Dyadic.Data
open Finset Function Schedule DyadLaw Real Margins
open scoped Classical
noncomputable section
variable (d : Data) {Y : Prices d.g.m} {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ}
    {i : Fin d.g.m} {l : ℕ} {r : ℝ} {a b : Keys.Label d.g.m}

theorem speed_nonneg (w : DyadLaw.Sample) : 0 ≤ (d.speedIndex w:ℝ)*d.C.ν :=
  mul_nonneg (Nat.cast_nonneg _) d.sizes.hν.le

theorem left_entry (ha : d.during w x i a r)
    (hi : b.1 < i) (ht : y d.C x b ≤ log (2*r)) : d.rowKey w x b < d.rowKey w x a := by
  have h : block d.C.D (k d.N w.1) b.1 ≤ block d.C.D (k d.N w.1) a.1 := by
    rw [ha.2.1]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right hi.le d.C.D)
  apply (Keys.before ..).mpr
  rcases h.eq_or_lt with hb|hb
  · have hs : 0 < (d.speedIndex w:ℝ) * d.C.ν := by
      have hR := d.hR
      have hν := d.sizes.hν
      unfold speedIndex L
      positivity
    refine Or.inr ⟨hb,Or.inl ?_⟩
    have hu := ha.2.2.1
    unfold localTime keyTime at hu
    exact lt_of_lt_of_le (add_lt_add_of_le_of_lt ht
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) hs)) (le_sub_iff_add_le.mp hu)
  exact Or.inl hb

theorem right_entry (ha : d.enters w x i r a)
    (hb : b ∈ E d.C x) (hi : i < b.1) (hk : d.rowKey w x b < d.rowKey w x a) :
    y d.C x b ≤ log (2*r) := by
  have h : block d.C.D (k d.N w.1) i ≤ block d.C.D (k d.N w.1) b.1 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hi.le d.C.D)
  rcases d.earlier_clock hk i with he|⟨he,hv⟩
  · rw [ha.1.2.1] at he
    exact (he.not_ge h).elim
  by_contra! ht
  apply ha.2 b hb hk
  refine ⟨ha.1.1,he.trans ha.1.2.1,?_,hv.trans ha.1.2.2.2⟩
  apply le_sub_iff_add_le.mpr
  exact add_le_add ht.le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (d.speed_nonneg w))


/-- One table works for every block. Use its value with site i overwritten. -/
theorem entry_compare (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hl : l*d.C.τ ∈ d.g.S) {p : Profile d.g.m} (hp : d.g.has p)
    (hu : ∀ j ≠ i, p j = start d.C (d.B w) j +
      (#((E d.C x).filter (fun e => e.1 = j ∧ y d.C x e ≤ log (2*r))) : ℝ) * d.C.τ)
    (hi : p i = l*d.C.τ) (he : a ∈ E d.C x) (ha : d.enters w x i r a) :
    Y.price p i ≤ Y.price (pinRow d.C (d.B w) x a (i,l)) i := by
  have hg : d.g.has (beforeKey d.C (d.B w) x a) := by
    obtain ⟨j,hj,rfl⟩ := d.pathLabel_all he w
    unfold pathLabel
    rw [Stairs.label_eq _ _ hj,← row_label _ _ _ hj]
    exact (Schedule.valid d.C _ x d.sizes.toRegular (d.prefix_mem w hw)).grid j hj.le
  apply price_peak ht hp (fixed_has hg i hl)
  · intro j hj
    rw [hu j hj.ne,update_of_ne hj.ne,beforeKey]
    refine add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ?_)) d.sizes.ht.le) _
    intro e h
    obtain ⟨he,hj',hy⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,hj',d.left_entry ha.1 (hj' ▸ hj) hy⟩
  · simpa using hi
  · intro j hj
    rw [hu j hj.ne',update_of_ne hj.ne',beforeKey]
    refine add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ?_)) d.sizes.ht.le) _
    intro e h
    obtain ⟨he,hj',hk⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,hj',d.right_entry ha he (hj' ▸ hj) hk⟩

theorem pinned_bound (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hl : l*d.C.τ ∈ d.g.S) {p : Profile d.g.m} (hp : d.g.has p)
    (hu : ∀ j ≠ i, p j = start d.C (d.B w) j +
      (#((E d.C x).filter (fun e => e.1 = j ∧ y d.C x e ≤ log (2*r))) : ℝ) * d.C.τ)
    (hi : p i = l*d.C.τ) (he : a ∈ E d.C x) (ha : d.during w x i a r) :
    max (-Y.price (pinRow d.C (d.B w) x a (i,l)) i) 0 ≤
      max (-Y.price p i) 0 + ∑ e ∈ E d.C x, d.dropAt Y w x i l r e := by
  have h := d.trace_bound ht hw hl (fun _ hm h => d.entry_compare ht hw hl hp hu hi hm h) he ha
  refine max_le ?_ (add_nonneg (le_max_right ..) (sum_nonneg fun _ _ => d.drop_nn ..))
  linarith [le_max_left (-Y.price p i) 0]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.entry_compare
#print axioms Traffic.V2.Dyadic.Data.pinned_bound
