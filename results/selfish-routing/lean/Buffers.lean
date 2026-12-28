import ExRoads

/-! Fixed price bounds for all excursion positions, with a grid-independent total. -/
namespace Traffic.ExRoads
noncomputable section
open Finset

variable {m K L : ℕ} {g : Grid} {Φ : Prices g.m} {W : Profile g.m} {a B d : ℝ}

/-- The clipped window is defined even for positions too early for a full buffer. -/
def window (K L : ℕ) (j : Fin m) : Finset (Fin m) :=
  univ.filter fun i => j.val ≤ i.val + (L + 2*K) ∧ i.val ≤ j.val + K

lemma cuts_subset_window {j : Fin m} {c : Cuts m}
    (hs : c.start = j.val - (L + 2*K)) (he : c.stop = min m (j.val + 1 + K)) :
    c.I ∪ c.R ⊆ window K L j := by
  intro i hi
  have hsm := c.sm
  have hme := c.me
  simp only [mem_union, Cuts.mem_I, Cuts.mem_R] at hi
  simp only [window, mem_filter, mem_univ, true_and]
  omega

/-- For fixed i the possible centers j have distinct offsets j + K - i. -/
theorem window_overlap (K L : ℕ) (i : Fin m) :
    #(univ.filter fun j : Fin m => j.val ≤ i.val + (L + 2*K) ∧ i.val ≤ j.val + K)
      ≤ L + 3*K + 1 := by
  refine le_trans (card_le_card_of_injOn (t := range (L + 3*K + 1))
    (fun j : Fin m => j.val + K - i.val) ?_ ?_) (card_range _).le
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    apply mem_range.mpr
    dsimp only
    omega
  · intro j hj k hk he
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    dsimp only at he
    exact Fin.ext (by omega)

theorem sum_window_le (K L : ℕ) {f : Profile m} (hn : ∀ i, 0 ≤ f i) :
    (∑ j : Fin m, ∑ i ∈ window K L j, f i) ≤
      ((L + 3*K + 1 : ℕ) : ℝ) * ∑ i, f i := by
  simp only [window, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (window_overlap K L i)) (hn i)

/-- Absolute prices on a constant profile are summable even if some are negative. -/
theorem Envelope.flat_bound (w : Envelope g Φ W d B) (h : Tests g Φ)
    (ha : a ∈ g.S) (had : a ≤ d) (hd : d ≤ 1) :
    (∑ i, |Φ.price (flat g.m a) i|) ≤ 2 * B := by
  have hb : g.has (flat g.m g.s) := fun _ => g.botMem
  have hf : g.has (flat g.m a) := fun _ => ha
  have hs := g.least a ha
  have hp := (le_max_left _ _).trans (Ordered.full_service_zero h hb hf
    (fun k _ => Ordered.stamp_mono (fun _ => hs) k))
  have ht : 0 ≤ ∑ i, Φ.price (flat g.m a) i := by
    apply le_of_mul_le_mul_left _ (g.pos.trans_le hs)
    rw [mul_zero, mul_sum]
    simpa only [pay, h.2.1, flat, sub_zero] using hp
  calc
    _ ≤ ∑ i, (2 * W i - Φ.price (flat g.m a) i) := by
      refine sum_le_sum fun i _ => ?_
      have hu := w.upper _ hf (fun _ => had.trans hd) i had
      exact abs_le.mpr ⟨by linarith only [w.nn i], by linarith only [hu]⟩
    _ ≤ _ := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith only [ht, w.total]

/-- One profile works simultaneously for every choice of excursion and destination X. -/
def C (g : Grid) (Φ : Prices g.m) (W : Profile g.m) (K L : ℕ) (a B d : ℝ) : Profile g.m :=
  fun j => W j + 2 * ((∑ i ∈ window K L j, (2 * W i + |Φ.price (flat g.m a) i|)) +
    2 * (g.s * B)) / d

def bufferBound (K L : ℕ) (B d : ℝ) : ℝ :=
  B + 2 * (((L + 3*K + 1 : ℕ) : ℝ) * (4 * B) + 2 * B) / d

theorem le_C (K L : ℕ) (hn : ∀ i, 0 ≤ W i) (ht : (∑ i, W i) ≤ B)
    (hd : 0 < d) (j : Fin g.m) : W j ≤ C g Φ W K L a B d j := by
  have hB : 0 ≤ B := (sum_nonneg fun i _ => hn i).trans ht
  apply le_add_of_nonneg_right
  exact div_nonneg (mul_nonneg zero_le_two (add_nonneg
    (sum_nonneg fun i _ => add_nonneg (mul_nonneg zero_le_two (hn i)) (abs_nonneg _))
    (mul_nonneg zero_le_two (mul_nonneg g.pos.le hB)))) hd.le

theorem C_nonneg (K L : ℕ) (hn : ∀ i, 0 ≤ W i) (ht : (∑ i, W i) ≤ B)
    (hd : 0 < d) (j : Fin g.m) : 0 ≤ C g Φ W K L a B d j :=
  (hn j).trans (le_C K L hn ht hd j)

/-- Only the two outer endpoints matter. The buffer can end anywhere in the window. -/
theorem budget_le_C {c : Cuts g.m} {j : Fin g.m}
    (hs : c.start = j.val - (L + 2*K)) (he : c.stop = min g.m (j.val + 1 + K))
    (hn : ∀ i, 0 ≤ W i) (hd : 0 < d) :
    2 * (E g c Φ W a B + F g c W B) / d ≤ C g Φ W K L a B d j := by
  have hw := cuts_subset_window hs he
  have hi : c.I ⊆ window K L j := subset_trans subset_union_left hw
  have hu := sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => hn i)
  have hb := sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => hn i)
  have hp := sum_le_sum_of_subset_of_nonneg hi
    (fun i _ _ => abs_nonneg (Φ.price (flat g.m a) i))
  refine le_trans ?_ (le_add_of_nonneg_left (hn j))
  apply div_le_div_of_nonneg_right _ hd.le
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  unfold E F
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hu, hb, hp]

theorem sum_C_le (K L : ℕ) (hm : g.s * g.m ≤ 1) (hn : ∀ i, 0 ≤ W i)
    (ht : (∑ i, W i) ≤ B) (hp : (∑ i, |Φ.price (flat g.m a) i|) ≤ 2 * B)
    (hd : 0 < d) : (∑ j, C g Φ W K L a B d j) ≤ bufferBound K L B d := by
  have hB : 0 ≤ B := (sum_nonneg fun i _ => hn i).trans ht
  have hlocal := sum_window_le K L (m := g.m)
    (fun i => add_nonneg (mul_nonneg zero_le_two (hn i))
      (abs_nonneg (Φ.price (flat g.m a) i)))
  have hmass : (∑ i, (2 * W i + |Φ.price (flat g.m a) i|)) ≤ 4 * B := by
    rw [sum_add_distrib, ← mul_sum]
    linarith only [ht, hp]
  have hbase : (∑ _j : Fin g.m, 2 * (g.s * B)) ≤ 2 * B := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hm hB]
  unfold C bufferBound
  simp only [div_eq_mul_inv]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib]
  refine add_le_add ht (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ?_ hbase) zero_le_two) (inv_nonneg.mpr hd.le))
  exact hlocal.trans (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _))

/-- Package the uniform bounds without exposing the formula for the profile. -/
theorem exists_buffer (K L : ℕ) (hm : g.s * g.m ≤ 1) (hn : ∀ i, 0 ≤ W i)
    (ht : (∑ i, W i) ≤ B) (hp : (∑ i, |Φ.price (flat g.m a) i|) ≤ 2 * B)
    (hd : 0 < d) :
    ∃ Z : Profile g.m, (∀ j, 0 ≤ Z j) ∧ (∀ j, W j ≤ Z j) ∧
      (∀ (j : Fin g.m) (c : Cuts g.m), c.start = j.val - (L + 2*K) →
        c.stop = min g.m (j.val + 1 + K) → 2 * (E g c Φ W a B + F g c W B) / d ≤ Z j) ∧
      (∑ j, Z j) ≤ bufferBound K L B d :=
  ⟨C g Φ W K L a B d, C_nonneg K L hn ht hd, le_C K L hn ht hd,
    fun _ _ hs he => budget_le_C hs he hn hd, sum_C_le K L hm hn ht hp hd⟩

theorem ordered_sum_C_le (K L : ℕ) (h : Tests g Φ) (hs : g.s ≤ 1/2)
    (hm : g.s * g.m ≤ 1) (ha : a ∈ g.S) (had : a ≤ d) (hd : d < 1) :
    (∑ j, C g Φ (Ordered.envelope g Φ d) K L a (2 + 1/(1-d)) d j) ≤
      bufferBound K L (2 + 1/(1-d)) d := by
  have w := canonical_envelope h hs hd
  exact sum_C_le K L hm w.nn w.total (w.flat_bound h ha had hd.le)
    (g.pos.trans_le ((g.least _ ha).trans had))

/-- Direct use of the two-road price bound at the center of an excursion. -/
theorem price_le_C {c : Cuts g.m} {j : Fin g.m} {X : Profile g.m} {u U : ℝ}
    (h : Tests g Φ) (H : Shape g c X a d u U)
    (w : Envelope g Φ W d B) (l : LocalBounds c Φ X W a)
    (hs : c.start = j.val - (L + 2*K)) (hm : c.mid = j.val - 2*K)
    (he : c.stop = min g.m (j.val + 1 + K)) :
    Φ.price X j ≤ C g Φ W K L a B d j := by
  have hj : j ∈ c.R := (c.mem_R j).mpr (by omega)
  exact (price_bound h H w l hj).trans (budget_le_C hs he w.nn (g.pos.trans_le H.sd))

end
end Traffic.ExRoads

#print axioms Traffic.ExRoads.window_overlap
#print axioms Traffic.ExRoads.sum_window_le
#print axioms Traffic.ExRoads.Envelope.flat_bound
#print axioms Traffic.ExRoads.le_C
#print axioms Traffic.ExRoads.C_nonneg
#print axioms Traffic.ExRoads.budget_le_C
#print axioms Traffic.ExRoads.sum_C_le
#print axioms Traffic.ExRoads.exists_buffer
#print axioms Traffic.ExRoads.ordered_sum_C_le
#print axioms Traffic.ExRoads.price_le_C
