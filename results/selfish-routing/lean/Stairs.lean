import Events

/-!
A list of end-level labels specifies a walk in its given order. Counting
uses distinct labels, so the row and sum identities require `Nodup`.
Only the last lemmas relating a level to its position use local ordering.
-/
namespace Traffic.V2.Stairs
noncomputable section
open Finset Curl

variable {m : ℕ}

/-- Number of labels at site `i` in a list (usually a prefix). -/
def hits (xs : List (Fin m × ℕ)) (i : Fin m) : ℕ :=
  (xs.toFinset.filter (fun a => a.1 = i)).card

theorem hits_take_le (xs : List (Fin m × ℕ)) (k : ℕ) (i : Fin m) :
    hits (xs.take k) i ≤ hits xs i := by
  apply card_le_card
  intro a ha
  obtain ⟨ha, hi⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp ha)), hi⟩

variable (g : Grid) (p : Profile g.m) (τ : ℝ)
    (f : Fin g.m × ℕ → ℝ) (xs : List (Fin g.m × ℕ))

/-- Total indexing for the fields of `Walk`. The default is outside its steps. -/
def label (r : ℕ) : Fin g.m × ℕ :=
  if h : r < xs.length then xs[r] else (⟨0, g.phases⟩, 0)

theorem label_eq {r : ℕ} (hr : r < xs.length) : label g xs r = xs[r] :=
  by simp [label, hr]

def walk : Walk g where
  start := p
  count := xs.length
  site r := (label g xs r).1
  step _ := τ
  keep r := f (label g xs r)

theorem site_eq {r : ℕ} (hr : r < xs.length) :
    (walk g p τ f xs).site r = xs[r].1 := by
  simp only [walk, label_eq g xs hr]

theorem keep_eq {r : ℕ} (hr : r < xs.length) :
    (walk g p τ f xs).keep r = f xs[r] := by
  simp only [walk, label_eq g xs hr]

/-- Reindex any prefix sum by its labels, without a separate image or
cardinality assumption. -/
theorem sum_prefix {A : Type*} [AddCommMonoid A] (F : Fin g.m × ℕ → A)
    (hd : xs.Nodup) {k : ℕ} (hk : k ≤ xs.length) :
    ∑ r ∈ range k, F (label g xs r) = ∑ a ∈ (xs.take k).toFinset, F a := by
  apply sum_bij (fun r _ => label g xs r)
  · intro r hr
    have h := mem_range.mp hr
    refine List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr
      ⟨r, lt_min h (h.trans_le hk), ?_⟩)
    exact (label_eq g xs (h.trans_le hk)).symm
  · intro r hr s hs he
    have hr' := (mem_range.mp hr).trans_le hk
    have hs' := (mem_range.mp hs).trans_le hk
    rw [label_eq g xs hr', label_eq g xs hs'] at he
    exact hd.eq_of_getElem_eq hr' hs' he
  · intro a ha
    obtain ⟨r, hr, he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp ha)
    exact ⟨r, mem_range.mpr (lt_min_iff.mp hr).1,
      (label_eq g xs (lt_min_iff.mp hr).2).trans he⟩
  · intro r _
    rfl

theorem row_prefix (hd : xs.Nodup) {k : ℕ} (hk : k ≤ xs.length) (i : Fin g.m) :
    (walk g p τ f xs).row k i = p i + (hits (xs.take k) i : ℝ) * τ := by
  rw [Walk.row, Pi.add_apply, Finset.sum_apply]
  change p i + (∑ r ∈ range k, bump (label g xs r).1 τ i) = _
  rw [sum_prefix g xs (fun a => bump a.1 τ i) hd hk]
  simp only [bump, eq_comm (a := i), ← sum_filter, sum_const, nsmul_eq_mul, hits]

theorem row_final (hd : xs.Nodup) (i : Fin g.m) :
    (walk g p τ f xs).row (walk g p τ f xs).count i = p i + (hits xs i : ℝ) * τ := by
  simpa only [walk, List.take_length] using row_prefix g p τ f xs hd le_rfl i

theorem good (C : Fin g.m → ℕ) (hd : xs.Nodup) (hτ : 0 < τ)
    (hf : ∀ a ∈ xs, f a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ i, hits xs i ≤ C i)
    (hp : ∀ i, ∀ l : ℕ, l ≤ C i → p i + (l : ℝ) * τ ∈ g.S) :
    (walk g p τ f xs).Good := by
  refine ⟨?_, fun _ _ => hτ, ?_⟩
  · intro k hk i
    rw [row_prefix g p τ f xs hd hk]
    exact hp i _ ((hits_take_le xs k i).trans (hc i))
  · intro r hr
    rw [keep_eq g p τ f xs hr]
    exact hf _ (List.getElem_mem hr)

theorem sum_steps (F : ℝ → ℝ → ℝ) (hd : xs.Nodup) :
    ∑ r ∈ range (walk g p τ f xs).count,
      F ((walk g p τ f xs).keep r) ((walk g p τ f xs).step r) =
      ∑ a ∈ xs.toFinset, F (f a) τ := by
  simpa only [walk, List.take_length] using sum_prefix g xs (fun a => F (f a) τ) hd le_rfl

theorem sum_keep_mul_step (hd : xs.Nodup) :
    ∑ r ∈ range (walk g p τ f xs).count,
      (walk g p τ f xs).keep r * (walk g p τ f xs).step r =
      ∑ a ∈ xs.toFinset, f a * τ :=
  sum_steps g p τ f xs (· * ·) hd

theorem sum_loss_steps (hd : xs.Nodup) :
    ∑ r ∈ range (walk g p τ f xs).count,
      (1 - (walk g p τ f xs).keep r) * ((walk g p τ f xs).step r / g.m) =
      ∑ a ∈ xs.toFinset, (1 - f a) * (τ / g.m) :=
  sum_steps g p τ f xs (fun b t => (1 - b) * (t / g.m)) hd

/-- The first `n` end levels at a site, with the first step ending at 2. -/
def levels (i : Fin m) (n : ℕ) : Finset (Fin m × ℕ) :=
  (range n).map ⟨fun l => (i, l + 2), by
    intro a b h
    exact Nat.add_right_cancel (congrArg Prod.snd h)⟩

theorem mem_levels {i j : Fin m} {l n : ℕ} :
    (j, l) ∈ levels i n ↔ j = i ∧ 2 ≤ l ∧ l ≤ n + 1 := by
  rw [levels, mem_map]
  change (∃ a ∈ range n, (i, a + 2) = (j, l)) ↔ _
  simp only [mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, hl, hu⟩
    exact ⟨l - 2, by omega, rfl, by omega⟩

theorem hits_le_of_levels {ys : List (Fin m × ℕ)} {C : Fin m → ℕ}
    (hl : ∀ a ∈ ys, 2 ≤ a.2 ∧ a.2 ≤ C a.1 + 1) (i : Fin m) :
    hits ys i ≤ C i := by
  have hsub : ys.toFinset.filter (fun a => a.1 = i) ⊆ levels i (C i) := by
    rintro ⟨j, l⟩ ha
    obtain ⟨ha, hi⟩ := mem_filter.mp ha
    change j = i at hi
    subst j
    exact mem_levels.mpr ⟨rfl, hl _ (List.mem_toFinset.mp ha)⟩
  simpa only [levels, card_map, card_range, hits] using card_le_card hsub

theorem good_of_levels (C : Fin g.m → ℕ) (hd : xs.Nodup) (hτ : 0 < τ)
    (hf : ∀ a ∈ xs, f a ∈ Set.Icc (0 : ℝ) 1)
    (hl : ∀ a ∈ xs, 2 ≤ a.2 ∧ a.2 ≤ C a.1 + 1)
    (hp : ∀ i, ∀ l : ℕ, l ≤ C i → p i + (l : ℝ) * τ ∈ g.S) :
    (walk g p τ f xs).Good :=
  good g p τ f xs C hd hτ hf (hits_le_of_levels hl) hp

/-- An exact count for a prefix containing precisely levels 2 through `n+1`
of site `i`. There is no condition on the other sites. -/
theorem hits_eq_of_levels {ys : List (Fin m × ℕ)} {i : Fin m} {n : ℕ}
    (h : ∀ l, (i, l) ∈ ys ↔ 2 ≤ l ∧ l ≤ n + 1) :
    hits ys i = n := by
  have he : ys.toFinset.filter (fun a => a.1 = i) = levels i n := by
    ext ⟨j, l⟩
    by_cases hj : j = i
    · subst j
      simp only [mem_filter, List.mem_toFinset, h, and_true, mem_levels, true_and]
    · simp [mem_levels, hj]
  rw [hits, he, levels, card_map, card_range]

/-- Local ordering only compares labels of the same site. -/
def Ordered (ys : List (Fin m × ℕ)) : Prop :=
  ys.Pairwise (fun a b => a.1 = b.1 → a.2 < b.2)

theorem hits_before {ys : List (Fin m × ℕ)} {r : ℕ} (hr : r < ys.length)
    (ho : Ordered ys) (hmin : ∀ a ∈ ys, 2 ≤ a.2)
    (hall : ∀ l, 2 ≤ l → l < ys[r].2 → (ys[r].1, l) ∈ ys) :
    hits (ys.take r) ys[r].1 = ys[r].2 - 2 := by
  have hord := List.pairwise_iff_getElem.mp ho
  have h2 : 2 ≤ ys[r].2 := hmin _ (List.getElem_mem hr)
  apply hits_eq_of_levels
  intro l
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨hjr, hjy⟩ := lt_min_iff.mp hj
    have hsite : ys[j].1 = ys[r].1 := by rw [he]
    have hlt := hord j r hjy hr hjr hsite
    have hlo : 2 ≤ l := hmin (ys[r].1, l) (he ▸ List.getElem_mem hjy)
    have he' : ys[j].2 = l := congrArg Prod.snd he
    exact ⟨hlo, by omega⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hall l hl (by omega))
    have hjr : j < r := by
      rcases lt_trichotomy j r with h | h | h
      · exact h
      · subst j
        have he' : ys[r].2 = l := congrArg Prod.snd he
        omega
      · have hsite : ys[j].1 = ys[r].1 := by rw [he]
        have hgt := hord r j hr hj h hsite.symm
        have he' : ys[j].2 = l := congrArg Prod.snd he
        omega
    exact ⟨j, lt_min hjr hj, he⟩

/-- An event ending at level `l` starts after `l - 2` steps and finishes
after `l - 1` steps at that site. -/
theorem row_at_label (hd : xs.Nodup) {r : ℕ} (hr : r < xs.length)
    (ho : Ordered xs) (hmin : ∀ a ∈ xs, 2 ≤ a.2)
    (hall : ∀ l, 2 ≤ l → l < xs[r].2 → (xs[r].1, l) ∈ xs) :
    (walk g p τ f xs).row r xs[r].1 = p xs[r].1 + ((xs[r].2 - 2 : ℕ) : ℝ) * τ ∧
    (walk g p τ f xs).row (r + 1) xs[r].1 = p xs[r].1 + ((xs[r].2 - 1 : ℕ) : ℝ) * τ := by
  have h := row_prefix g p τ f xs hd hr.le xs[r].1
  rw [hits_before hr ho hmin hall] at h
  refine ⟨h, ?_⟩
  have h2 : 2 ≤ xs[r].2 := hmin _ (List.getElem_mem hr)
  have he : xs[r].2 - 1 = xs[r].2 - 2 + 1 := by omega
  rw [Walk.next, Pi.add_apply, h, site_eq g p τ f xs hr, he]
  simp [walk, bump, add_mul, add_assoc]

end
end Traffic.V2.Stairs

#print axioms Traffic.V2.Stairs.sum_prefix
#print axioms Traffic.V2.Stairs.row_prefix
#print axioms Traffic.V2.Stairs.row_final
#print axioms Traffic.V2.Stairs.good
#print axioms Traffic.V2.Stairs.good_of_levels
#print axioms Traffic.V2.Stairs.sum_steps
#print axioms Traffic.V2.Stairs.sum_keep_mul_step
#print axioms Traffic.V2.Stairs.sum_loss_steps
#print axioms Traffic.V2.Stairs.hits_eq_of_levels
#print axioms Traffic.V2.Stairs.row_at_label
