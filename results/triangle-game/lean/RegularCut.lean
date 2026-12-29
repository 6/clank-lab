import LemmaTwoOrder
import LeafPairs

/-!
# One regular cut for several sparse directed graphs

Instead of Scott's theorem. The energy of a pair of classes with `e` edges (over `d`) and area `A` is
`F e A = max {2 a e - a² A : a ≤ 4}`: the square of the density up to density `4 d`, then linear. So it is at most `8 e`
for classes of any size, and it never falls under refinement. No class has to be dropped before the last round.
-/

namespace RegCut

open Finset Chance ChanceTest
open scoped Classical

universe u

/-! ### The capped energy -/

/-- The energy of one pair of classes. -/
noncomputable def F (e A : ℝ) : ℝ := 2 * min 4 (e / A) * e - min 4 (e / A) ^ 2 * A

lemma F_ge {e A a : ℝ} (hA : 0 ≤ A) (h0 : A = 0 → e = 0) (ha : a ≤ 4) : 2 * a * e - a ^ 2 * A ≤ F e A := by
  unfold F
  rcases hA.eq_or_lt with h | h
  · rw [h0 h.symm, ← h]; simp
  obtain ⟨x, rfl⟩ : ∃ x, e = x * A := ⟨e / A, (div_mul_cancel₀ _ h.ne').symm⟩
  rw [mul_div_cancel_right₀ _ h.ne']
  rcases le_total x 4 with c | c
  · rw [min_eq_right c]
    have := mul_nonneg (sq_nonneg (x - a)) h.le
    linarith
  · rw [min_eq_left c]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (by linarith : 0 ≤ 2 * x - (4 + a))) h.le
    linarith

lemma F_le {e A : ℝ} (he : 0 ≤ e) (hA : 0 ≤ A) : F e A ≤ 8 * e := by
  unfold F
  have a := mul_le_mul_of_nonneg_right (min_le_left 4 (e / A)) he
  have b : 0 ≤ min 4 (e / A) ^ 2 * A := by positivity
  linarith

/-! ### Edges and areas as sums over pairs -/

variable {V : Type u} [Fintype V] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The class `l` of `c`. -/
noncomputable def fib (c : V → ι) (l : ι) : Finset V := univ.filter fun v => c v = l

/-- `1/d` for an edge, else `0`. -/
noncomputable def wt (G : V → Finset V) (d : ℝ) (x : V × V) : ℝ := (if x.2 ∈ G x.1 then 1 else 0) / d

omit [Fintype V] in
lemma sum_wt (G : V → Finset V) (d : ℝ) (S C : Finset V) : ∑ x ∈ S ×ˢ C, wt G d x = edges G S C / d := by
  unfold wt
  rw [← sum_div, sum_product, edges_cast]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext u; simp [and_comm]

/-- The edges (over `d`) and the area of a pair of classes. -/
noncomputable def E (G : V → Finset V) (d : ℝ) (c : V → ι) (p : ι × ι) : ℝ := edges G (fib c p.1) (fib c p.2) / d

noncomputable def A (c : V → ι) (p : ι × ι) : ℝ := (fib c p.1).card * (fib c p.2).card

/-- The energy of a partition. -/
noncomputable def En (G : V → Finset V) (d : ℝ) (c : V → ι) : ℝ := ∑ p, F (E G d c p) (A c p)

omit [Fintype ι] in
lemma A_nonneg (c : V → ι) (p : ι × ι) : 0 ≤ A c p := by unfold A; positivity

omit [Fintype V] in
lemma no_edges {G : V → Finset V} {S C : Finset V} (h : (S.card : ℝ) * C.card = 0) : (edges G S C : ℝ) = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · rw [Nat.cast_eq_zero, card_eq_zero] at h; rw [h]; simp [edges]
  · rw [Nat.cast_eq_zero, card_eq_zero] at h; rw [h]; simp [edges]

lemma split_sum (c : V → ι) (f : V × V → ℝ) : ∑ x, f x = ∑ p : ι × ι, ∑ x ∈ fib c p.1 ×ˢ fib c p.2, f x := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x : V × V => (c x.1, c x.2)) fun _ _ => mem_univ _]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  ext x; simp [fib, Prod.ext_iff]

omit [Fintype ι] in
lemma one_pair (G : V → Finset V) (d : ℝ) (c : V → ι) (p : ι × ι) (a : ℝ) :
    ∑ x ∈ fib c p.1 ×ˢ fib c p.2, (2 * a * wt G d x - a ^ 2) = 2 * a * E G d c p - a ^ 2 * A c p := by
  rw [sum_sub_distrib, ← mul_sum, sum_wt, sum_const, nsmul_eq_mul, card_product]
  unfold E A; push_cast; ring

/-- Any choice of slopes `≤ 4` on the pairs of classes gives a lower bound of the energy. -/
lemma En_ge (G : V → Finset V) (d : ℝ) (c : V → ι) (α : ι × ι → ℝ) (h : ∀ p, α p ≤ 4) :
    ∑ x : V × V, (2 * α (c x.1, c x.2) * wt G d x - α (c x.1, c x.2) ^ 2) ≤ En G d c := by
  rw [split_sum c]
  refine sum_le_sum fun p _ => ?_
  rw [sum_congr rfl fun x hx => ?_, one_pair G d c p (α p)]
  · exact F_ge (A_nonneg c p) (fun h0 => by unfold E; rw [no_edges h0, zero_div]) (h p)
  · have h1 : (c x.1, c x.2) = p := by simpa [fib, Prod.ext_iff] using hx
    rw [h1]

/-- The best slope of a pair. -/
noncomputable def slope (G : V → Finset V) (d : ℝ) (c : V → ι) (p : ι × ι) : ℝ := min 4 (E G d c p / A c p)

lemma En_eq (G : V → Finset V) (d : ℝ) (c : V → ι) : En G d c =
    ∑ p : ι × ι, ∑ x ∈ fib c p.1 ×ˢ fib c p.2, (2 * slope G d c p * wt G d x - slope G d c p ^ 2) := by
  exact sum_congr rfl fun p _ => (one_pair G d c p _).symm

lemma En_nonneg (G : V → Finset V) (d : ℝ) (c : V → ι) : 0 ≤ En G d c := by
  simpa using En_ge G d c (fun _ => 0) (fun _ => by norm_num)

/-- The energy is bounded for every partition. -/
lemma En_le {G : V → Finset V} {d x : ℝ} (d0 : 0 < d) (sp : Sparse G d x) (c : V → ι) :
    En G d c ≤ 8 * ((Fintype.card V : ℝ) ^ 2 + x) := by
  have a : En G d c ≤ ∑ p : ι × ι, 8 * E G d c p :=
    sum_le_sum fun p _ => F_le (by unfold E; positivity) (A_nonneg c p)
  have b : ∑ p : ι × ι, E G d c p = edges G univ univ / d := by
    rw [← sum_wt, univ_product_univ, split_sum c]
    exact sum_congr rfl fun p _ => (sum_wt _ _ _ _).symm
  rw [← mul_sum, b] at a
  have s := sp univ univ
  rw [card_univ] at s
  have : (edges G univ univ : ℝ) / d ≤ (Fintype.card V : ℝ) ^ 2 + x := by rw [div_le_iff₀ d0]; linarith
  linarith

/-! ### One round -/

/-- The labels of the next round: the old one, and for each pair of classes whether `v` is in either witness. -/
abbrev Lab (ι : Type*) := ι × (ι × ι → Bool × Bool)

/-- **Gain.** Cut all classes by the witnesses `S p`, `C p` of the pairs in `Bad`. If they have density `≤ 4 d` as the
pairs themselves, and it is off by more than `δ d` on at least `δ²` of the area, the energy grows by `δ⁴` times
the area of `Bad`. -/
theorem gain {G : V → Finset V} {d δ : ℝ} (d0 : 0 < d) (δ0 : 0 < δ) (c : V → ι) (Bad : Finset (ι × ι))
    (S C : ι × ι → Finset V) (hS : ∀ p ∈ Bad, S p ⊆ fib c p.1) (hC : ∀ p ∈ Bad, C p ⊆ fib c p.2)
    (low : ∀ p ∈ Bad, E G d c p ≤ 4 * A c p)
    (low' : ∀ p ∈ Bad, (edges G (S p) (C p) : ℝ) ≤ 4 * d * ((S p).card * (C p).card))
    (large : ∀ p ∈ Bad, δ ^ 2 * A c p ≤ (S p).card * (C p).card)
    (off : ∀ p ∈ Bad, δ * d * (S p).card * (C p).card <
      |(edges G (S p) (C p) : ℝ) - dens G (fib c p.1) (fib c p.2) * (S p).card * (C p).card|)
    (c' : V → κ) (r : κ → Lab ι) (hr : ∀ v, r (c' v) = (c v, fun p => (decide (v ∈ S p), decide (v ∈ C p)))) :
    En G d c + δ ^ 4 * ∑ p ∈ Bad, A c p ≤ En G d c' := by
  set t : ι × ι → ℝ := fun p => edges G (S p) (C p) / d / ((S p).card * (C p).card) with ht
  set μ := slope G d c with hμ
  let α : κ × κ → ℝ := fun y =>
    let l := (r y.1).1; let k := (r y.2).1
    if (l, k) ∈ Bad ∧ ((r y.1).2 (l, k)).1 = true ∧ ((r y.2).2 (l, k)).2 = true then min 4 (t (l, k)) else μ (l, k)
  have hα : ∀ y, α y ≤ 4 := fun y => by
    simp only [α]; split_ifs
    · exact min_le_left _ _
    · exact min_le_left _ _
  refine le_trans ?_ (En_ge G d c' α hα)
  have pad : ∑ p ∈ Bad, δ ^ 4 * A c p = ∑ p : ι × ι, if p ∈ Bad then δ ^ 4 * A c p else 0 := by simp
  rw [split_sum c, En_eq, mul_sum, pad, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have val : ∀ x ∈ fib c p.1 ×ˢ fib c p.2,
      α (c' x.1, c' x.2) = if p ∈ Bad ∧ x.1 ∈ S p ∧ x.2 ∈ C p then min 4 (t p) else μ p := fun x hx => by
    have h1 : c x.1 = p.1 ∧ c x.2 = p.2 := by simpa [fib] using hx
    simp only [α, hr, h1.1, h1.2, decide_eq_true_eq]
  have rhs : ∑ x ∈ fib c p.1 ×ˢ fib c p.2, (2 * α (c' x.1, c' x.2) * wt G d x - α (c' x.1, c' x.2) ^ 2) =
      ∑ x ∈ fib c p.1 ×ˢ fib c p.2, ((2 * (if p ∈ Bad ∧ x.1 ∈ S p ∧ x.2 ∈ C p then min 4 (t p) else μ p) *
          wt G d x - (if p ∈ Bad ∧ x.1 ∈ S p ∧ x.2 ∈ C p then min 4 (t p) else μ p) ^ 2)) :=
    sum_congr rfl fun x hx => by rw [val x hx]
  rw [rhs]
  by_cases hp : p ∈ Bad
  · -- a pair of `Bad`
    set A' : ℝ := (S p).card * (C p).card with hA'
    have A0 : 0 ≤ A' := by positivity
    have oh := off p hp
    have Ap : 0 < A' := by
      rcases A0.eq_or_lt with h | h
      · have e1 : δ * d * (S p).card * (C p).card = δ * d * A' := by rw [hA']; ring
        have e2 : ChanceTest.dens G (fib c p.1) (fib c p.2) * (S p).card * (C p).card =
          ChanceTest.dens G (fib c p.1) (fib c p.2) * A' := by rw [hA']; ring
        rw [no_edges (G := G) h.symm, e1, e2, ← h] at oh; simp at oh
      · exact h
    have tA : edges G (S p) (C p) / d = t p * A' := (div_mul_cancel₀ _ Ap.ne').symm
    have t4 : t p ≤ 4 := by
      rw [ht]; exact div_le_of_le_mul₀ A0 (by norm_num) (by
        rw [div_le_iff₀ d0]; have := low' p hp; linarith)
    have μ1 : μ p = E G d c p / A c p :=
      min_eq_right (div_le_of_le_mul₀ (A_nonneg c p) (by norm_num) (low p hp))
    have dn : dens G (fib c p.1) (fib c p.2) = d * μ p := by
      rw [μ1]; unfold ChanceTest.dens E A; rw [div_right_comm, mul_div_cancel₀ _ d0.ne']
    have ed : (edges G (S p) (C p) : ℝ) = d * (t p * A') := by rw [← tA, mul_div_cancel₀ _ d0.ne']
    have far : δ < |t p - μ p| := by
      have e1 : d * (t p * A') - d * μ p * (S p).card * (C p).card = d * A' * (t p - μ p) := by rw [hA']; ring
      rw [ed, dn, e1, abs_mul, abs_of_pos (mul_pos d0 Ap)] at oh
      have : d * A' * δ < d * A' * |t p - μ p| := by rw [hA'] at oh ⊢; linarith
      exact lt_of_mul_lt_mul_left this (mul_pos d0 Ap).le
    have sq1 : δ ^ 2 ≤ (t p - μ p) ^ 2 := by
      rw [← sq_abs (t p - μ p)]; gcongr
    have sub : S p ×ˢ C p ⊆ fib c p.1 ×ˢ fib c p.2 := product_subset_product (hS p hp) (hC p hp)
    have new : ∑ x ∈ fib c p.1 ×ˢ fib c p.2, ((2 * (if p ∈ Bad ∧ x.1 ∈ S p ∧ x.2 ∈ C p then min 4 (t p) else μ p) *
          wt G d x - (if p ∈ Bad ∧ x.1 ∈ S p ∧ x.2 ∈ C p then min 4 (t p) else μ p) ^ 2)) =
        ∑ x ∈ fib c p.1 ×ˢ fib c p.2, (2 * μ p * wt G d x - μ p ^ 2) +
          ∑ x ∈ S p ×ˢ C p, (2 * (t p - μ p) * wt G d x - (t p ^ 2 - μ p ^ 2)) := by
      rw [← inter_eq_right.2 sub, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x.1 ∈ S p ∧ x.2 ∈ C p
      · rw [ite_eq_left ⟨hp, h⟩, ite_eq_left (mem_product.2 h), min_eq_right t4]; ring
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right fun h' => h (mem_product.1 h')]; ring
    have piece : ∑ x ∈ S p ×ˢ C p, (2 * (t p - μ p) * wt G d x - (t p ^ 2 - μ p ^ 2)) =
        2 * (t p - μ p) * (t p * A') - A' * (t p ^ 2 - μ p ^ 2) := by
      rw [sum_sub_distrib, ← mul_sum, sum_wt, tA, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← hA']
    rw [new, ite_eq_left hp, piece]
    have g1 := mul_le_mul_of_nonneg_right sq1 A0
    have g2 := mul_le_mul_of_nonneg_left (large p hp) (sq_nonneg δ)
    linarith
  · rw [ite_eq_right hp, add_zero]
    refine (sum_congr rfl fun x _ => ?_).le
    rw [ite_eq_right fun h => hp h.1]

/-- The number of labels after one round. -/
def nxt (M : ℕ) : ℕ := Fintype.card (Lab (Fin M))

lemma le_nxt (M : ℕ) : M ≤ nxt M := by
  have := Fintype.card_le_of_injective (fun l : Fin M => ((l, fun _ => (true, true)) : Lab (Fin M)))
    fun a b h => (Prod.ext_iff.1 h).1
  simpa [nxt] using this

lemma le_iter (r M : ℕ) : M ≤ nxt^[r] M := by
  induction r generalizing M with
  | zero => exact le_rfl
  | succ r ih => rw [Function.iterate_succ_apply]; exact (le_nxt M).trans (ih _)

/-- The pairs of classes with at least `β` vertices each that aren't regular. -/
noncomputable def irr {M : ℕ} (G : V → Finset V) (δ d β : ℝ) (c : V → Fin M) : Finset (Fin M × Fin M) :=
  univ.filter fun p => (β ≤ (fib c p.1).card ∧ β ≤ (fib c p.2).card) ∧
    ¬ Regular G δ (δ * d) (dens G (fib c p.1) (fib c p.2)) (fib c p.1) (fib c p.2)

/-- **One round:** a refinement with at most `nxt M` classes gains `δ⁴` times the area of the irregular pairs. -/
theorem round {M : ℕ} {G : V → Finset V} {d δ β x : ℝ} (d0 : 0 < d) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (β0 : 0 ≤ β)
    (sp : Sparse G d x) (hx : x ≤ δ ^ 2 * β ^ 2) (c : V → Fin M) :
    ∃ (c' : V → Fin (nxt M)) (π : Fin (nxt M) → Fin M), (∀ v, c v = π (c' v)) ∧
      En G d c + δ ^ 4 * ∑ p ∈ irr G δ d β c, A c p ≤ En G d c' := by
  have wit : ∀ p ∈ irr G δ d β c, ∃ S C : Finset V, S ⊆ fib c p.1 ∧ C ⊆ fib c p.2 ∧
      δ * (fib c p.1).card ≤ S.card ∧ δ * (fib c p.2).card ≤ C.card ∧ δ * d * S.card * C.card <
        |(edges G S C : ℝ) - dens G (fib c p.1) (fib c p.2) * S.card * C.card| := fun p hp => by
    have h := (mem_filter.1 hp).2.2
    unfold Regular at h; push Not at h
    obtain ⟨S, hS, C, hC, a, b, l⟩ := h
    exact ⟨S, C, hS, hC, a, b, l⟩
  choose! S C hS hC s1 s2 off using wit
  let eq := Fintype.equivFin (Lab (Fin M))
  have ar : ∀ p ∈ irr G δ d β c, β ^ 2 ≤ A c p := fun p hp => by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2.1
    unfold A; rw [sq]; exact mul_le_mul h1 h2 β0 (Nat.cast_nonneg _)
  have large : ∀ p ∈ irr G δ d β c, δ ^ 2 * A c p ≤ (S p).card * (C p).card := fun p hp => by
    have := mul_le_mul (s1 p hp) (s2 p hp) (by positivity) (Nat.cast_nonneg _)
    unfold A; linarith
  have δ2 : δ ^ 2 ≤ 1 := pow_le_one₀ δ0.le δ1
  refine ⟨fun v => eq (c v, fun p => (decide (v ∈ S p), decide (v ∈ C p))), fun y => (eq.symm y).1,
    fun v => by simp, ?_⟩
  refine gain d0 δ0 c _ S C hS hC (fun p hp => ?_) (fun p hp => ?_) large off _ eq.symm fun v => by simp
  · unfold E
    rw [div_le_iff₀ d0]
    have a := sp (fib c p.1) (fib c p.2)
    have b : x ≤ A c p := hx.trans ((mul_le_of_le_one_left (sq_nonneg β) δ2).trans (ar p hp))
    have := mul_le_mul_of_nonneg_left b d0.le
    have : 0 ≤ d * A c p := mul_nonneg d0.le (A_nonneg c p)
    unfold A at *; linarith
  · have a := sp (S p) (C p)
    have b : x ≤ (S p).card * (C p).card :=
      hx.trans ((mul_le_mul_of_nonneg_left (ar p hp) (sq_nonneg δ)).trans (large p hp))
    have := mul_le_mul_of_nonneg_left b d0.le
    have : 0 ≤ d * (((S p).card : ℝ) * (C p).card) := by positivity
    linarith

/-- **All rounds.** `s` graphs at once. After at most `r` rounds the irregular pairs have area at most `a`. -/
theorem rounds {s m : ℕ} {G : ℕ → V → Finset V} {d : ℕ → ℝ} {δ β x a : ℝ} (d0 : ∀ i < s, 0 < d i) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1) (β0 : 0 ≤ β) (sp : ∀ i < s, Sparse (G i) (d i) x) (hx : x ≤ δ ^ 2 * β ^ 2) (r : ℕ) :
    ∀ (M : ℕ) (c : V → Fin M), nxt^[r] M ≤ m →
      s * (8 * ((Fintype.card V : ℝ) ^ 2 + x)) < ∑ i ∈ range s, En (G i) (d i) c + r * (δ ^ 4 * a) →
      ∃ (M' : ℕ) (c' : V → Fin M') (π : Fin M' → Fin M), M' ≤ m ∧ (∀ v, c v = π (c' v)) ∧
        ∀ i < s, ∑ p ∈ irr (G i) δ (d i) β c', A c' p ≤ a := by
  have top : ∀ (M : ℕ) (c : V → Fin M),
      ∑ i ∈ range s, En (G i) (d i) c ≤ s * (8 * ((Fintype.card V : ℝ) ^ 2 + x)) := fun M c => by
    refine (sum_le_sum fun i hi => En_le (d0 i (mem_range.1 hi)) (sp i (mem_range.1 hi)) c).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  induction r with
  | zero => intro M c _ h; have := top M c; simp at h; linarith
  | succ r ih =>
    intro M c hm h
    by_cases good : ∀ i < s, ∑ p ∈ irr (G i) δ (d i) β c, A c p ≤ a
    · exact ⟨M, c, id, (le_iter _ _).trans hm, fun _ => rfl, good⟩
    push Not at good
    obtain ⟨i, hi, big⟩ := good
    obtain ⟨c', π, ref, g⟩ := round (d0 i hi) δ0 δ1 β0 (sp i hi) hx c
    have up : ∀ j ∈ range s, En (G j) (d j) c + (if j = i then δ ^ 4 * a else 0) ≤ En (G j) (d j) c' := by
      intro j hj
      split_ifs with ji
      · subst ji
        have := mul_le_mul_of_nonneg_left big.le (by positivity : 0 ≤ δ ^ 4)
        linarith
      · rw [add_zero]
        have := En_ge (G j) (d j) c' (fun y => slope (G j) (d j) c (π y.1, π y.2)) fun _ => min_le_left _ _
        refine le_trans (le_of_eq ?_) this
        rw [En_eq, split_sum c]
        refine sum_congr rfl fun p _ => sum_congr rfl fun x hx => ?_
        have h1 : c x.1 = p.1 ∧ c x.2 = p.2 := by simpa [fib] using hx
        rw [← ref, ← ref, h1.1, h1.2]
    have tot := sum_le_sum up
    rw [sum_add_distrib, sum_ite_eq' (range s) i, ite_eq_left (mem_range.2 hi)] at tot
    rw [Function.iterate_succ_apply] at hm
    push_cast at h
    obtain ⟨M', c'', π', hM, ref', done⟩ := ih (nxt M) c' hm (by linarith)
    exact ⟨M', c'', π ∘ π', hM, fun v => by rw [ref, ref', Function.comp_apply], done⟩

/-! ### Start and end -/

/-- A partition into few parts of at most `s` vertices. -/
lemma chop {s T : ℕ} (s1 : 1 ≤ s) (h : Fintype.card V < s * T) : ∃ c : V → Fin T, ∀ l, (fib c l).card ≤ s := by
  let f := Fintype.equivFin V
  refine ⟨fun v => ⟨f v / s, Nat.div_lt_of_lt_mul ((f v).2.trans h)⟩, fun l => ?_⟩
  have : (fib (fun v => (⟨f v / s, Nat.div_lt_of_lt_mul ((f v).2.trans h)⟩ : Fin T)) l).card ≤
      (Finset.Ico (l.1 * s) (l.1 * s + s)).card := by
    refine card_le_card_of_injOn (fun v => (f v : ℕ)) (fun v hv => ?_) fun a _ b _ e => f.injective (Fin.ext e)
    have h1 : (f v : ℕ) / s = l := by simpa [fib, Fin.ext_iff] using hv
    refine mem_coe.2 (mem_Ico.2 ⟨?_, ?_⟩)
    · rw [← h1]; exact Nat.div_mul_le_self _ _
    · rw [← h1]; exact Nat.lt_div_mul_add (by omega)
  simpa using this

/-- **The regular cut.** For `s` directed graphs, a start with at most `g` parts and `δ` there are `m`, `b₁`, `ε₀` and
`n₀`: if `n ≥ n₀` and each `G i` is sparse with density `d i` and error `ε₀ n²`, there is one cut that is regular
for all of them. The classes `k ≥ 1` are empty or have between `b₁ n` and `δ n` vertices, each inside one part of the
start; `V_0` has at most `δ n`. -/
theorem regular_cut (s g : ℕ) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) : ∃ (m : ℕ) (b₁ ε₀ : ℝ) (n₀ : ℕ), 0 < b₁ ∧ 0 < ε₀ ∧
    ∀ (V : Type u) [Fintype V] (G : ℕ → V → Finset V) (d : ℕ → ℝ) (part : V → Fin g), n₀ ≤ Fintype.card V →
      (∀ i < s, 0 < d i) → (∀ i < s, Sparse (G i) (d i) (ε₀ * (Fintype.card V : ℝ) ^ 2)) →
      ∃ cut : V → Fin (m + 1),
        (∀ k ≠ 0, cls cut k = ∅ ∨ (b₁ * Fintype.card V ≤ (cls cut k).card ∧
          ((cls cut k).card : ℝ) ≤ δ * Fintype.card V)) ∧
        (∀ v w, cut v ≠ 0 → cut v = cut w → part v = part w) ∧
        ((cls cut 0).card : ℝ) ≤ δ * Fintype.card V ∧
        ∀ i < s, RegularCut cut (G i) δ (δ * d i) (δ * (Fintype.card V : ℝ) ^ 2) := by
  set T := ⌈2 / δ⌉₊ + 1 with hT
  set r := ⌊16 * s / δ ^ 5⌋₊ + 1 with hr
  set M₀ := Fintype.card (Fin g × Fin T) with hM₀
  set m := nxt^[r] M₀ with hm
  set b₁ := δ / (m + 1) with hb
  have b0 : 0 < b₁ := by positivity
  have b1 : b₁ ≤ 1 := (div_le_one (by positivity)).2 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  refine ⟨m, b₁, δ ^ 2 * b₁ ^ 2, ⌈1 / δ⌉₊, b0, by positivity, ?_⟩
  intro V _ G d part hn d0 sp
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  have n1 : 1 ≤ δ * n := by
    have : 1 / δ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    rw [div_le_iff₀ δ0] at this; linarith
  have n0 : 0 < n := by by_contra h; have := mul_nonpos_of_nonneg_of_nonpos δ0.le (not_lt.1 h); linarith
  -- the start
  obtain ⟨c₁, h₁⟩ := chop (V := V) (s := ⌊δ * n⌋₊) (T := T) (Nat.le_floor (by simpa using n1)) (by
    have a : δ * n < ⌊δ * n⌋₊ + 1 := Nat.lt_floor_add_one _
    have a' : (1 : ℝ) ≤ ⌊δ * n⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using n1 : ((1 : ℕ) : ℝ) ≤ δ * n)
    have b : 2 / δ ≤ ⌈2 / δ⌉₊ := Nat.le_ceil _
    have c : (T : ℝ) = ⌈2 / δ⌉₊ + 1 := by rw [hT]; push_cast; ring
    have e : n * 2 = 2 / δ * (δ * n) := by field_simp
    have f : 2 / δ * (δ * n) ≤ 2 / δ * (2 * ⌊δ * n⌋₊) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f' : 2 / δ * (⌊δ * n⌋₊ : ℝ) ≤ ⌈2 / δ⌉₊ * ⌊δ * n⌋₊ := mul_le_mul_of_nonneg_right b (by positivity)
    have : ((Fintype.card V : ℕ) : ℝ) < ((⌊δ * n⌋₊ * T : ℕ) : ℝ) := by rw [Nat.cast_mul, c]; linarith
    exact Nat.cast_lt.1 this)
  let eq := Fintype.equivFin (Fin g × Fin T)
  have x1 : δ ^ 2 * b₁ ^ 2 * n ^ 2 ≤ n ^ 2 := by
    have := mul_le_mul (pow_le_one₀ δ0.le δ1 : δ ^ 2 ≤ 1) (pow_le_one₀ b0.le b1 : b₁ ^ 2 ≤ 1) (by positivity) one_pos.le
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  obtain ⟨M, c, π, hM, ref, good⟩ := rounds (m := m) (a := δ * n ^ 2) (β := b₁ * n) d0 δ0 δ1 (by positivity) sp
    (by linarith) r M₀ (fun v => eq (part v, c₁ v)) hm.ge (by
      have a : (0 : ℝ) ≤ ∑ i ∈ range s, En (G i) (d i) (fun v => eq (part v, c₁ v)) :=
        sum_nonneg fun i _ => En_nonneg _ _ _
      have b : 16 * s / δ ^ 5 < r := by rw [hr]; push_cast; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ (by positivity)] at b
      have b' := mul_lt_mul_of_pos_right b (by positivity : 0 < n ^ 2)
      have c := mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
      linarith)
  have start : ∀ v w, c v = c w → part v = part w ∧ c₁ v = c₁ w := fun v w h => by
    have := (ref v).trans ((congrArg π h).trans (ref w).symm)
    exact Prod.ext_iff.1 (eq.injective this)
  -- small classes go to `V_0`
  let cut : V → Fin (m + 1) := fun v =>
    if b₁ * n ≤ (fib c (c v)).card then ⟨(c v).1 + 1, by have := (c v).2; omega⟩ else 0
  have back : ∀ k ≠ 0, cls cut k = ∅ ∨ ∃ l : Fin M, k.1 = l.1 + 1 ∧ b₁ * n ≤ (fib c l).card ∧ cls cut k = fib c l := by
    intro k hk
    rcases (cls cut k).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact .inl h
    have cv : cut v = k := by simpa [cls] using hv
    by_cases big : b₁ * n ≤ (fib c (c v)).card
    · have e : k.1 = (c v).1 + 1 := by rw [← cv]; simp only [cut]; rw [ite_eq_left big]
      refine .inr ⟨c v, e, big, ?_⟩
      ext w
      simp only [cls, fib, mem_filter, mem_univ, true_and]
      constructor
      · intro hw
        by_cases bw : b₁ * n ≤ (fib c (c w)).card
        · have e' : k.1 = (c w).1 + 1 := by rw [← hw]; simp only [cut]; rw [ite_eq_left bw]
          exact Fin.ext (by omega)
        · exact absurd (by rw [← hw]; simp only [cut]; rw [ite_eq_right bw]) hk
      · intro hw; rw [← cv]; simp only [cut, hw]
    · exact absurd (by rw [← cv]; simp only [cut]; rw [ite_eq_right big]) hk
  refine ⟨cut, fun k hk => ?_, fun v w hv h => ?_, ?_, fun i hi => ?_⟩
  · rcases back k hk with h | ⟨l, _, big, h⟩
    · exact .inl h
    refine .inr ⟨by rw [h]; exact big, ?_⟩
    rw [h]
    rcases (fib c l).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · rw [h0]; simp; positivity
    have cv : c v = l := by simpa [fib] using hv
    have sub : fib c l ⊆ fib c₁ (c₁ v) := fun w hw => by
      have cw : c w = l := by simpa [fib] using hw
      simpa [fib] using (start w v (cw.trans cv.symm)).2
    exact (Nat.cast_le.2 ((card_le_card sub).trans (h₁ _))).trans (Nat.floor_le (by positivity))
  · rcases back (cut v) hv with h0 | ⟨l, _, _, hl⟩
    · exact absurd h0 (ne_empty_of_mem (by simp [cls] : v ∈ cls cut (cut v)))
    have a : v ∈ fib c l := by rw [← hl]; simp [cls]
    have b : w ∈ fib c l := by rw [← hl]; simp [cls, h]
    exact (start v w (by simp [fib] at a b; rw [a, b])).1
  · have sub : cls cut 0 ⊆ (univ.filter fun l => ((fib c l).card : ℝ) < b₁ * n).biUnion (fib c) := fun v hv => by
      have cv : cut v = 0 := by simpa [cls] using hv
      refine mem_biUnion.2 ⟨c v, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp [fib]⟩
      by_contra big
      have := congrArg Fin.val cv
      simp only [cut] at this
      rw [ite_eq_left (not_lt.1 big)] at this
      simp at this
    have a : ((cls cut 0).card : ℝ) ≤ ∑ l ∈ univ.filter (fun l => ((fib c l).card : ℝ) < b₁ * n), ((fib c l).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    refine a.trans ((sum_le_sum fun l hl => (mem_filter.1 hl).2.le).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have b : ((univ.filter fun l => ((fib c l).card : ℝ) < b₁ * n).card : ℝ) ≤ m := by
      have := (card_filter_le (univ : Finset (Fin M)) fun l => ((fib c l).card : ℝ) < b₁ * n).trans
        ((card_univ.trans (Fintype.card_fin M)).le.trans hM)
      exact_mod_cast this
    have e : (m + 1) * b₁ = δ := by rw [hb]; field_simp
    have := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ b₁ * n)
    have : 0 ≤ b₁ * n := by positivity
    rw [← e]; linarith
  · refine ⟨(main m ×ˢ main m).filter fun p => ¬ Regular (G i) δ (δ * d i)
      (dens (G i) (cls cut p.1) (cls cut p.2)) (cls cut p.1) (cls cut p.2), filter_subset _ _, fun p hp hb => ?_, ?_⟩
    · by_contra h; exact hb (mem_filter.2 ⟨hp, h⟩)
    refine le_trans ?_ (good i hi)
    -- empty classes are regular, the others are classes of `c`
    set BadC := (main m ×ˢ main m).filter fun p => ¬ Regular (G i) δ (δ * d i)
      (dens (G i) (cls cut p.1) (cls cut p.2)) (cls cut p.1) (cls cut p.2)
    have key : ∀ p ∈ BadC, ∃ l : Fin M × Fin M, l ∈ irr (G i) δ (d i) (b₁ * n) c ∧
        p.1.1 = l.1.1 + 1 ∧ p.2.1 = l.2.1 + 1 ∧
        ((cls cut p.1).card : ℝ) * (cls cut p.2).card = A c l := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨p1, p2⟩ := mem_product.1 h1
      rcases back p.1 (ne_of_mem_erase p1) with e1 | ⟨l1, q1, b1, e1⟩
      · refine absurd ?_ h2
        intro S hS C hC _ _
        rw [e1, subset_empty] at hS; rw [hS]; simp [edges]
      rcases back p.2 (ne_of_mem_erase p2) with e2 | ⟨l2, q2, b2, e2⟩
      · refine absurd ?_ h2
        intro S hS C hC _ _
        rw [e2, subset_empty] at hC; rw [hC]; simp [edges]
      rw [e1, e2] at h2
      exact ⟨(l1, l2), mem_filter.2 ⟨mem_univ _, ⟨b1, b2⟩, h2⟩, q1, q2, by rw [e1, e2]; rfl⟩
    rcases BadC.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0, sum_empty]; exact sum_nonneg fun p _ => A_nonneg c p
    have : Nonempty (Fin M × Fin M) := ⟨(key p₀ hp₀).choose⟩
    choose! f f1 f2 f3 f4 using key
    rw [sum_congr rfl f4, ← sum_image (f := A c) fun a ha b hb e => ?_]
    · exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 f1) fun p _ _ => A_nonneg c p
    · exact Prod.ext (Fin.ext (by rw [f2 a ha, f2 b hb, e])) (Fin.ext (by rw [f3 a ha, f3 b hb, e]))

end RegCut
