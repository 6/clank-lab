import ChanceTestPlay

/-!
# Lemma 2, for a play: few pairs are ever off

`N` is the number of turns up to `s`. The moments are the times between the turns and those right after Maker's
edges. Hypotheses: a cut whose classes are regular for the graphs of the first `⌊i ν q / 4⌋` neighbours, and no dense
spots in Maker's graph.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

variable {V : Type*} [Fintype V] {P : ℕ → Pos V} {e : ℕ → V × V} {q N : ℕ}

/-! ### Levels -/

omit [Fintype V] in
/-- Once `Q` neighbours are there, nothing changes. -/
lemma first_stays {Q s t : ℕ} (st : s ≤ t) {z : V} (full : (first Q (hist e s) z).card = Q) :
    first Q (hist e t) z = first Q (hist e s) z := by
  induction t, st using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hist, first, ih, ite_eq_right (by omega)]

lemma first_cap {Q Q' : ℕ} (le : Q ≤ Q') (h : List (V × V)) (z : V) : first Q h z ⊆ first Q' h z := by
  induction h with
  | nil => simp [first]
  | cons m h ih =>
    by_cases a : (first Q h z).card < Q
    · have e1 := first_all a
      have c1 := first_count Q' h z
      have b : (first Q' h z).card < Q' ∨ (nbrs h z).card = Q' ∨ Q' < (nbrs h z).card := by omega
      rw [e1] at a
      have b' : (first Q' h z).card < Q' := by omega
      rw [first, first, ite_eq_left (by rwa [e1]), ite_eq_left b']
      split_ifs <;> first | exact insert_subset_insert _ ih | exact ih
    · rw [first, ite_eq_right a]
      exact ih.trans (first_mono _ _ _ _)

/-- The number of neighbours in level `i`. -/
noncomputable def cap (ν : ℝ) (q i : ℕ) : ℕ := ⌊i * ν * q / 4⌋₊

/-- **The graph `H_i`:** the first `⌊i ν q / 4⌋` neighbours up to turn `N`. -/
noncomputable def lev (ν : ℝ) (q : ℕ) (e : ℕ → V × V) (N i : ℕ) : V → Finset V := first (cap ν q i) (hist e N)

/-- The levels `0 ≤ i ≤ 4 / ν`. -/
noncomputable def levels (ν : ℝ) : Finset ℕ := range (⌊4 / ν⌋₊ + 1)

/-- **Each moment is near a level:** at each time `N^q(z)` contains some `H_i(z)` and has at most `ν q / 4 + 1` more. -/
theorem level {ν : ℝ} (ν0 : 0 < ν) (q1 : 1 ≤ q) {t : ℕ} (tN : t ≤ N) (z : V) :
    ∃ i ∈ levels ν, lev ν q e N i z ⊆ first q (hist e t) z ∧
      ((first q (hist e t) z \ lev ν q e N i z).card : ℝ) ≤ ν * q / 4 + 1 := by
  set a := (first q (hist e t) z).card with ha
  have q0 : (0 : ℝ) < q := by exact_mod_cast q1
  have aq : (a : ℝ) ≤ q := by exact_mod_cast first_card q (hist e t) z
  have u : 0 < ν * q := by positivity
  set i := ⌊4 * a / (ν * q)⌋₊ with hi
  have i1 : (i : ℝ) ≤ 4 * a / (ν * q) := Nat.floor_le (by positivity)
  have i2 : 4 * a / (ν * q) < i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ u] at i1
  rw [div_lt_iff₀ u] at i2
  have c1 : (cap ν q i : ℝ) ≤ i * ν * q / 4 := Nat.floor_le (by positivity)
  have c2 : (i : ℝ) * ν * q / 4 < cap ν q i + 1 := Nat.lt_floor_add_one _
  have ca : cap ν q i ≤ a := by
    have : (cap ν q i : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have full : (first (cap ν q i) (hist e t) z).card = cap ν q i := by
    have := first_count q (hist e t) z
    rw [first_count]; omega
  have same : lev ν q e N i z = first (cap ν q i) (hist e t) z := first_stays tN full
  have sub : lev ν q e N i z ⊆ first q (hist e t) z := by
    rw [same]; exact first_cap (by have := first_card q (hist e t) z; omega) _ _
  refine ⟨i, ?_, sub, ?_⟩
  · refine mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    rw [div_le_div_iff₀ u ν0]; nlinarith
  · rw [card_sdiff_of_subset sub, same, full, ← ha, Nat.cast_sub ca]
    linarith

/-! ### Moments -/

/-- The free pairs at moment `j`: `2 t` is the time before turn `t`, `2 t + 1` the one right after Maker's edge. -/
def mom (P : ℕ → Pos V) (e : ℕ → V × V) (j : ℕ) : SimpleGraph V :=
  if j % 2 = 0 then (P (j / 2)).free else mid P e (j / 2)

/-- The number of Maker's edges at moment `j`. -/
def edgesAt (j : ℕ) : ℕ := (j + 1) / 2

lemma mom_succ (pl : Plays q N P e) {j : ℕ} (hj : j < 2 * N) : mom P e (j + 1) ≤ mom P e j := by
  unfold mom
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have a : (2 * t + 1) % 2 ≠ 0 := by omega
    have b : (2 * t) % 2 = 0 := by omega
    have c : (2 * t + 1) / 2 = t := by omega
    have d : 2 * t / 2 = t := by omega
    rw [ite_eq_right a, ite_eq_left b, c, d]
    exact mid_le t
  · have a : (2 * t + 1) % 2 ≠ 0 := by omega
    have b : (2 * t + 1 + 1) % 2 = 0 := by omega
    have c : (2 * t + 1) / 2 = t := by omega
    have d : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [ite_eq_right a, ite_eq_left b, c, d]
    exact after_le pl (by omega)

lemma mom_anti (pl : Plays q N P e) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ 2 * N) : mom P e j ≤ mom P e i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (mom_succ pl (by omega)).trans (ih (by omega))

lemma fr_mono {F F' : SimpleGraph V} (le : F' ≤ F) (w : V) : fr F' w ⊆ fr F w := fun v hv => by
  simp only [fr, mem_filter, mem_univ, true_and] at hv ⊢; exact le hv

/-- **Finitely many values of `F(w)` are enough,** for all moments: `1 / ν₃ + 1` of them, up to `ν₃ n` vertices. -/
lemma values (pl : Plays q N P e) {ν₃ : ℝ} (h3 : 0 < ν₃) (w : V) :
    ∃ Ys : Finset (Finset V), (Ys.card : ℝ) ≤ 1 / ν₃ + 1 ∧ ∀ j ≤ 2 * N, ∃ Y ∈ Ys, fr (mom P e j) w ⊆ Y ∧
      ((Y \ fr (mom P e j) w).card : ℝ) ≤ ν₃ * Fintype.card V := by
  set r := ⌊ν₃ * Fintype.card V⌋₊ with hr
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
  obtain ⟨Ys, c, near⟩ := few_times (fun j => fr (mom P e (min j (2 * N))) w)
    (fun s t st => fr_mono (mom_anti pl (by omega) (by omega)) w) r
  refine ⟨Ys, ?_, fun j hj => ?_⟩
  · have a : ((fr (mom P e (min 0 (2 * N))) w).card / (r + 1) : ℕ) ≤ (1 / ν₃ : ℝ) := by
      refine Nat.cast_div_le.trans ?_
      have x : ((fr (mom P e (min 0 (2 * N))) w).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
      have y : ν₃ * Fintype.card V < r + 1 := Nat.lt_floor_add_one _
      push_cast
      rw [div_le_div_iff₀ (by positivity) h3]
      have := mul_le_mul_of_nonneg_right x h3.le
      linarith
    have b : (Ys.card : ℝ) ≤ ((fr (mom P e (min 0 (2 * N))) w).card / (r + 1) : ℕ) + 1 := by exact_mod_cast c
    linarith
  · obtain ⟨Y, hY, sub, few⟩ := near j
    simp only [min_eq_left hj] at sub few
    refine ⟨Y, hY, sub, ?_⟩
    exact (show ((Y \ fr (mom P e j) w).card : ℝ) ≤ r by exact_mod_cast few).trans (Nat.floor_le (by positivity))

/-! ### The cut -/

/-- The density of `G` between two sets, `0` if one is empty. -/
noncomputable def dens (G : V → Finset V) (A B : Finset V) : ℝ := edges G A B / (A.card * B.card)

/-- The classes of the cut but `V_0`. -/
def main (m : ℕ) : Finset (Fin (m + 1)) := univ.erase 0

/-- **The cut is regular for `G`:** all pairs of classes `k ≥ 1` are `δ`-regular with error `ρ`, outside pairs of total
area at most `a`. -/
def RegularCut {m : ℕ} (cut : V → Fin (m + 1)) (G : V → Finset V) (δ ρ a : ℝ) : Prop :=
  ∃ Bad ⊆ main m ×ˢ main m,
    (∀ p ∈ main m ×ˢ main m, p ∉ Bad →
      Regular G δ ρ (dens G (cls cut p.1) (cls cut p.2)) (cls cut p.1) (cls cut p.2)) ∧
    ∑ p ∈ Bad, ((cls cut p.1).card : ℝ) * (cls cut p.2).card ≤ a

omit [Fintype V] in
lemma sparse_sub {G G' : V → Finset V} {d x : ℝ} (sub : ∀ z, G' z ⊆ G z) (sp : Sparse G d x) : Sparse G' d x :=
  fun S C => (Nat.cast_le.2 (sum_le_sum fun z _ => card_le_card (inter_subset_inter_right (sub z)))).trans (sp S C)

/-- The densities are at most `2 d` if the error `x` of `Sparse` is below the area of the classes. -/
lemma classes_of {m : ℕ} {cut : V → Fin (m + 1)} {G : V → Finset V} {δ ρ a d x β : ℝ}
    (reg : RegularCut cut G δ ρ a) (sp : Sparse G d x) (d0 : 0 ≤ d) (β0 : 0 ≤ β)
    (size : ∀ k ≠ 0, cls cut k = ∅ ∨ β ≤ ((cls cut k).card : ℝ)) (small : x ≤ β ^ 2) :
    ∃ h, Classes G δ ρ (2 * d) a (cls cut) (main m) (cls cut) (main m) h := by
  obtain ⟨Bad, sub, good, area⟩ := reg
  have dn : ∀ l ∈ main m, ∀ k ∈ main m, dens G (cls cut l) (cls cut k) ≤ 2 * d := by
    intro l hl k hk
    unfold dens
    rcases size l (ne_of_mem_erase hl) with h | h1
    · rw [h]; simpa using d0
    rcases size k (ne_of_mem_erase hk) with h | h2
    · rw [h]; simpa using d0
    have ar : β ^ 2 ≤ ((cls cut l).card : ℝ) * (cls cut k).card := by
      rw [sq]; exact mul_le_mul h1 h2 β0 (Nat.cast_nonneg _)
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((sp _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (small.trans ar) d0
    linarith
  refine ⟨fun l k => if (l, k) ∈ main m ×ˢ main m ∧ (l, k) ∉ Bad then dens G (cls cut l) (cls cut k) else 0,
    fun l k => ?_, fun l k => ?_, Bad, sub, fun p hp hb => ?_, fun p hp => ?_, area⟩
  · split_ifs
    · unfold dens; positivity
    · exact le_rfl
  · split_ifs with h
    · exact dn l (mem_product.1 h.1).1 k (mem_product.1 h.1).2
    · positivity
  · have : ((p.1, p.2) ∈ main m ×ˢ main m ∧ (p.1, p.2) ∉ Bad) := ⟨hp, hb⟩
    rw [ite_eq_left this]; exact good p hp hb
  · rw [ite_eq_right]; exact fun h => h.2 hp

lemma area_all {m : ℕ} (cut : V → Fin (m + 1)) :
    ∑ p ∈ main m ×ˢ main m, ((cls cut p.1).card : ℝ) * (cls cut p.2).card ≤ (Fintype.card V : ℝ) ^ 2 := by
  have one : ∑ k ∈ main m, ((cls cut k).card : ℝ) ≤ Fintype.card V := by
    have := parts cut univ (main m)
    simpa [card_univ] using this
  have p0 : 0 ≤ ∑ k ∈ main m, ((cls cut k).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [sum_product]
  simp only [← mul_sum, ← sum_mul]
  rw [sq]
  exact mul_le_mul one one p0 (Nat.cast_nonneg _)

/-! ### Lemma 2 -/

/-- The `z` outside `V_0` with `X(w,z) > ν` at some moment. -/
noncomputable def offRow {m : ℕ} (q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (cut : V → Fin (m + 1))
    (w : V) : Finset V :=
  univ.filter fun z => cut z ≠ 0 ∧ ∃ j ≤ 2 * N, ν < X q cut (hist e (edgesAt j)) (mom P e j) w z

/-- **Lemma 2 for one vertex,** in explicit form. `d`, `x` from `Sparse`, `δ`, `ρ`, `a` from the cut. -/
theorem offRow_le {m : ℕ} {b₁ ν ν₃ δ ρ a d x : ℝ} (pl : Plays q N P e) (cut : V → Fin (m + 1)) (hb : 0 ≤ b₁)
    (size : ∀ k ≠ 0, cls cut k = ∅ ∨ b₁ * Fintype.card V ≤ ((cls cut k).card : ℝ))
    (reg : ∀ i ∈ levels ν, RegularCut cut (lev ν q e N i) δ ρ a) (sp : Sparse (nbrs (hist e N)) d x)
    (ν0 : 0 < ν) (h3 : 0 < ν₃) (q1 : 1 ≤ q) (d0 : 0 ≤ d) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (ρ0 : 0 ≤ ρ)
    (small : x ≤ (b₁ * Fintype.card V) ^ 2) (step : 2 * d * (ν₃ * Fintype.card V) + 1 ≤ ν * q / 4) (w : V) :
    (offRow q ν P e N cut w).card * (ν * q / 2) ≤ (4 / ν + 1) * (1 / ν₃ + 1) *
      ((3 * ρ + 2 * (d * δ)) * (Fintype.card V : ℝ) ^ 2 + 2 * d * a + 2 * (m : ℝ) ^ 2 * (d * x)) := by
  obtain ⟨Ys, cY, near⟩ := values pl h3 w
  have sp' : ∀ i ∈ levels ν, Sparse (lev ν q e N i) d x := fun i _ => sparse_sub (fun z => first_sub _ _ _) sp
  choose! hl cl using fun i hi => classes_of (reg i hi) (sp' i hi) d0 (by positivity) size small
  have q0 : (0 : ℝ) < q := by exact_mod_cast q1
  have key := few_off (levels ν) (lev ν q e N) hl cl sp' d0 x0 δ0 δ1 ρ0 (area_all cut)
    (fun k _ k' _ ne => disjoint_left.2 fun v h1 h2 => ne (by simp [cls] at h1 h2; rw [← h1, h2])) Ys
    (μ := ν * q / 2) (s := ν * q / 4 + 1) (r := ν₃ * Fintype.card V) (by positivity : 0 ≤ 2 * d)
    (offRow q ν P e N cut w) (fun z hz => by
      obtain ⟨_, z0, j, hj, big⟩ := mem_filter.1 hz
      obtain ⟨i, hi, s1, s2⟩ := level (N := N) (e := e) ν0 q1 (t := edgesAt j) (by unfold edgesAt; omega) z
      obtain ⟨Y, hY, y1, y2⟩ := near j hj
      refine ⟨cut z, mem_erase.2 ⟨z0, mem_univ _⟩, by simp [cls], i, hi, Y, hY, first q (hist e (edgesAt j)),
        fr (mom P e j) w, s1, s2, y1, y2, ?_⟩
      refine lt_of_le_of_lt ?_ ((X_iff q1).1 big)
      linarith)
  have cm : ((main m).card : ℝ) = m := by simp [main]
  have cL : ((levels ν).card : ℝ) ≤ 4 / ν + 1 := by
    rw [levels, card_range]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 / ν)]
  rw [cm] at key
  refine key.trans ?_
  have a0 : 0 ≤ a := by
    obtain ⟨Bad, _, _, ar⟩ := reg 0 (mem_range.2 (Nat.succ_pos _))
    exact (sum_nonneg fun _ _ => by positivity).trans ar
  have : 2 * ((m : ℝ) * m) * (d * x) = 2 * (m : ℝ) ^ 2 * (d * x) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul cL cY (Nat.cast_nonneg _) (by positivity)) (by positivity)

section
variable {m : ℕ} {b₁ ν : ℝ}

/-- The pairs `(w, z)`, `w ∈ W'`, `z ∉ W'`, with `X > ν` (or `X* > ν`) at some moment up to `s`. -/
noncomputable def offAll (q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (τ : Name V m b₁ × Bool) :
    Finset (V × V) :=
  univ.filter fun p => p.1 ∈ τ.1.1.1 ∧ p.2 ∉ τ.1.1.1 ∧
    ∃ j ≤ 2 * N, ν < XX q τ.1.1.2 τ.2 (hist e (edgesAt j)) (mom P e j) p.1 p.2

/-- The moments at which the claims of (L4) are measured are among them. -/
theorem off_sub (τ : Name V m b₁ × Bool) : off q ν P e N τ ⊆ offAll q ν P e N τ := fun p hp => by
  obtain ⟨_, hw, hz, t, tN, _, big⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨mem_univ _, hw, hz, 2 * t + 1, by omega, ?_⟩
  have a : edgesAt (2 * t + 1) = t + 1 := by unfold edgesAt; omega
  have b : mom P e (2 * t + 1) = mid P e t := by
    unfold mom; rw [ite_eq_right (by omega)]; congr 1; omega
  rwa [a, b]

/-- `X`: at each `w` at most the `z` of `offRow` and those in `V_0`. -/
theorem offAll_false (name : Name V m b₁) {K : ℝ}
    (row : ∀ w, ((offRow q ν P e N name.1.2 w).card : ℝ) ≤ K) :
    ((offAll q ν P e N (name, false)).card : ℝ) ≤ name.1.1.card * (K + (cls name.1.2 0).card) := by
  have sub : offAll q ν P e N (name, false) ⊆
      (name.1.1.sigma fun w => offRow q ν P e N name.1.2 w ∪ cls name.1.2 0).image fun p => (p.1, p.2) := by
    intro p hp
    obtain ⟨_, hw, _, j, hj, big⟩ := mem_filter.1 hp
    refine mem_image.2 ⟨⟨p.1, p.2⟩, mem_sigma.2 ⟨hw, mem_union.2 ?_⟩, rfl⟩
    by_cases z0 : name.1.2 p.2 = 0
    · exact .inr (by simp [cls, z0])
    · exact .inl (mem_filter.2 ⟨mem_univ _, z0, j, hj, by simpa [XX] using big⟩)
  have c := (card_le_card sub).trans card_image_le
  rw [card_sigma] at c
  calc ((offAll q ν P e N (name, false)).card : ℝ)
      ≤ ∑ w ∈ name.1.1, ((offRow q ν P e N name.1.2 w ∪ cls name.1.2 0).card : ℝ) := by exact_mod_cast c
    _ ≤ ∑ w ∈ name.1.1, (K + (cls name.1.2 0).card) := sum_le_sum fun w _ => by
        have : ((offRow q ν P e N name.1.2 w ∪ cls name.1.2 0).card : ℝ) ≤
          (offRow q ν P e N name.1.2 w).card + (cls name.1.2 0).card := by exact_mod_cast card_union_le _ _
        linarith [row w]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- `X*`: at each `z` at most the `w` of `offRow` and those in `W' ∩ V_0`. -/
theorem offAll_true (name : Name V m b₁) {K : ℝ}
    (row : ∀ z, ((offRow q ν P e N name.1.2 z).card : ℝ) ≤ K) :
    ((offAll q ν P e N (name, true)).card : ℝ) ≤
      Fintype.card V * (K + (name.1.1 ∩ cls name.1.2 0).card) := by
  have sub : offAll q ν P e N (name, true) ⊆ ((univ : Finset V).sigma
      fun z => offRow q ν P e N name.1.2 z ∪ (name.1.1 ∩ cls name.1.2 0)).image fun p => (p.2, p.1) := by
    intro p hp
    obtain ⟨_, hw, _, j, hj, big⟩ := mem_filter.1 hp
    refine mem_image.2 ⟨⟨p.2, p.1⟩, mem_sigma.2 ⟨mem_univ _, mem_union.2 ?_⟩, rfl⟩
    by_cases z0 : name.1.2 p.1 = 0
    · exact .inr (mem_inter.2 ⟨hw, by simp [cls, z0]⟩)
    · exact .inl (mem_filter.2 ⟨mem_univ _, z0, j, hj, by simpa [XX] using big⟩)
  have c := (card_le_card sub).trans card_image_le
  rw [card_sigma] at c
  calc ((offAll q ν P e N (name, true)).card : ℝ)
      ≤ ∑ z : V, ((offRow q ν P e N name.1.2 z ∪ (name.1.1 ∩ cls name.1.2 0)).card : ℝ) := by exact_mod_cast c
    _ ≤ ∑ z : V, (K + (name.1.1 ∩ cls name.1.2 0).card) := sum_le_sum fun w _ => by
        have : ((offRow q ν P e N name.1.2 w ∪ (name.1.1 ∩ cls name.1.2 0)).card : ℝ) ≤
          (offRow q ν P e N name.1.2 w).card + (name.1.1 ∩ cls name.1.2 0).card := by
            exact_mod_cast card_union_le _ _
        linarith [row w]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
end

end ChanceTest
