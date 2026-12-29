import LemmaTwoOrder
import Symmetry

/-!
# Section 5, steps 1 to 3 of (L5), for a play

The inputs of `Symmetry.symmetric`: grid times, vertices that aren't typical for a class (`atyp`), vertices that lose
much between two grid times (`lose`), and (L2′) for finitely many sets. `G t v` are the free partners of `v` at moment
`t`, stopped at the end of the play.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {P : ℕ → Pos V} {e : ℕ → V × V} {q N m : ℕ}

/-! ### Monotone in `δ` -/

omit [Fintype V] in
lemma regular_mono {G : V → Finset V} {δ δ' ρ ρ' h : ℝ} {S C : Finset V} (r : Regular G δ ρ h S C) (d : δ ≤ δ')
    (p : ρ ≤ ρ') : Regular G δ' ρ' h S C := fun S' hS C' hC a b =>
  (r S' hS C' hC ((mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)).trans a)
    ((mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)).trans b)).trans (by gcongr)

/-- One cut serves all theorems: take the least `δ`. -/
theorem RegularCut.mono {cut : V → Fin (m + 1)} {G : V → Finset V} {δ δ' ρ ρ' a a' : ℝ}
    (r : RegularCut cut G δ ρ a) (d : δ ≤ δ') (p : ρ ≤ ρ') (ar : a ≤ a') : RegularCut cut G δ' ρ' a' := by
  obtain ⟨Bad, sub, good, area⟩ := r
  exact ⟨Bad, sub, fun x hx hb => regular_mono (good x hx hb) d p, area.trans ar⟩

/-! ### Typical vertices -/

/-- The vertices outside `V_0` whose share in the class `k` is off by more than `δ`, for one graph `G`. -/
noncomputable def atyp (G : V → Finset V) (cut : V → Fin (m + 1)) (δ : ℝ) (k : Fin (m + 1)) : Finset V :=
  univ.filter fun v => cut v ≠ 0 ∧
    δ < |((G v ∩ cls cut k).card : ℝ) / (cls cut k).card - dens G (cls cut (cut v)) (cls cut k)|

omit [Fintype V] in
/-- In a regular pair at most `2 δ |S|` vertices of `S` aren't typical. -/
lemma atyp_pair {G : V → Finset V} {δ h : ℝ} {S C : Finset V} (r : Regular G δ δ h S C) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (ne : C.Nonempty) : ((S.filter fun v => δ < |((G v ∩ C).card : ℝ) / C.card - h|).card : ℝ) ≤ 2 * δ * S.card := by
  have cp : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
  have full : δ * C.card ≤ C.card := by nlinarith
  have sum : ∀ S' : Finset V, (edges G S' C : ℝ) = ∑ v ∈ S', ((G v ∩ C).card : ℝ) / C.card * C.card := fun S' => by
    rw [edges_cast]; exact sum_congr rfl fun v _ => (div_mul_cancel₀ _ cp.ne').symm
  have up : ((S.filter fun v => h + δ < ((G v ∩ C).card : ℝ) / C.card).card : ℝ) ≤ δ * S.card := by
    set S' := S.filter fun v => h + δ < ((G v ∩ C).card : ℝ) / C.card with hS'
    by_contra big
    have big := not_le.1 big
    have sne : S'.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro e0; rw [e0, card_empty, Nat.cast_zero] at big
      have : 0 ≤ δ * S.card := by positivity
      linarith
    have a := (abs_le.1 (r S' (filter_subset _ _) C subset_rfl big.le full)).2
    have b : ∑ v ∈ S', (h + δ) * C.card < ∑ v ∈ S', ((G v ∩ C).card : ℝ) / C.card * C.card :=
      sum_lt_sum_of_nonempty sne fun v hv => mul_lt_mul_of_pos_right (mem_filter.1 hv).2 cp
    rw [← sum, sum_const, nsmul_eq_mul] at b
    linarith
  have down : ((S.filter fun v => ((G v ∩ C).card : ℝ) / C.card < h - δ).card : ℝ) ≤ δ * S.card := by
    set S' := S.filter fun v => ((G v ∩ C).card : ℝ) / C.card < h - δ with hS'
    by_contra big
    have big := not_le.1 big
    have sne : S'.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro e0; rw [e0, card_empty, Nat.cast_zero] at big
      have : 0 ≤ δ * S.card := by positivity
      linarith
    have a := (abs_le.1 (r S' (filter_subset _ _) C subset_rfl big.le full)).1
    have b : ∑ v ∈ S', ((G v ∩ C).card : ℝ) / C.card * C.card < ∑ v ∈ S', (h - δ) * C.card :=
      sum_lt_sum_of_nonempty sne fun v hv => mul_lt_mul_of_pos_right (mem_filter.1 hv).2 cp
    rw [← sum, sum_const, nsmul_eq_mul] at b
    linarith
  have sub : (S.filter fun v => δ < |((G v ∩ C).card : ℝ) / C.card - h|) ⊆
      (S.filter fun v => h + δ < ((G v ∩ C).card : ℝ) / C.card) ∪
        S.filter fun v => ((G v ∩ C).card : ℝ) / C.card < h - δ := fun v hv => by
    obtain ⟨vS, a⟩ := mem_filter.1 hv
    rcases lt_abs.1 a with b | b
    · exact mem_union_left _ (mem_filter.2 ⟨vS, by linarith⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨vS, by linarith⟩)
  have : ((S.filter fun v => δ < |((G v ∩ C).card : ℝ) / C.card - h|).card : ℝ) ≤
      (S.filter fun v => h + δ < ((G v ∩ C).card : ℝ) / C.card).card +
        (S.filter fun v => ((G v ∩ C).card : ℝ) / C.card < h - δ).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith

/-- **Step 3, the weighted count:** `Σ_B |B| |E_B| ≤ 2 δ n² + a`. -/
theorem atyp_sum {cut : V → Fin (m + 1)} {G : V → Finset V} {δ a : ℝ} (reg : RegularCut cut G δ δ a) (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 1) : ∑ k ∈ main m, ((cls cut k).card : ℝ) * (atyp G cut δ k).card ≤
      2 * δ * (Fintype.card V : ℝ) ^ 2 + a := by
  obtain ⟨Bad, sub, good, area⟩ := reg
  -- the exceptions in one class `l`
  set E : Fin (m + 1) → Fin (m + 1) → Finset V := fun l k => (atyp G cut δ k).filter fun v => cut v = l with hE
  have split : ∀ k, ((atyp G cut δ k).card : ℝ) = ∑ l ∈ main m, ((E l k).card : ℝ) := fun k => by
    exact_mod_cast card_eq_sum_card_fiberwise (f := cut) (t := main m) fun v hv => by
      have hv := mem_coe.1 hv
      unfold atyp at hv
      exact mem_erase.2 ⟨(mem_filter.1 hv).2.1, mem_univ _⟩
  have inB : ∀ l k, E l k ⊆ cls cut l := fun l k v hv => by simp [cls, (mem_filter.1 hv).2]
  have one : ∀ p ∈ main m ×ˢ main m, ((cls cut p.2).card : ℝ) * (E p.1 p.2).card ≤
      2 * δ * (((cls cut p.1).card : ℝ) * (cls cut p.2).card) +
        if p ∈ Bad then ((cls cut p.1).card : ℝ) * (cls cut p.2).card else 0 := by
    intro p hp
    have ar : 0 ≤ ((cls cut p.1).card : ℝ) * (cls cut p.2).card := by positivity
    have c1 : ((E p.1 p.2).card : ℝ) ≤ (cls cut p.1).card := by exact_mod_cast card_le_card (inB _ _)
    split_ifs with hb
    · have := mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (cls cut p.2).card : (0 : ℝ) ≤ _)
      have : 0 ≤ 2 * δ * (((cls cut p.1).card : ℝ) * (cls cut p.2).card) := by positivity
      linarith
    · rcases (cls cut p.2).eq_empty_or_nonempty with h0 | ne
      · rw [h0]; simp
      · have b := atyp_pair (good p hp hb) δ0 δ1 ne
        have s : E p.1 p.2 ⊆ (cls cut p.1).filter fun v => δ < |((G v ∩ cls cut p.2).card : ℝ) /
            (cls cut p.2).card - dens G (cls cut p.1) (cls cut p.2)| := fun v hv => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hv
          have h3 := (mem_filter.1 h1).2.2
          rw [h2] at h3
          exact mem_filter.2 ⟨inB _ _ hv, h3⟩
        have c2 : ((E p.1 p.2).card : ℝ) ≤ 2 * δ * (cls cut p.1).card :=
          le_trans (by exact_mod_cast card_le_card s) b
        have := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (cls cut p.2).card : (0 : ℝ) ≤ _)
        linarith
  calc ∑ k ∈ main m, ((cls cut k).card : ℝ) * (atyp G cut δ k).card
      = ∑ p ∈ main m ×ˢ main m, ((cls cut p.2).card : ℝ) * (E p.1 p.2).card := by
        rw [sum_product_right]
        exact sum_congr rfl fun k _ => by rw [split, mul_sum]
    _ ≤ _ := sum_le_sum one
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 sub]
        have := mul_le_mul_of_nonneg_left (area_all cut) (by positivity : 0 ≤ 2 * δ)
        linarith

/-! ### (L2′) -/

omit [Fintype V] in
/-- **(L2′)** for a finite family of sets: all but few `w` have at most `d |X| + c` neighbours in each `X`. -/
theorem crowded {G : V → Finset V} {d x c : ℝ} (sp : Sparse G d x) (d0 : 0 ≤ d) (x0 : 0 ≤ x) (W : Finset V)
    (Xs : Finset (Finset V)) :
    ((W.filter fun w => ∃ X ∈ Xs, d * X.card + c < ((G w ∩ X).card : ℝ)).card : ℝ) * c ≤ Xs.card * (d * x) := by
  have dx : 0 ≤ d * x := mul_nonneg d0 x0
  rcases le_total c 0 with neg | pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).trans (by positivity)
  have one : ∀ X ∈ Xs, ((W.filter fun w => d * X.card + c < ((G w ∩ X).card : ℝ)).card : ℝ) * c ≤ d * x := by
    intro X _
    set S := W.filter fun w => d * X.card + c < ((G w ∩ X).card : ℝ) with hS
    have a := sp S X
    rw [edges_cast] at a
    have b : ∑ w ∈ S, (d * X.card + c) ≤ ∑ w ∈ S, ((G w ∩ X).card : ℝ) :=
      sum_le_sum fun w hw => (mem_filter.1 hw).2.le
    rw [sum_const, nsmul_eq_mul] at b
    linarith
  have sub : (W.filter fun w => ∃ X ∈ Xs, d * X.card + c < ((G w ∩ X).card : ℝ)) ⊆
      Xs.biUnion fun X => W.filter fun w => d * X.card + c < ((G w ∩ X).card : ℝ) := fun w hw => by
    obtain ⟨hW, X, hX, lt⟩ := mem_filter.1 hw
    exact mem_biUnion.2 ⟨X, hX, mem_filter.2 ⟨hW, lt⟩⟩
  have cd : ((W.filter fun w => ∃ X ∈ Xs, d * X.card + c < ((G w ∩ X).card : ℝ)).card : ℝ) ≤
      ∑ X ∈ Xs, ((W.filter fun w => d * X.card + c < ((G w ∩ X).card : ℝ)).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right cd pos).trans ?_
  rw [sum_mul]
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul]

/-! ### The free pairs along the play -/

/-- The free partners of `v` at moment `t`, stopped at the end of the play. -/
noncomputable def G (P : ℕ → Pos V) (e : ℕ → V × V) (N t : ℕ) (v : V) : Finset V := fr (mom P e (min t (2 * N))) v

lemma G_anti (pl : Plays q N P e) (v : V) (s t : ℕ) (st : s ≤ t) : G P e N t v ⊆ G P e N s v :=
  fr_mono (mom_anti pl (by omega) (by omega)) v

omit [Fintype V] in
lemma mom_even (t : ℕ) : mom P e (2 * t) = (P t).free := by
  unfold mom; rw [ite_eq_left (by omega)]; congr 2; omega

lemma G_even (t : ℕ) (v : V) : G P e N (2 * t) v = fr (P (min t N)).free v := by
  unfold G; rw [show min (2 * t) (2 * N) = 2 * min t N by omega, mom_even]

/-- `g` turns close at most `g (q + 1)` pairs. -/
lemma lost_turns (pl : Plays q N P e) (a g : ℕ) :
    (lost (P (min a N)).free (P (min (a + g) N)).free).card ≤ g * (q + 1) := by
  induction g with
  | zero => rw [add_zero, lost_self]; omega
  | succ g ih =>
    have step : (lost (P (min (a + g) N)).free (P (min (a + (g + 1)) N)).free).card ≤ q + 1 := by
      by_cases lt : a + g < N
      · rw [min_eq_left lt.le, min_eq_left (by omega : a + (g + 1) ≤ N)]
        have := lost_trans (P (a + g)).free (mid P e (a + g)) (P (a + g + 1)).free
        have a1 := lost_edge (P := P) (e := e) (a + g)
        have a2 := lost_answer pl lt
        rw [← add_assoc]; omega
      · rw [min_eq_right (by omega : N ≤ a + g), min_eq_right (by omega : N ≤ a + (g + 1)), lost_self]; omega
    have := lost_trans (P (min a N)).free (P (min (a + g) N)).free (P (min (a + (g + 1)) N)).free
    rw [add_mul, one_mul]; omega

/-- Each closed pair is lost at two vertices. -/
lemma lost_sum {F F' : SimpleGraph V} : ∑ v, (fr F v \ fr F' v).card ≤ 2 * (lost F F').card := by
  have h := (F \ F').sum_degrees_eq_twice_card_edges
  have a : ∀ v, (F \ F').degree v = (fr F v \ fr F' v).card := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [fr]
  have b : (F \ F').edgeFinset = lost F F' := by
    ext f; simp [lost]
  rw [← b, ← sum_congr rfl fun v _ => a v]
  convert h.le

/-- `A_ρ`: the vertices that lose more than `r` free partners in the `g` turns from turn `a` on. -/
noncomputable def lose (P : ℕ → Pos V) (e : ℕ → V × V) (N g : ℕ) (r : ℝ) (a : ℕ) : Finset V :=
  univ.filter fun v => r < ((G P e N (2 * a) v \ G P e N (2 * (a + g)) v).card : ℝ)

/-- **Step 2:** `|A_ρ| r ≤ 2 g (q + 1)`. -/
theorem lose_card (pl : Plays q N P e) (g a : ℕ) (r : ℝ) :
    ((lose P e N g r a).card : ℝ) * r ≤ 2 * (g * (q + 1)) := by
  have s := (lost_sum (F := (P (min a N)).free) (F' := (P (min (a + g) N)).free)).trans
    (Nat.mul_le_mul_left 2 (lost_turns pl a g))
  have b : ∑ v ∈ lose P e N g r a, r ≤ ∑ v ∈ lose P e N g r a,
      ((G P e N (2 * a) v \ G P e N (2 * (a + g)) v).card : ℝ) := sum_le_sum fun v hv => (mem_filter.1 hv).2.le
  have c : ∑ v ∈ lose P e N g r a, ((G P e N (2 * a) v \ G P e N (2 * (a + g)) v).card : ℝ) ≤
      ∑ v, ((G P e N (2 * a) v \ G P e N (2 * (a + g)) v).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  rw [sum_const, nsmul_eq_mul] at b
  refine (b.trans c).trans ?_
  simp only [G_even]
  exact_mod_cast s

lemma dens_symm (F : SimpleGraph V) (A B : Finset V) : dens (fr F) A B = dens (fr F) B A := by
  have h : ∀ A B : Finset V, edges (fr F) A B = ∑ a ∈ A, ∑ b ∈ B, if F.Adj a b then 1 else 0 := fun A B => by
    unfold edges
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]; congr 1; ext b; simp [fr, and_comm]
  unfold dens
  rw [h A B, h B A, sum_comm, mul_comm (A.card : ℝ)]
  simp only [F.adj_comm]

/-! ### The leaves of one `w` -/

/-- `w`'s leaves `z i`, joined in the turns `t i`, all in classes `k ≥ 1`. -/
structure Leaves (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (cut : V → Fin (m + 1)) (w : V) {l : ℕ} (z : Fin l → V)
    (t : Fin l → ℕ) : Prop where
  order : StrictMono t
  before : ∀ i, t i < N
  join : ∀ i, pair e (t i) = s(w, z i)
  inside : ∀ i, cut (z i) ≠ 0

/-- `o_v(V_k)` just before turn `t`: the share of the class that is free to `v`. -/
noncomputable def opn (P : ℕ → Pos V) (cut : V → Fin (m + 1)) (t : ℕ) (v : V) (k : Fin (m + 1)) : ℝ :=
  ((fr (P t).free v ∩ cls cut k).card : ℝ) / (cls cut k).card

lemma Leaves.inj (pl : Plays q N P e) {cut : V → Fin (m + 1)} {w : V} {l : ℕ} {z : Fin l → V} {t : Fin l → ℕ}
    (L : Leaves P e N cut w z t) : Function.Injective z := by
  have key : ∀ i j, i < j → z i ≠ z j := fun i j ij eq => by
    have lt := L.order ij
    have f := (pl _ (L.before j)).free_uv
    have a := (mom_anti pl (by omega : 2 * (t i + 1) ≤ 2 * t j) (by have := L.before j; omega))
    rw [mom_even, mom_even] at a
    have g := (after_le pl (L.before i)) (a f)
    rw [← SimpleGraph.mem_edgeSet, mem_mid] at g
    exact g.2 (by change pair e (t j) = _; rw [L.join, L.join, eq])
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd eq (key i j h)
  · exact h
  · exact absurd eq.symm (key j i h)

/-- Leaves in a set are neighbours in it. -/
lemma Leaves.count (pl : Plays q N P e) {cut : V → Fin (m + 1)} {w : V} {l : ℕ} {z : Fin l → V} {t : Fin l → ℕ}
    (L : Leaves P e N cut w z t) (X : Finset V) :
    (univ.filter fun i => z i ∈ X).card ≤ (nbrs (hist e N) w ∩ X).card := by
  refine card_le_card_of_injOn z (fun i hi => ?_) (L.inj pl).injOn
  have mem : ∀ n, ∀ s < n, e s ∈ hist e n := fun n => by
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact List.mem_cons_of_mem _ (ih s h)
      · exact List.mem_cons_self
  have hX : z i ∈ X := by simpa using hi
  refine mem_coe.2 (mem_inter.2 ⟨mem_nbrs.2 ?_, hX⟩)
  have j := L.join i
  have h := mem N (t i) (L.before i)
  unfold pair at j
  rcases Sym2.eq_iff.1 j with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl (by rw [← a, ← b]; exact h)
  · exact .inr (by rw [← a, ← b]; exact h)

/-- The sets for which (L2′) is used. -/
noncomputable def sets (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (cut : V → Fin (m + 1)) (δ r : ℝ) (g R : ℕ) :
    Finset (Finset V) :=
  insert univ ((main m).image (cls cut)) ∪
    ((range (R + 1) ×ˢ main m).image (fun p => atyp (G P e N (2 * (p.1 * g))) cut δ p.2) ∪
      (range (R + 1)).image fun ρ => lose P e N g r (ρ * g))

lemma sets_card (cut : V → Fin (m + 1)) (δ r : ℝ) (g R : ℕ) :
    (sets P e N cut δ r g R).card ≤ (R + 2) * (m + 1) := by
  have c : (main m).card = m := by simp [main]
  have a1 : (insert univ ((main m).image (cls cut))).card ≤ m + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans c.le))
  have a2 : ((range (R + 1) ×ˢ main m).image fun p => atyp (G P e N (2 * (p.1 * g))) cut δ p.2).card ≤
      (R + 1) * m := card_image_le.trans (by rw [card_product, card_range, c])
  have a3 : ((range (R + 1)).image fun ρ => lose P e N g r (ρ * g)).card ≤ R + 1 :=
    card_image_le.trans (card_range _).le
  have := (card_union_le (insert univ ((main m).image (cls cut)))
    ((range (R + 1) ×ˢ main m).image (fun p => atyp (G P e N (2 * (p.1 * g))) cut δ p.2) ∪
      (range (R + 1)).image fun ρ => lose P e N g r (ρ * g))).trans
    (add_le_add a1 ((card_union_le _ _).trans (add_le_add a2 a3)))
  unfold sets
  nlinarith

/-- **(L5), steps 1 to 3, for one `w`,** explicit. `w` isn't crowded in any of `sets`. The free graphs at the grid
times `ρ g`, `ρ ≤ R`, are regular for the cut. `K` bounds the sets `A_ρ`. -/
theorem leaf_pairs (pl : Plays q N P e) {cut : V → Fin (m + 1)} {δ a d c r K : ℝ} {g R : ℕ} (g1 : 1 ≤ g)
    (long : N ≤ R * g)
    (reg : ∀ ρ ≤ R, RegularCut cut (fr (P (min (ρ * g) N)).free) δ δ a) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (d0 : 0 ≤ d)
    (c0 : 0 ≤ c) (r0 : 0 ≤ r) (K0 : 0 ≤ K) (hK : ∀ ρ, ((lose P e N g r (ρ * g)).card : ℝ) ≤ K) {w : V}
    (fine : ∀ X ∈ sets P e N cut δ r g R, ((nbrs (hist e N) w ∩ X).card : ℝ) ≤ d * X.card + c)
    {l : ℕ} {z : Fin l → V} {t : Fin l → ℕ} (L : Leaves P e N cut w z t) :
    ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
        max 0 (opn P cut (t i) (z i) (cut (z j)) - opn P cut (t j) (z j) (cut (z i))) ≤
      2 * δ * (d * Fintype.card V + c) ^ 2 + (d * Fintype.card V + c) * (d * r + m * c) +
        (d * Fintype.card V + c) * (d * K + c) +
        2 * ((R + 1) * (d ^ 2 * (2 * δ * (Fintype.card V : ℝ) ^ 2 + a) + d * c * ((m + 1) * Fintype.card V) +
          m * c ^ 2)) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  -- (L2′) for the leaves
  have cnt : ∀ X ∈ sets P e N cut δ r g R, ((univ.filter fun i => z i ∈ X).card : ℝ) ≤ d * X.card + c := fun X hX =>
    le_trans (by exact_mod_cast L.count pl X) (fine X hX)
  have cntB : ∀ k ∈ main m, ((univ.filter fun i => z i ∈ cls cut k).card : ℝ) ≤ d * (cls cut k).card + c :=
    fun k hk => cnt _ (mem_union_left _ (mem_insert_of_mem (mem_image_of_mem _ hk)))
  have cntE : ∀ ρ ≤ R, ∀ k ∈ main m, ((univ.filter fun i => z i ∈ atyp (G P e N (2 * (ρ * g))) cut δ k).card : ℝ) ≤
      d * (atyp (G P e N (2 * (ρ * g))) cut δ k).card + c := fun ρ hρ k hk =>
    cnt _ (mem_union_right _ (mem_union_left _ (mem_image.2
      ⟨(ρ, k), mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hρ), hk⟩, rfl⟩)))
  have cntL : ∀ ρ ≤ R, ((univ.filter fun i => z i ∈ lose P e N g r (ρ * g)).card : ℝ) ≤ d * K + c := fun ρ hρ => by
    have x := cnt (lose P e N g r (ρ * g)) (mem_union_right _ (mem_union_right _ (mem_image.2
      ⟨ρ, mem_range.2 (Nat.lt_succ_of_le hρ), rfl⟩)))
    have y := mul_le_mul_of_nonneg_left (hK ρ) d0
    linarith
  have ll : (l : ℝ) ≤ d * n + c := by
    have := cnt univ (mem_union_left _ (mem_insert_self _ _))
    simpa [card_univ] using this
  -- the data of `Symmetry.symmetric`
  let J := {k : Fin (m + 1) // k ≠ 0}
  let B : J → Finset V := fun k => cls cut k.1
  let T : Fin (R + 1) → ℕ := fun ρ => 2 * (ρ.1 * g)
  let Bad : Fin (R + 1) → J → Finset V := fun ρ k => atyp (G P e N (T ρ)) cut δ k.1
  let h : Fin (R + 1) → J → J → ℝ := fun ρ k k' => dens (G P e N (T ρ)) (cls cut k.1) (cls cut k'.1)
  have mk : ∀ k : J, k.1 ∈ main m := fun k => mem_erase.2 ⟨k.2, mem_univ _⟩
  have grid : Symmetry.Grid (G P e N) B T h Bad δ := by
    refine ⟨fun ρ k k' => dens_symm _ _ _, fun ρ k k' v hv hb => ?_⟩
    have cv : cut v = k'.1 := by simpa [B, cls] using hv
    by_contra far
    refine hb (mem_filter.2 ⟨mem_univ _, by rw [cv]; exact k'.2, ?_⟩)
    rw [cv]; exact not_le.1 far
  have tg : ∀ j, t j / g < R := fun j => (Nat.div_lt_iff_lt_mul (by omega)).2 ((L.before j).trans_le long)
  let prev : Fin l → Fin (R + 1) := fun j => ⟨t j / g, by have := tg j; omega⟩
  let next : Fin l → Fin (R + 1) := fun j => ⟨t j / g + 1, by have := tg j; omega⟩
  have dm : ∀ j, t j / g * g ≤ t j := fun j => Nat.div_mul_le_self _ _
  have dm' : ∀ j, t j < (t j / g + 1) * g := fun j => by
    have := Nat.lt_div_mul_add (a := t j) (b := g) (by omega); rw [add_mul, one_mul]; exact this
  let cl : Fin l → J := fun i => ⟨cut (z i), L.inside i⟩
  have clk : ∀ k : J, ((univ.filter fun i => cl i = k).card : ℝ) ≤ d * (cls cut k.1).card + c := fun k => by
    refine le_trans ?_ (cntB k.1 (mk k))
    exact_mod_cast card_le_card fun i hi => by
      have : cl i = k := (mem_filter.1 hi).2
      simp [cls, ← this, cl]
  -- losses between a grid time and the join
  have small : ∀ j, z j ∉ lose P e N g r ((prev j).1 * g) →
      ∑ i, Symmetry.loss (G P e N) B (T (prev j)) (2 * t j) (z j) (cl i) ≤ d * r + m * c := by
    intro j hj
    set Δ := G P e N (T (prev j)) (z j) \ G P e N (2 * t j) (z j) with hΔ
    have cΔ : (Δ.card : ℝ) ≤ r := by
      have s : Δ ⊆ G P e N (2 * ((prev j).1 * g)) (z j) \ G P e N (2 * ((prev j).1 * g + g)) (z j) :=
        sdiff_subset_sdiff subset_rfl (G_anti pl _ _ _ (by
          have := dm' j; simp only [prev]; rw [add_mul, one_mul] at this; omega))
      have x : ¬ r < _ := fun lt => hj (mem_filter.2 ⟨mem_univ _, lt⟩)
      exact le_trans (by exact_mod_cast card_le_card s) (not_lt.1 x)
    have e1 : ∑ i, Symmetry.loss (G P e N) B (T (prev j)) (2 * t j) (z j) (cl i) =
        ∑ k : J, ((univ.filter fun i => cl i = k).card : ℝ) * ((Δ ∩ cls cut k.1).card / (cls cut k.1).card) := by
      rw [← sum_fiberwise_of_maps_to (g := cl) (t := univ) fun _ _ => mem_univ _]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
      rfl
    have e2 : ∀ k : J, ((univ.filter fun i => cl i = k).card : ℝ) *
        ((Δ ∩ cls cut k.1).card / (cls cut k.1).card) ≤ d * (Δ ∩ cls cut k.1).card + c := fun k => by
      have r1 : ((Δ ∩ cls cut k.1).card : ℝ) / (cls cut k.1).card ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_right) (Nat.cast_nonneg _)
      have r2 : (0 : ℝ) ≤ (Δ ∩ cls cut k.1).card / (cls cut k.1).card := by positivity
      refine (mul_le_mul_of_nonneg_right (clk k) r2).trans ?_
      have r3 : ((cls cut k.1).card : ℝ) * ((Δ ∩ cls cut k.1).card / (cls cut k.1).card) ≤
          (Δ ∩ cls cut k.1).card := by
        rcases (cls cut k.1).eq_empty_or_nonempty with h0 | ne
        · rw [h0]; simp
        · have : ((cls cut k.1).card : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
          rw [mul_div_cancel₀ _ this]
      have := mul_le_mul_of_nonneg_left r3 d0
      have := mul_le_mul_of_nonneg_left r1 c0
      linarith
    rw [e1]
    refine (sum_le_sum fun k _ => e2 k).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have s1 : ∑ k : J, ((Δ ∩ cls cut k.1).card : ℝ) = ∑ k ∈ main m, ((Δ ∩ cls cut k).card : ℝ) :=
      (sum_subtype (main m) (fun k => by simp [main]) fun k => ((Δ ∩ cls cut k).card : ℝ)).symm
    have s2 : ((univ : Finset J).card : ℝ) = m := by
      rw [card_univ, Fintype.card_subtype_compl]; simp
    rw [s1, s2]
    have := mul_le_mul_of_nonneg_left ((parts cut Δ (main m)).trans cΔ) d0
    linarith
  have key := Symmetry.symmetric grid (fun v s t => G_anti pl v s t) δ0 z cl (fun j => 2 * t j)
    (fun i => by simp [B, cl, cls]) (fun i j ji => Nat.mul_le_mul_left 2 (L.order.monotone ji)) prev next
    (fun j => Nat.mul_le_mul_left 2 (dm j)) (fun j => Nat.mul_le_mul_left 2 (dm' j).le)
    (fun i j ji lt => by
      have lt' : t i < (t j / g + 1) * g := by simp only [T, next] at lt; omega
      have a1 : t i / g < t j / g + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 lt'
      have a2 : t j / g ≤ t i / g := Nat.div_le_div_right (L.order.monotone ji)
      exact Fin.ext (by simp only [prev]; omega))
    (fun ρ k => d * (Bad ρ k).card + c) (fun ρ k => cntE ρ.1 (Nat.lt_succ_iff.1 ρ.2) k.1 (mk k))
    (fun ρ => lose P e N g r (ρ.1 * g)) (fun ρ => cntL ρ.1 (Nat.lt_succ_iff.1 ρ.2)) small (by positivity)
  have same : ∀ i j, Symmetry.share (G P e N) B (2 * t i) (z i) (cl j) = opn P cut (t i) (z i) (cut (z j)) :=
    fun i j => by
      unfold Symmetry.share opn
      rw [G_even, min_eq_left (L.before i).le]
  simp only [same] at key
  refine key.trans ?_
  -- the exceptions
  have exc1 : ∀ ρ : Fin (R + 1), ∑ k : J, ((univ.filter fun i => cl i = k).card : ℝ) * (d * (Bad ρ k).card + c) ≤
      d ^ 2 * (2 * δ * n ^ 2 + a) + d * c * ((m + 1) * n) + m * c ^ 2 := by
    intro ρ
    have b1 : ∑ k : J, ((univ.filter fun i => cl i = k).card : ℝ) * (d * (Bad ρ k).card + c) ≤
        ∑ k : J, (d * (cls cut k.1).card + c) * (d * (atyp (G P e N (T ρ)) cut δ k.1).card + c) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (clk k) (by positivity)
    have b2 : ∑ k : J, (d * (cls cut k.1).card + c) * (d * (atyp (G P e N (T ρ)) cut δ k.1).card + c) =
        ∑ k ∈ main m, (d * (cls cut k).card + c) * (d * (atyp (G P e N (T ρ)) cut δ k).card + c) :=
      (sum_subtype (main m) (fun k => by simp [main]) fun k =>
        (d * ((cls cut k).card : ℝ) + c) * (d * ((atyp (G P e N (T ρ)) cut δ k).card : ℝ) + c)).symm
    have b3 : ∑ k ∈ main m, (d * ((cls cut k).card : ℝ) + c) * (d * ((atyp (G P e N (T ρ)) cut δ k).card : ℝ) + c) =
        d ^ 2 * ∑ k ∈ main m, ((cls cut k).card : ℝ) * (atyp (G P e N (T ρ)) cut δ k).card +
          d * c * (∑ k ∈ main m, ((cls cut k).card : ℝ) +
            ∑ k ∈ main m, ((atyp (G P e N (T ρ)) cut δ k).card : ℝ)) + m * c ^ 2 := by
      have cm : ((main m).card : ℝ) = m := by simp [main]
      rw [← cm, ← nsmul_eq_mul, ← sum_const, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have rg : RegularCut cut (G P e N (T ρ)) δ δ a := by
      have := reg ρ.1 (Nat.lt_succ_iff.1 ρ.2)
      have e0 : G P e N (T ρ) = fr (P (min (ρ.1 * g) N)).free := funext fun v => G_even _ v
      rwa [e0]
    have b4 := mul_le_mul_of_nonneg_left (atyp_sum rg δ0 δ1) (by positivity : 0 ≤ d ^ 2)
    have b5 : ∑ k ∈ main m, ((cls cut k).card : ℝ) ≤ n := by
      have := parts cut univ (main m); simpa [card_univ] using this
    have b6 : ∑ k ∈ main m, ((atyp (G P e N (T ρ)) cut δ k).card : ℝ) ≤ m * n := by
      refine (sum_le_sum fun k _ => (Nat.cast_le.2 (card_le_univ _) :
        ((atyp (G P e N (T ρ)) cut δ k).card : ℝ) ≤ n)).trans ?_
      rw [sum_const, nsmul_eq_mul, show ((main m).card : ℝ) = m by simp [main]]
    have b7 := mul_le_mul_of_nonneg_left (add_le_add b5 b6) (by positivity : 0 ≤ d * c)
    rw [b2, b3] at b1
    linarith
  have exc2 := sum_le_sum fun (ρ : Fin (R + 1)) (_ : ρ ∈ univ) => exc1 ρ
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at exc2
  push_cast at exc2
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have p1 : 2 * δ * (l : ℝ) ^ 2 ≤ 2 * δ * (d * n + c) ^ 2 := by gcongr
  have p2 := mul_le_mul_of_nonneg_right ll (by positivity : 0 ≤ d * r + m * c)
  have p3 := mul_le_mul_of_nonneg_right ll (by positivity : 0 ≤ d * K + c)
  exact add_le_add (add_le_add (add_le_add p1 p2) p3) (mul_le_mul_of_nonneg_left (by convert exc2) zero_le_two)

end ChanceTest
