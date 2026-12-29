import AssemblyDefs
import TheoremM

/-!
# Contradiction: (L1) to (L6) for one `w` contradict Theorem M
-/

namespace Assembly

open Finset

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] {P : Leaves ι κ} {a τ : ℝ} {E : Errors}

namespace Facts

lemma w0 (h : Facts P a E) : 0 ≤ 1 / P.q := one_div_nonneg.2 h.q_pos.le

lemma mass (h : Facts P a E) : ∑ _i : ι, 1 / P.q ≤ 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_one h.q_pos).2 h.card_le

lemma n_nonneg (h : Facts P a E) (i : ι) (k : κ) : 0 ≤ P.n i k := by
  unfold Leaves.n; split_ifs; exacts [le_rfl, h.new_nonneg i k]

lemma n_le (h : Facts P a E) (i : ι) (k : κ) : P.n i k ≤ P.new i k := by
  unfold Leaves.n; split_ifs; exacts [h.new_nonneg i k, le_rfl]

lemma c_le (h : Facts P a E) (i : ι) : P.c i ≤ P.c' i := by
  rw [h.claims i]
  unfold Leaves.c' Leaves.x'
  have h1 := min_le_left (P.x i) (∑ j with j < i, 1 / P.q * P.e i j)
  have h2 := sum_le_sum fun k (_ : k ∈ univ) => h.n_le i k
  have h3 := h.rest_nonneg i
  linarith

lemma new_le_one (h : Facts P a E) (i : ι) : ∑ k, P.new i k ≤ 1 := by
  have := h.claims i; have := h.c_nonneg i; have := h.x_nonneg i; have := h.rest_nonneg i
  linarith

/-- What one leaf costs. -/
lemma cost (h : Facts P a E) (i : ι) : P.c' i - P.c i ≤
    max (P.x i - ∑ j with j < i, 1 / P.q * P.e i j) 0 + P.rest i + if P.bad i then 1 else 0 := by
  rw [h.claims i]
  unfold Leaves.c' Leaves.x' Leaves.n
  have h1 := h.new_le_one i
  have h2 : P.x i - min (P.x i) (∑ j with j < i, 1 / P.q * P.e i j) ≤
      max (P.x i - ∑ j with j < i, 1 / P.q * P.e i j) 0 := by
    rcases min_cases (P.x i) (∑ j with j < i, 1 / P.q * P.e i j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [sub_self]; exact le_max_right _ _
    · exact le_max_left _ _
  split_ifs
  · rw [sum_const_zero]; linarith
  · linarith

/-- `∫(c' - c)` is small. -/
lemma cost_sum (h : Facts P a E) : ∑ i, 1 / P.q * (P.c' i - P.c i) ≤ E.sym + E.rest + E.bad := by
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (h.cost i) h.w0
  have h2 := h.sym; have h3 := h.rest_le; have h4 := h.bad_le
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero] at h1
  linarith

/-- A row with `c'` in place of `c` and without the factor `1 - η`; `g i ≤ 1` are the shares. -/
lemma lift (h : Facts P a E) (η0 : 0 ≤ E.η) {g : ι → ℝ} (g1 : ∀ i, g i ≤ 1) :
    ∑ i, 1 / P.q * (g i * P.c' i) ≤
      (1 - E.η) * ∑ i, 1 / P.q * (g i * P.c i) + E.η + (E.sym + E.rest + E.bad) := by
  have w0 := h.w0
  have h1 : ∑ i, 1 / P.q * (g i * (P.c' i - P.c i)) ≤ ∑ i, 1 / P.q * (P.c' i - P.c i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sub_nonneg.2 (h.c_le i)) (g1 i)) w0
  have c1 : ∀ i, P.c i ≤ 1 := fun i => by
    have := h.claims i; have := h.x_nonneg i; have := h.rest_nonneg i
    have := sum_nonneg fun k (_ : k ∈ univ) => h.new_nonneg i k
    linarith
  have h2 : ∑ i, 1 / P.q * (g i * P.c i) ≤ 1 := by
    refine (sum_le_sum fun i _ => ?_).trans h.mass
    exact mul_le_of_le_one_right w0 ((mul_le_of_le_one_left (h.c_nonneg i) (g1 i)).trans (c1 i))
  have h3 := mul_le_mul_of_nonneg_left h2 η0
  have h4 := h.cost_sum
  simp only [mul_sub, sum_sub_distrib] at h1 h4
  linarith

/-- **Section 6, field by field.** -/
theorem limits (h : Facts P a E) (s : Small P E τ) (τ0 : 0 ≤ τ) : P.play.Limits a τ := by
  have w0 := h.w0
  have hs : ∀ i (b : κ → Bool), ∑ k, (if b k then P.n i k else 0) ≤ ∑ k, if b k then P.new i k else 0 :=
    fun i b => sum_le_sum fun k _ => by split_ifs; exacts [h.n_le i k, le_rfl]
  have hs' : ∀ i (b : κ → Bool), ∑ k, (if b k then 0 else P.n i k) ≤ ∑ k, if b k then 0 else P.new i k :=
    fun i b => sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, h.n_le i k]
  have NP : ∀ i, P.play.N i + P.play.p i = ∑ k, P.n i k := fun i => by
    unfold TheoremM.Play.N TheoremM.Play.p
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    change (if P.inC k then P.n i k else 0) + (if P.inC k then 0 else P.n i k) = _
    split_ifs <;> simp
  have gi : ∀ (r : ι → ℝ) i, (if P.inner i then r i else 0) = (if P.inner i then 1 else 0) * r i := fun r i => by
    split_ifs <;> simp
  have go : ∀ (r : ι → ℝ) i, (if P.inner i then 0 else r i) = (if P.inner i then 0 else 1) * r i := fun r i => by
    split_ifs <;> simp
  refine
    { w_nonneg := fun _ => w0
      D_le_one := h.mass
      S_nonneg := h.S_nonneg
      S_le_one := h.S_le_one
      inner_ge := (sub_le_sub_left s.stop _).trans h.inner_ge
      e_symm := h.e_symm
      e_nonneg := h.e_nonneg
      e_le_one := h.e_le_one
      c_nonneg := fun i => (h.c_nonneg i).trans (h.c_le i)
      c_ge := fun i => ?_
      x_le := fun i => (min_le_right _ _).trans (le_add_of_nonneg_right τ0)
      row_F := ?_
      row_C := ?_
      s_nonneg := h.s_nonneg
      leaf_F := fun j => ?_
      leaf_C := fun j => ?_
      leaf_sum := fun j => (h.free_le j).trans (add_le_add_right s.free _)
      V_pos := h.V_pos
      V_C := h.V_C.trans (le_add_of_nonneg_right τ0)
      V_F := h.V_F.trans (le_add_of_nonneg_right τ0)
      n_nonneg := h.n_nonneg
      f_nonneg := h.f_nonneg
      degree := h.degree
      u_nonneg := h.u_nonneg
      u_le := fun i k => (h.u_le i k).trans ?_
      chance := fun i => ?_
      mesh := fun i k => ?_ }
  · have := NP i
    change 1 - P.x' i - P.play.N i - P.play.p i - τ ≤ 1 - P.x' i - ∑ k, P.n i k
    linarith
  · have h1 := h.lift s.η_nonneg (g := fun i => if P.inner i then 1 else 0)
      (fun i => by split_ifs <;> norm_num)
    have h2 := h.row_F
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hs' i P.inC) w0
    have h4 := s.row
    simp only [gi P.c] at h2
    change ∑ i, 1 / P.q * ((if P.inner i then P.c' i else 0) + ∑ k, if P.inC k then 0 else P.n i k) ≤ _
    simp only [mul_add, sum_add_distrib, gi P.c']
    change _ ≤ (P.S ^ 2 - a) / 2 + τ
    linarith
  · have h1 := h.lift s.η_nonneg (g := fun i => if P.inner i then 0 else 1)
      (fun i => by split_ifs <;> norm_num)
    have h2 := h.row_C
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hs i P.inC) w0
    have h4 := s.row
    simp only [go P.c] at h2
    change ∑ i, 1 / P.q * ((if P.inner i then 0 else P.c' i) + ∑ k, if P.inC k then P.n i k else 0) ≤ _
    simp only [mul_add, sum_add_distrib, go P.c']
    change _ ≤ (1 - P.S ^ 2) / 2 + τ
    linarith
  · have h1 := h.lift s.η_nonneg (g := fun i => if P.inner i then P.e i j else 0)
      (fun i => by split_ifs; exacts [h.e_le_one i j, zero_le_one])
    have h2 := h.leaf_F j
    have h4 := s.leaf
    simp only [ite_mul, zero_mul] at h1
    change ∑ i, 1 / P.q * (if P.inner i then P.e i j * P.c' i else 0) ≤ P.OF j + τ
    linarith
  · have h1 := h.lift s.η_nonneg (g := fun i => if P.inner i then 0 else P.e i j)
      (fun i => by split_ifs; exacts [zero_le_one, h.e_le_one i j])
    have h2 := h.leaf_C j
    have h4 := s.leaf
    simp only [ite_mul, zero_mul] at h1
    change ∑ i, 1 / P.q * (if P.inner i then 0 else P.e i j * P.c' i) ≤ P.OC j + τ
    linarith
  · exact sub_le_sub_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.n_le j k) w0) _
  · change ∑ k, max (P.n i k - P.f i k * P.u i k) 0 ≤ τ
    unfold Leaves.n
    cases hb : P.bad i
    · exact (h.chance i hb).trans s.chance
    · refine (sum_nonpos fun k _ => ?_).trans τ0
      have := mul_nonneg (h.f_nonneg i k) (h.u_nonneg i k)
      simpa using this
  · have h1 : P.n i k ≤ 1 := (h.n_le i k).trans
      ((single_le_sum (fun k _ => h.new_nonneg i k) (mem_univ k)).trans (h.new_le_one i))
    exact (mul_le_of_le_one_right w0 h1).trans (s.mesh k)

/-- **No `w` has all of (L1) to (L6) with small errors.** -/
theorem false (h : Facts P a E) (a0 : 0 < a) (a1 : a ≤ 1) (τ0 : 0 ≤ τ) (hτ : 200 * τ ≤ a) (s : Small P E τ) :
    False := TheoremM.no_play P.play a0 a1 τ0 hτ (h.limits s τ0)

end Facts

end Assembly
