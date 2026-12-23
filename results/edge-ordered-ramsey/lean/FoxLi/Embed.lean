import FoxLi.Average2

set_option linter.unusedSectionVars false

/-! The embedding: place the vertices one at a time, keeping the invariant. -/

namespace FoxLi
open Finset Classical

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Arena
variable {n : ℕ} {A : Arena V ι n} {j : ℕ} {s : St V ι n} {x : Fin n} {i0 : ι}

/-- The later neighbours that need a kernel. -/
def needs (A : Arena V ι n) (j : ℕ) (s : St V ι n) (x : Fin n) (i0 : ι) (y : Fin n) : Prop :=
  A.E x y ∧ A.n1 j s y i0 + 1 < A.a i0 ∧ A.live j s y i0

lemma eps_nonneg (A : Arena V ι n) (i : ι) : 0 ≤ A.ε := by
  have r := A.room i
  have K0 := A.Km1
  have g1 := A.gq_one i
  have l : 0 < A.Km * (A.q i ^ A.a i * A.J i ^ A.t i * 2) ^ 2 := by positivity
  by_contra hneg
  have : A.ε * A.W i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (A.hW i)
  linarith

lemma sum_union_le {β : Type*} [Fintype β] (T : β → Finset V) {f : V → ℝ} (f0 : ∀ u, 0 ≤ f u) :
    ∑ u ∈ univ.biUnion T, f u ≤ ∑ b, ∑ u ∈ T b, f u := by
  have : ∀ B : Finset β, ∑ u ∈ B.biUnion T, f u ≤ ∑ b ∈ B, ∑ u ∈ T b, f u := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert b B hb ih =>
      rw [biUnion_insert, sum_insert hb]
      have := sum_union_inter (s₁ := T b) (s₂ := B.biUnion T) (f := f)
      have := sum_nonneg (s := T b ∩ B.biUnion T) fun u _ => f0 u
      linarith
  exact this univ

lemma D_small (h : A.Inv j s) (hj : j < n) (hx : x.val = j) {y : Fin n} (hE : A.E x y) (i : ι) :
    D (fun u v => 1 - A.w x y i u v) (s.μ x i) (s.μ y i) ≤ A.ε := by
  have hxy := A.E_lt x y hE
  rw [Fin.lt_def] at hxy
  have K1 := A.Km1
  have K0 : 0 < A.Km := by linarith
  set g := A.q i ^ A.a i * A.J i ^ A.t i * 2
  have g1 : 1 ≤ g := A.gq_one i
  set D0 := D (A.F x y i) (A.nu j s x i) (A.nu j s y i)
  have D00 : 0 ≤ D0 := D_nonneg _ _ _
  have e1 : D (fun u v => 1 - A.w x y i u v) (s.μ x i) (s.μ y i)
      ≤ g * g * D (fun u v => 1 - A.w x y i u v) (A.nu j s x i) (A.nu j s y i) :=
    D_mono (by linarith) (by linarith) (h.pos _ _) (h.pos _ _) (A.nu_nonneg _ _ _ _)
      (A.nu_nonneg _ _ _ _) (h.le_nu hj.le hx.ge i) (h.le_nu hj.le (by omega) i)
  have e2 : D (fun u v => 1 - A.w x y i u v) (A.nu j s x i) (A.nu j s y i) ≤ A.Km * D0 := by
    have := D_scale (A.F x y i) (A.nu j s x i) (A.nu j s y i) K0.le
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext u v
    rw [F, mul_div_cancel₀ _ K0.ne']
  -- the third potential controls `D0`
  have e3 : A.W i * D0 ≤ 1 := by
    have t1 : A.W i * D0 ≤ A.P3 j s := by
      unfold P3
      refine le_trans ?_ (single_le_sum (fun y _ => sum_nonneg fun z _ => ?_) (mem_univ x))
      · refine le_trans ?_ (single_le_sum (fun z _ => ?_) (mem_univ y))
        · rw [ite_eq_left ⟨hE, hx.ge⟩]
          exact single_le_sum (f := fun i => A.W i * D (A.F x y i) (A.nu j s x i) (A.nu j s y i))
            (fun i _ => mul_nonneg (A.hW i) (D_nonneg _ _ _)) (mem_univ i)
        · split_ifs
          · exact sum_nonneg fun i _ => mul_nonneg (A.hW i) (D_nonneg _ _ _)
          · exact le_rfl
      · split_ifs
        · exact sum_nonneg fun i _ => mul_nonneg (A.hW i) (D_nonneg _ _ _)
        · exact le_rfl
    have t2 : A.P3 j s ≤ A.pot j s := by
      unfold pot
      linarith [mul_nonneg A.hc1 (P1_nonneg (A := A) (j := j) h.pos), P2_nonneg (A := A) (j := j) h.pos]
    have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have t3 : (j:ℝ) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : (j:ℝ) ≤ n := by exact_mod_cast hj.le
      linarith
    linarith [h.bound]
  have r := A.room i
  calc _ ≤ g * g * (A.Km * D0) := e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
    _ = (A.Km * g ^ 2) * D0 := by ring
    _ ≤ (A.ε * A.W i) * D0 := mul_le_mul_of_nonneg_right r D00
    _ = A.ε * (A.W i * D0) := by ring
    _ ≤ A.ε := mul_le_of_le_one_right (A.eps_nonneg i) e3

lemma exists_kernels (h : A.Inv j s) (hj : j < n) (hx : x.val = j) (hl : A.live j s x i0) :
    ∃ K : Fin n → V → V → ℝ, ∀ y, (∀ u v, 0 ≤ K y u v) ∧ (∀ u v, K y u v ≤ A.w x y i0 u v) ∧
      (A.E x y → ∀ u, ∑ v, s.μ y i0 v * K y u v ≤ 1) ∧ (∀ v, ∑ u, s.μ x i0 u * K y u v ≤ 1) ∧
      (needs A j s x i0 y → 1 - A.ε ≤ ∑ u, s.μ x i0 u * ∑ v, s.μ y i0 v * K y u v) := by
  have : ∀ y, ∃ K : V → V → ℝ, (∀ u v, 0 ≤ K u v) ∧ (∀ u v, K u v ≤ A.w x y i0 u v) ∧
      (A.E x y → ∀ u, ∑ v, s.μ y i0 v * K u v ≤ 1) ∧ (∀ v, ∑ u, s.μ x i0 u * K u v ≤ 1) ∧
      (needs A j s x i0 y → 1 - A.ε ≤ ∑ u, s.μ x i0 u * ∑ v, s.μ y i0 v * K u v) := by
    intro y
    by_cases c : needs A j s x i0 y
    · have hxy := A.E_lt x y c.1
      rw [Fin.lt_def] at hxy
      obtain ⟨K, k0, k1, k2, k3, k4⟩ := exists_kernel (h.pos x i0) (h.pos y i0)
        (h.sum1 x hx.ge i0 hl) (h.sum1 y (by omega) i0 c.2.2) (A.w0 x y i0)
        (D_small h hj hx c.1 i0)
      refine ⟨K, k0, k1, fun _ u => ?_, k3, fun _ => ?_⟩
      · simpa only [mul_comm] using k2 u
      · simpa only [mul_comm (s.μ y i0 _)] using k4
    · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun u v => A.w0 _ _ _ _ _, by simp, by simp,
        fun hc => absurd hc c⟩
  choose K hK using this
  exact ⟨K, hK⟩

/-- The multipliers built from the kernels and the external stars. -/
noncomputable def mult (A : Arena V ι n) (x : Fin n) (i0 : ι) (K : Fin n → V → V → ℝ)
    (y : Fin n) (i : ι) (u v : V) : ℝ :=
  if A.E x y then (if i = i0 then K y u v else A.P * ind (A.R x y u v)) else 1

section step
variable {K : Fin n → V → V → ℝ}

lemma mult_ok (h : A.Inv j s) (hx : x.val = j) (hl : A.live j s x i0)
    (hK : ∀ y, (∀ u v, 0 ≤ K y u v) ∧ (∀ u v, K y u v ≤ A.w x y i0 u v) ∧
      (A.E x y → ∀ u, ∑ v, s.μ y i0 v * K y u v ≤ 1) ∧ (∀ v, ∑ u, s.μ x i0 u * K y u v ≤ 1) ∧
      (needs A j s x i0 y → 1 - A.ε ≤ ∑ u, s.μ x i0 u * ∑ v, s.μ y i0 v * K y u v)) :
    Mult A j s x i0 (mult A x i0 K) := by
  have hP := A.hP
  have hKm := A.Km1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y i u v
    unfold mult; split_ifs
    · exact (hK y).1 u v
    · exact mul_nonneg (by linarith) (ind_nonneg _)
    · exact zero_le_one
  · intro y i u v
    unfold mult; split_ifs
    · exact ((hK y).2.1 u v).trans (A.w_le_Km _ _ _ _ _)
    · exact (mul_le_of_le_one_right (by linarith) (ind_le_one _)).trans A.hKP
    · exact hKm
  · intro y hy u
    rw [Fin.lt_def] at hy
    by_cases hE : A.E x y
    · simp only [mult, ite_eq_left hE, ite_true]
      exact (hK y).2.2.1 hE u
    · simp only [mult, ite_eq_right hE, mul_one]
      exact h.sum_le (by omega) i0
  · intro y v
    by_cases hE : A.E x y
    · simp only [mult, ite_eq_left hE, ite_true]
      exact (hK y).2.2.2.1 v
    · simp only [mult, ite_eq_right hE, mul_one]
      exact (h.sum1 x hx.ge i0 hl).le
  · intro y i hi u v
    simp only [mult, star, ite_eq_right hi]

/-- The images excluded at one step. -/
noncomputable def bad (A : Arena V ι n) (j : ℕ) (s : St V ι n) (x : Fin n) (i0 : ι)
    (K : Fin n → V → V → ℝ) : Finset V :=
  univ.filter fun u => (∃ z : Fin n, z.val < j ∧ s.φ z = u) ∨
    ∃ y i, A.E x y ∧ A.live j s y i ∧ (i = i0 → needs A j s x i0 y) ∧
      ∑ v, s.μ y i v * mult A x i0 K y i u v < 1 - A.ζ

lemma bad_mass (h : A.Inv j s) (hj : j < n) (hx : x.val = j) (hl : A.live j s x i0)
    (hK : ∀ y, (∀ u v, 0 ≤ K y u v) ∧ (∀ u v, K y u v ≤ A.w x y i0 u v) ∧
      (A.E x y → ∀ u, ∑ v, s.μ y i0 v * K y u v ≤ 1) ∧ (∀ v, ∑ u, s.μ x i0 u * K y u v ≤ 1) ∧
      (needs A j s x i0 y → 1 - A.ε ≤ ∑ u, s.μ x i0 u * ∑ v, s.μ y i0 v * K y u v)) :
    ∑ u ∈ bad A j s x i0 K, s.μ x i0 u ≤ A.τ := by
  have hζ := A.hζ
  have ρ0 := h.pos x i0
  have ρ1 := h.atom hj.le hx.ge i0
  have ρs := h.sum1 x hx.ge i0 hl
  have aad : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
  -- exceptional images for one later neighbour and one part
  let S : Fin n × ι → Finset V := fun p => univ.filter fun u =>
    A.E x p.1 ∧ A.live j s p.1 p.2 ∧ (p.2 = i0 → needs A j s x i0 p.1) ∧
      ∑ v, s.μ p.1 p.2 v * mult A x i0 K p.1 p.2 u v < 1 - A.ζ
  let U : Fin n → Finset V := fun z => {s.φ z}
  have sub : bad A j s x i0 K ⊆ univ.biUnion U ∪ univ.biUnion S := by
    intro u hu
    rcases (mem_filter.mp hu).2 with ⟨z, -, hz⟩ | ⟨y, i, hy⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨z, mem_univ _, by simp [U, hz]⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(y, i), mem_univ _, by simp only [S, mem_filter, mem_univ, true_and]; exact hy⟩)
  have hε : 0 ≤ A.ε := A.eps_nonneg i0
  have S1 : ∀ p, ∑ u ∈ S p, s.μ x i0 u ≤ A.ε / A.ζ + A.α * A.α * A.δ / A.ζ := by
    rintro ⟨y, i⟩
    have t1 : 0 ≤ A.ε / A.ζ := div_nonneg hε hζ.le
    have t2 : 0 ≤ A.α * A.α * A.δ / A.ζ := div_nonneg aad hζ.le
    by_cases c : A.E x y ∧ A.live j s y i ∧ (i = i0 → needs A j s x i0 y)
    · obtain ⟨c1, c2, c3⟩ := c
      have hxy := A.E_lt x y c1
      rw [Fin.lt_def] at hxy
      have hS : ∀ u ∈ S (y, i), ∑ v, s.μ y i v * mult A x i0 K y i u v < 1 - A.ζ := fun u hu =>
        (mem_filter.mp hu).2.2.2.2
      by_cases hi : i = i0
      · subst hi
        simp only [mult, ite_eq_left c1, ite_true] at hS
        have := int_mass ρ0 ρs ((hK y).2.2.1 c1) hζ ((hK y).2.2.2.2 (c3 rfl)) _ hS
        linarith
      · simp only [mult, ite_eq_left c1, ite_eq_right hi] at hS
        have := ext_mass (A.spread x y c1) A.hα hζ ρ0 ρ1 (h.pos y i)
          (h.atom hj.le (by omega) i) (h.sum1 y (by omega) i c2) _ hS
        linarith
    · have : S (y, i) = ∅ := by
        refine filter_eq_empty_iff.mpr fun u _ hu => c ⟨hu.1, hu.2.1, hu.2.2.1⟩
      rw [this, sum_empty]; linarith
  calc _ ≤ ∑ u ∈ univ.biUnion U ∪ univ.biUnion S, s.μ x i0 u :=
        sum_le_sum_of_subset_of_nonneg sub fun u _ _ => ρ0 u
    _ ≤ ∑ u ∈ univ.biUnion U, s.μ x i0 u + ∑ u ∈ univ.biUnion S, s.μ x i0 u := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun u _ => ρ0 u)
    _ ≤ ∑ _z : Fin n, A.α + ∑ _p : Fin n × ι, (A.ε / A.ζ + A.α * A.α * A.δ / A.ζ) := by
        refine add_le_add ((sum_union_le U ρ0).trans (sum_le_sum fun z _ => ?_))
          ((sum_union_le S ρ0).trans (sum_le_sum fun p _ => S1 p))
        simp only [U, sum_singleton]; exact ρ1 _
    _ = n * A.α + n * Fintype.card ι * (A.ε / A.ζ + A.α * A.α * A.δ / A.ζ) := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]
    _ ≤ A.τ := A.excl

/-- The normalized state after placing `x` at `u`. -/
noncomputable def next (A : Arena V ι n) (j : ℕ) (s : St V ι n) (x : Fin n) (i0 : ι)
    (k : Fin n → ι → V → V → ℝ) (u : V) : St V ι n where
  φ := Function.update s.φ x u
  part := Function.update s.part x i0
  μ := fun y i v => if x < y ∧ A.live (j+1) (hat s x i0 k u) y i
    then s.μ y i v * k y i u v / ∑ v', s.μ y i v' * k y i u v' else 0

variable {k : Fin n → ι → V → V → ℝ} {u : V}

lemma live_next (y : Fin n) (i : ι) :
    A.live (j+1) (next A j s x i0 k u) y i ↔ A.live (j+1) (hat s x i0 k u) y i := Iff.rfl

/-- Counting sums change only at the placed vertex. -/
lemma count_step (f f' : Fin n → Prop) [DecidablePred f] [DecidablePred f']
    (hf : ∀ z, z ≠ x → (f' z ↔ f z)) (h0 : ¬ f x) :
    (∑ z, if f' z then 1 else 0) = (∑ z, if f z then 1 else 0) + if f' x then 1 else 0 := by
  rw [← add_sum_erase univ _ (mem_univ x), ← add_sum_erase univ (fun z => if f z then 1 else 0)
    (mem_univ x), ite_eq_right h0, zero_add, add_comm]
  congr 1
  exact sum_congr rfl fun z hz => by simp only [hf z (ne_of_mem_erase hz)]

lemma n1_hat (hx : x.val = j) (y : Fin n) (i : ι) :
    A.n1 (j+1) (hat s x i0 k u) y i = A.n1 j s y i + if A.E x y ∧ i0 = i then 1 else 0 := by
  unfold n1
  refine (count_step (x := x) (fun z => z.val < j ∧ A.E z y ∧ s.part z = i)
    (fun z => z.val < j+1 ∧ A.E z y ∧ (hat s x i0 k u).part z = i) ?_ ?_).trans ?_
  · intro z hz
    have : z.val ≠ j := fun e => hz (Fin.ext (e.trans hx.symm))
    simp only [hat, Function.update_of_ne hz, (by omega : z.val < j + 1 ↔ z.val < j)]
  · omega
  · simp only [hat, Function.update_self, (by omega : x.val < j + 1), true_and]

lemma n2_hat (hx : x.val = j) (y : Fin n) (i : ι) :
    A.n2 (j+1) (hat s x i0 k u) y i
      = A.n2 j s y i + if A.E x y ∧ i0 = i ∧ u ∈ A.C x y i then 1 else 0 := by
  unfold n2
  refine (count_step (x := x) (fun z => z.val < j ∧ A.E z y ∧ s.part z = i ∧ s.φ z ∈ A.C z y i)
    (fun z => z.val < j+1 ∧ A.E z y ∧ (hat s x i0 k u).part z = i
      ∧ (hat s x i0 k u).φ z ∈ A.C z y i) ?_ ?_).trans ?_
  · intro z hz
    have : z.val ≠ j := fun e => hz (Fin.ext (e.trans hx.symm))
    simp only [hat, Function.update_of_ne hz, (by omega : z.val < j + 1 ↔ z.val < j)]
  · omega
  · simp only [hat, Function.update_self, (by omega : x.val < j + 1), true_and]

lemma rem_step (hx : x.val = j) (y : Fin n) (i : ι) (v : V) :
    A.rem j y i v = A.rem (j+1) y i v + if A.E x y ∧ v ∈ A.C x y i then 1 else 0 := by
  unfold rem
  refine (count_step (x := x) (fun z => ¬ z.val < j+1 ∧ A.E z y ∧ v ∈ A.C z y i)
    (fun z => ¬ z.val < j ∧ A.E z y ∧ v ∈ A.C z y i) ?_ ?_).trans ?_
  · intro z hz
    have : z.val ≠ j := fun e => hz (Fin.ext (e.trans hx.symm))
    simp only [(by omega : z.val < j + 1 ↔ z.val < j)]
  · omega
  · have h0 : ¬ x.val < j := by omega
    simp [h0]

lemma mass_ok (h : A.Inv j s) (hx : x.val = j) (hu : u ∉ bad A j s x i0 K) {y : Fin n}
    (hy : j + 1 ≤ y.val) {i : ι} (hl : A.live (j+1) (hat s x i0 (mult A x i0 K) u) y i) :
    1 - A.ζ ≤ ∑ v, s.μ y i v * mult A x i0 K y i u v := by
  have l0 : A.live j s y i := by
    have := hl.1; have := hl.2
    rw [n1_hat hx] at *; rw [n2_hat hx] at *
    exact ⟨by omega, by omega⟩
  by_cases hE : A.E x y
  · by_contra hlt
    refine hu (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨y, i, hE, l0, fun hi => ⟨hE, ?_, hi ▸ l0⟩,
      not_le.mp hlt⟩⟩)
    have := hl.1
    rw [n1_hat hx, ite_eq_left ⟨hE, hi.symm⟩, hi] at this
    exact this
  · simp only [mult, ite_eq_right hE, mul_one]
    rw [h.sum1 y (by omega) i l0]
    linarith [A.hζ]

/-- One step of the embedding. -/
theorem Inv.step (h : A.Inv j s) (hj : j < n) : ∃ s', A.Inv (j+1) s' := by
  set x : Fin n := ⟨j, hj⟩ with hxdef
  have hx : x.val = j := rfl
  obtain ⟨i0, hl⟩ := h.exists_live hj
  obtain ⟨K, hK⟩ := exists_kernels h hj hx hl
  set k := mult A x i0 K with hkdef
  have hk : Mult A j s x i0 k := mult_ok h hx hl hK
  have c1 := A.c_one
  have ζ1 := A.hζ1
  have ζ0 := A.hζ
  obtain ⟨u, hu, ρu, hpot⟩ := exists_good (h.pos x i0) (h.sum1 x hx.ge i0 hl)
    (fun u => pot_nonneg (A := A) (j := j+1) (hat_nonneg h hk u)) A.hτ
    (pot_avg h hj hx hk hl) _ (bad_mass h hj hx hl hK)
  have Zok : ∀ y : Fin n, j + 1 ≤ y.val → ∀ i, A.live (j+1) (hat s x i0 k u) y i →
      1 - A.ζ ≤ ∑ v, s.μ y i v * k y i u v := fun y hy i hli => mass_ok h hx hu hy hli
  have xlt : ∀ y : Fin n, j + 1 ≤ y.val ↔ x < y := fun y => by rw [Fin.lt_def]; omega
  have prod0 : ∀ y i v, 0 ≤ s.μ y i v * k y i u v := fun y i v =>
    mul_nonneg (h.pos _ _ _) (hk.k0 _ _ _ _)
  let s' := next A j s x i0 k u
  have μdef : ∀ y i v, s'.μ y i v = if x < y ∧ A.live (j+1) (hat s x i0 k u) y i
    then s.μ y i v * k y i u v / ∑ v', s.μ y i v' * k y i u v' else 0 := fun _ _ _ => rfl
  have pos' : ∀ y i v, 0 ≤ s'.μ y i v := by
    intro y i v
    rw [μdef]; split_ifs
    · exact div_nonneg (prod0 _ _ _) (sum_nonneg fun v _ => prod0 _ _ _)
    · exact le_rfl
  -- normalization costs at most `1/(1-ζ)`
  have norm : ∀ y i v, s'.μ y i v ≤ 1 / (1 - A.ζ) * (hat s x i0 k u).μ y i v := by
    intro y i v
    rw [μdef]
    split_ifs with c
    · have hz := Zok y ((xlt y).mpr c.1) i c.2
      have e : (hat s x i0 k u).μ y i v = s.μ y i v * k y i u v := by simp only [hat, ite_eq_left c.1]
      rw [e, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (prod0 _ _ _) (by linarith) hz
    · exact mul_nonneg A.c_pos.le (hat_nonneg h hk u y i v)
  -- nonzero entries come from nonzero entries
  have nz : ∀ y i v, s'.μ y i v ≠ 0 → x < y ∧ s.μ y i v ≠ 0 ∧ k y i u v ≠ 0 := by
    intro y i v hne
    rw [μdef] at hne
    split_ifs at hne with c
    · refine ⟨c.1, fun e => hne (by rw [e, zero_mul, zero_div]), fun e => hne (by rw [e, mul_zero, zero_div])⟩
    · exact absurd rfl hne
  have φx : s'.φ x = u := Function.update_self _ _ _
  have px : s'.part x = i0 := Function.update_self _ _ _
  have φz : ∀ z, z ≠ x → s'.φ z = s.φ z := fun z hz => Function.update_of_ne hz _ _
  have pz : ∀ z, z ≠ x → s'.part z = s.part z := fun z hz => Function.update_of_ne hz _ _
  have nex : ∀ z : Fin n, z.val < j → z ≠ x := fun z hz e => by subst e; omega
  refine ⟨s', ?_⟩
  constructor
  · exact pos'
  · intro y hy i hli
    have hli' : A.live (j+1) (hat s x i0 k u) y i := hli
    have hz := Zok y hy i hli'
    simp only [μdef, ite_eq_left (⟨(xlt y).mp hy, hli'⟩ : x < y ∧ _)]
    rw [← sum_div, div_self (by linarith)]
  · intro y hy i hli v
    rw [μdef, ite_eq_right (fun c => hli c.2)]
  · -- growth
    intro y hy i v
    have J1 := A.hJ i
    have q1 := A.hq i
    have J0 : 0 ≤ A.J i := by linarith
    have ν0 := A.nu_nonneg j s y i v
    have c0 := A.c_pos
    have e1 : A.n1 (j+1) s' y i = A.n1 j s y i + if A.E x y ∧ i0 = i then 1 else 0 :=
      n1_hat (u := u) (k := k) hx y i
    have e2 : A.n2 (j+1) s' y i
        = A.n2 j s y i + if A.E x y ∧ i0 = i ∧ u ∈ A.C x y i then 1 else 0 := n2_hat (u := u) (k := k) hx y i
    have e3 : A.nu (j+1) s' y i v
        = A.nu j s y i v * star (A.E x y ∧ i0 ≠ i) (A.R x y) A.P u v := nu_hat (k := k) hx y i u v
    have g := h.grow y (by omega) i v
    rw [rem_step hx] at g
    have hat_e : (hat s x i0 k u).μ y i v = s.μ y i v * k y i u v := by
      simp only [hat, ite_eq_left ((xlt y).mp hy)]
    have main : s.μ y i v * k y i u v * A.J i ^ A.rem (j+1) y i v
        ≤ A.q i ^ A.n1 (j+1) s' y i * A.J i ^ A.n2 (j+1) s' y i * (1 / (1 - A.ζ)) ^ j
          * A.nu (j+1) s' y i v := by
      rw [e1, e2, e3]
      by_cases hE : A.E x y
      · by_cases hi : i0 = i
        · subst hi
          have kw : k y i0 u v ≤ A.q i0 * (if u ∈ A.C x y i0 then A.J i0 else 1)
              * (if v ∈ A.C x y i0 then A.J i0 else 1) := by
            simp only [hkdef, mult, ite_eq_left hE, ite_true]
            exact ((hK y).2.1 u v).trans (A.w_le _ _ _ _ _)
          have pw : ∀ (p : Prop) [Decidable p],
              (if p then A.J i0 else 1) = A.J i0 ^ (if p then 1 else 0) := by
            intro p _; split_ifs <;> simp
          rw [pw, pw] at kw
          simp only [hE, true_and, ne_eq, not_true_eq_false, and_false, star, ite_false, mul_one,
            ite_true] at g ⊢
          calc _ ≤ s.μ y i0 v * (A.q i0 * A.J i0 ^ (if u ∈ A.C x y i0 then 1 else 0)
                * A.J i0 ^ (if v ∈ A.C x y i0 then 1 else 0)) * A.J i0 ^ A.rem (j+1) y i0 v :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kw (h.pos _ _ _))
                  (pow_nonneg J0 _)
            _ = (A.q i0 * A.J i0 ^ (if u ∈ A.C x y i0 then 1 else 0)) * (s.μ y i0 v
                * A.J i0 ^ (A.rem (j+1) y i0 v + if v ∈ A.C x y i0 then 1 else 0)) := by
                rw [pow_add]; ring
            _ ≤ (A.q i0 * A.J i0 ^ (if u ∈ A.C x y i0 then 1 else 0)) * _ :=
                mul_le_mul_of_nonneg_left g (mul_nonneg (by linarith) (pow_nonneg J0 _))
            _ = _ := by rw [pow_add, pow_add]; ring
        · have ks : k y i u v = star (A.E x y ∧ i0 ≠ i) (A.R x y) A.P u v := by
            simp only [hkdef, mult, star, ite_eq_left hE, ite_eq_right (Ne.symm hi),
              ite_eq_left (⟨hE, hi⟩ : A.E x y ∧ i0 ≠ i)]
          rw [ks]
          have st0 := star_nonneg (s := A.E x y ∧ i0 ≠ i) (R := A.R x y) A.hP u v
          simp only [hi, false_and, and_false, ite_false, add_zero]
          have : A.J i ^ A.rem (j+1) y i v
              ≤ A.J i ^ (A.rem (j+1) y i v + if A.E x y ∧ v ∈ A.C x y i then 1 else 0) :=
            pow_le_pow_right₀ J1 (Nat.le_add_right _ _)
          have g' := (mul_le_mul_of_nonneg_left this (h.pos y i v)).trans g
          have := mul_le_mul_of_nonneg_right g' st0
          linarith
      · have k1 : k y i u v = 1 := by simp only [hkdef, mult, ite_eq_right hE]
        simp only [hE, false_and, ite_false, add_zero, star, mul_one] at g ⊢
        rw [k1, mul_one]; exact g
    have nn := norm y i v
    rw [hat_e] at nn
    calc _ ≤ 1 / (1 - A.ζ) * (s.μ y i v * k y i u v) * A.J i ^ A.rem (j+1) y i v :=
          mul_le_mul_of_nonneg_right nn (pow_nonneg J0 _)
      _ = 1 / (1 - A.ζ) * (s.μ y i v * k y i u v * A.J i ^ A.rem (j+1) y i v) := by ring
      _ ≤ 1 / (1 - A.ζ) * _ := mul_le_mul_of_nonneg_left main c0.le
      _ = _ := by rw [pow_succ]; ring
  · intro y hy i v hne z hz hE hp
    obtain ⟨-, h1, h2⟩ := nz y i v hne
    by_cases zx : z = x
    · subst zx
      rw [px] at hp
      subst hp
      rw [φx]
      simp only [hkdef, mult, ite_eq_left hE, ite_true] at h2
      have := (hK y).1 u v
      have := (hK y).2.1 u v
      exact fun e => h2 (le_antisymm (by linarith) (by assumption))
    · have zj : z.val < j := by
        have : z.val ≠ j := fun e => zx (Fin.ext e); omega
      rw [φz z zx]
      rw [pz z zx] at hp
      exact h.sup1 y (by omega) i v h1 z zj hE hp
  · intro y hy i v hne z hz hE hp
    obtain ⟨-, h1, h2⟩ := nz y i v hne
    by_cases zx : z = x
    · subst zx
      rw [px] at hp
      rw [φx]
      simp only [hkdef, mult, ite_eq_left hE, ite_eq_right (Ne.symm hp)] at h2
      by_contra hR
      exact h2 (by rw [ind_false hR, mul_zero])
    · have zj : z.val < j := by
        have : z.val ≠ j := fun e => zx (Fin.ext e); omega
      rw [φz z zx]
      rw [pz z zx] at hp
      exact h.sup2 y (by omega) i v h1 z zj hE hp
  · intro z y hy hE hp
    have hzy := A.E_lt z y hE
    rw [Fin.lt_def] at hzy
    have zx : z ≠ x := nex z (by omega)
    rw [φz z zx]
    rw [pz z zx] at hp
    by_cases yx : y = x
    · subst yx
      rw [px] at hp ⊢
      rw [φx]
      refine ⟨?_, h.sup1 x hx.ge i0 u ρu.ne' z (by omega) hE hp⟩
      have one : 1 ≤ A.n1 j s x i0 := by
        unfold n1
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z))
        rw [ite_eq_left ⟨(by omega : z.val < j), hE, hp⟩]
      exact lt_of_le_of_lt one hl.1
    · have yj : y.val < j := by
        have : y.val ≠ j := fun e => yx (Fin.ext e); omega
      rw [φz y yx, pz y yx] at *
      exact h.done1 z y yj hE hp
  · intro z y hy hE hp
    have hzy := A.E_lt z y hE
    rw [Fin.lt_def] at hzy
    have zx : z ≠ x := nex z (by omega)
    rw [φz z zx]
    rw [pz z zx] at hp
    by_cases yx : y = x
    · subst yx
      rw [px] at hp
      rw [φx]
      exact h.sup2 x hx.ge i0 u ρu.ne' z (by omega) hE hp
    · have yj : y.val < j := by
        have : y.val ≠ j := fun e => yx (Fin.ext e); omega
      rw [pz y yx] at hp
      rw [φz y yx]
      exact h.done2 z y yj hE hp
  · have fresh : ∀ z : Fin n, z.val < j → s.φ z ≠ u := fun z hz e =>
      hu (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨z, hz, e⟩⟩)
    intro z y hz hy e
    by_cases zx : z = x <;> by_cases yx : y = x
    · rw [zx, yx]
    · have yj : y.val < j := by
        have : y.val ≠ j := fun e => yx (Fin.ext e); omega
      rw [zx, φx, φz y yx] at e
      exact absurd e.symm (fresh y yj)
    · have zj : z.val < j := by
        have : z.val ≠ j := fun e => zx (Fin.ext e); omega
      rw [yx, φx, φz z zx] at e
      exact absurd e (fresh z zj)
    · have yj : y.val < j := by
        have : y.val ≠ j := fun e => yx (Fin.ext e); omega
      have zj : z.val < j := by
        have : z.val ≠ j := fun e => zx (Fin.ext e); omega
      rw [φz z zx, φz y yx] at e
      exact h.inj z y zj yj e
  · -- the potential
    have m1 := pot_mono (A := A) (j := j+1) (s := hat s x i0 k u) (s' := s') c1 rfl rfl pos' norm
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hτ := A.hτ
    have p0 := pot_nonneg (A := A) (j := j) h.pos
    have b := h.bound
    have jn : (j:ℝ) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : (j:ℝ) ≤ n := by exact_mod_cast hj.le
      linarith
    have cp : 0 ≤ (1 / (1 - A.ζ)) ^ (#A.sh + 2) := pow_nonneg A.c_pos.le _
    have m2 := mul_le_mul_of_nonneg_left hpot cp
    have m3 : (1 / (1 - A.ζ)) ^ (#A.sh + 2) * ((A.pot j s + 1 / (8 * n)) / (1 - A.τ))
        = (1 / (1 - A.ζ)) ^ (#A.sh + 2) / (1 - A.τ) * (A.pot j s + 1 / (8 * n)) := by ring
    have q0 : 0 ≤ A.pot j s + 1 / (8 * n) := by positivity
    have m4 := mul_le_mul_of_nonneg_right A.norm1 q0
    rw [m3] at m2
    refine (m1.trans (m2.trans m4)).trans ?_
    set r : ℝ := 1 / n with hr
    have r0 : 0 ≤ r := by positivity
    have r1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; exact hn
    have f1 : (1:ℝ) / (4 * n) = r / 4 := by rw [hr]; field_simp
    have f2 : (1:ℝ) / (8 * n) = r / 8 := by rw [hr]; field_simp
    have f3 : ((j + 1 : ℕ) : ℝ) / (2 * n) = j / (2 * n) + r / 2 := by
      rw [hr]; push_cast; field_simp
    rw [f1, f2, f3]
    nlinarith

/-- The state before any vertex is placed. -/
def start (A : Arena V ι n) (v0 : V) (i0 : ι) : St V ι n := ⟨fun _ => v0, fun _ => i0, A.base⟩

/-- **The embedding theorem.** If the potential starts at most `1/4`, there is an injective map
under which every edge is wanted inside a part, or lies in its terminal graph without the wrong
colour. -/
theorem embed (v0 : V) (i0 : ι) (ha : ∀ i, 0 < A.a i) (h0 : A.pot 0 (A.start v0 i0) ≤ 1 / 4) :
    ∃ φ : Fin n → V, Function.Injective φ ∧ ∀ z y, A.E z y →
      (∃ i, 2 ≤ A.a i ∧ A.w z y i (φ z) (φ y) ≠ 0) ∨ (A.R z y (φ z) (φ y) ∧ ¬ A.Bl z y (φ z) (φ y)) := by
  have l0 : ∀ y i, A.live 0 (A.start v0 i0) y i := fun y i => by
    refine ⟨?_, ?_⟩
    · have : A.n1 0 (A.start v0 i0) y i = 0 := by simp [n1]
      rw [this]; exact ha i
    · have : A.n2 0 (A.start v0 i0) y i = 0 := by simp [n2]
      rw [this]; exact Nat.zero_le _
  have inv0 : A.Inv 0 (A.start v0 i0) := by
    constructor
    · exact A.base0
    · exact fun y _ i _ => A.base1 y i
    · exact fun y _ i hl => absurd (l0 y i) hl
    · intro y _ i v
      have : A.rem 0 y i v = #{z | A.E z y ∧ v ∈ A.C z y i} := by simp [rem]
      simp [n1, n2, nu, aux, this, start]
    · exact fun _ _ _ _ _ z hz => absurd hz (Nat.not_lt_zero _)
    · exact fun _ _ _ _ _ z hz => absurd hz (Nat.not_lt_zero _)
    · exact fun _ y hy => absurd hy (Nat.not_lt_zero _)
    · exact fun _ y hy => absurd hy (Nat.not_lt_zero _)
    · exact fun _ y hy => absurd hy (Nat.not_lt_zero _)
    · simpa using h0
  have all : ∀ j ≤ n, ∃ s, A.Inv j s := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨_, inv0⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, hs⟩ := ih (by omega)
      exact hs.step (by omega)
  obtain ⟨s, hs⟩ := all n le_rfl
  refine ⟨s.φ, fun z y e => hs.inj z y z.isLt y.isLt e, fun z y hE => ?_⟩
  by_cases hp : s.part z = s.part y
  · exact Or.inl ⟨_, hs.done1 z y y.isLt hE hp⟩
  · refine Or.inr ⟨hs.done2 z y y.isLt hE hp, fun hB => ?_⟩
    have T1 : A.Tm n s z y (s.part z) (s.part y) = 1 := by
      simp only [Tm, ite_eq_left y.isLt, true_and]
      exact ind_true hB
    have T2 : A.Tm n s z y (s.part z) (s.part y) ≤ A.P2 n s := by
      unfold P2
      have inner : ∀ a b : Fin n, 0 ≤ (if A.E a b then
          ∑ i, ∑ i', if i ≠ i' then A.Tm n s a b i i' else 0 else 0) := by
        intro a b
        split_ifs
        · refine sum_nonneg fun i _ => sum_nonneg fun i' _ => ?_
          split_ifs
          · exact Tm_nonneg hs.pos _ _ _ _
          · exact le_rfl
        · exact le_rfl
      refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => inner a b) (mem_univ z))
      refine le_trans ?_ (single_le_sum (fun b _ => inner z b) (mem_univ y))
      rw [ite_eq_left hE]
      have t0 : ∀ i i', 0 ≤ (if i ≠ i' then A.Tm n s z y i i' else 0) := by
        intro i i'; split_ifs
        · exact Tm_nonneg hs.pos _ _ _ _
        · exact le_rfl
      refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun i' _ => t0 i i')
        (mem_univ (s.part z)))
      refine le_trans ?_ (single_le_sum (fun i' _ => t0 (s.part z) i') (mem_univ (s.part y)))
      rw [ite_eq_left hp]
    have T3 : A.P2 n s ≤ A.pot n s := by
      unfold pot
      linarith [mul_nonneg A.hc1 (P1_nonneg (A := A) (j := n) hs.pos), P3_nonneg (A := A) (j := n) (s := s)]
    have hn : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero fun e => by subst e; exact z.elim0)
    have T4 := hs.bound
    have : (n:ℝ) / (2 * n) = 1 / 2 := by field_simp
    linarith

end step
end Arena
end FoxLi
