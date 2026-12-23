import FoxLi.Inherit2
import FoxLi.Kernel

set_option linter.unusedSectionVars false

/-! The data and the invariant of the embedding. Vertices of the target graph are `Fin n` in
degeneracy order and `E z y` says that `z` is an earlier neighbour of `y`. -/

namespace FoxLi
open Finset Classical

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- What the search hands to the embedding, with the numerical room it needs. -/
structure Arena (V ι : Type*) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (n : ℕ) where
  /-- earlier neighbours -/
  E : Fin n → Fin n → Prop
  /-- terminal graph of the bin of an edge, and its wrongly coloured part -/
  R : Fin n → Fin n → V → V → Prop
  Bl : Fin n → Fin n → V → V → Prop
  /-- weights supported on wanted pairs inside a part -/
  w : Fin n → Fin n → ι → V → V → ℝ
  /-- marked vertices of a part for an edge -/
  C : Fin n → Fin n → ι → Finset V
  base : Fin n → ι → V → ℝ
  a : ι → ℕ
  t : ι → ℕ
  d : ℕ
  sh : Finset ι
  lam : ι → ℝ
  q : ι → ℝ
  J : ι → ℝ
  W : ι → ℝ
  P : ℝ
  δ : ℝ
  η : ℝ
  κ : ℝ
  α : ℝ
  Km : ℝ
  ε : ℝ
  ζ : ℝ
  τ : ℝ
  c1 : ℝ
  G : ℝ
  m : ℕ
  B : ℕ
  E_lt : ∀ z y, E z y → z < y
  deg : ∀ y, #{z | E z y} ≤ d
  Bl_sub : ∀ z y, E z y → ∀ u v, Bl z y u v → R z y u v
  spread : ∀ z y, E z y → Spread (R z y) P δ η κ m B
  w0 : ∀ z y i u v, 0 ≤ w z y i u v
  w_le : ∀ z y i u v, w z y i u v
    ≤ q i * (if u ∈ C z y i then J i else 1) * (if v ∈ C z y i then J i else 1)
  C_sh : ∀ i, i ∉ sh → ∀ z y, C z y i = ∅
  base0 : ∀ y i v, 0 ≤ base y i v
  base1 : ∀ y i, ∑ v, base y i v = 1
  marks : ∀ y i v, base y i v ≠ 0 → #{z | E z y ∧ v ∈ C z y i} ≤ t i
  hP : 1 ≤ P
  hδ : 0 ≤ δ
  hη : 0 < η
  hκ : 0 < κ
  hm : 1 < m * η ^ 2
  hB : Fintype.card V * (α * P) ≤ κ * B
  hα : 0 ≤ α
  hq : ∀ i, 1 ≤ q i
  hJ : ∀ i, 1 ≤ J i
  hW : ∀ i, 0 ≤ W i
  hlam : ∀ i, 0 ≤ lam i
  hKm : ∀ i, q i * J i * J i ≤ Km
  hKP : P ≤ Km
  hζ : 0 < ζ
  hζ1 : ζ < 1
  hτ : τ < 1
  hc1 : 0 ≤ c1
  /-- atoms -/
  atom : ∀ y i v, base y i v * J i ^ t i * P ^ d * (q i ^ a i * J i ^ t i * 2) ≤ α
  /-- normalization over the whole process -/
  norm2 : (1 / (1 - ζ)) ^ n ≤ 2
  norm1 : (1 / (1 - ζ)) ^ (#sh + 2) / (1 - τ) ≤ 1 + 1 / (4 * n)
  /-- kernels exist while the third potential is at most one -/
  room : ∀ i, Km * (q i ^ a i * J i ^ t i * 2) ^ 2 ≤ ε * W i
  excl : n * α + n * Fintype.card ι * (ε / ζ + α * α * δ / ζ) ≤ τ
  hG : ∀ i, 1 + lam i * (n * P) ≤ G
  errs : c1 * (n * (#sh * (α * α * G ^ (#sh + 2) * δ)))
      + n ^ 2 * Fintype.card ι ^ 2 * (2 * P * Km * (α * α * δ))
      + n ^ 2 * ∑ i, W i * (2 * loss (Fintype.card V) α P δ η κ m) ≤ 1 / (8 * n)
  /-- losing marked parts of large total capacity is too expensive -/
  lossy : ∀ T ⊆ sh, ∑ i, a i ≤ ∑ i ∈ T, a i + d → 1 ≤ c1 * ∏ i ∈ T, (1 + lam i * (t i + 1))

namespace Arena
variable {n : ℕ} (A : Arena V ι n)

/-- Images, parts and current distributions. Only the first `j` images and parts matter. -/
structure St (V ι : Type*) (n : ℕ) where
  φ : Fin n → V
  part : Fin n → ι
  μ : Fin n → ι → V → ℝ

noncomputable def n1 (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) : ℕ :=
  ∑ z, if z.val < j ∧ A.E z y ∧ s.part z = i then 1 else 0
noncomputable def n2 (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) : ℕ :=
  ∑ z, if z.val < j ∧ A.E z y ∧ s.part z = i ∧ s.φ z ∈ A.C z y i then 1 else 0
def live (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) : Prop :=
  A.n1 j s y i < A.a i ∧ A.n2 j s y i ≤ A.t i
noncomputable def rem (j : ℕ) (y : Fin n) (i : ι) (v : V) : ℕ :=
  ∑ z : Fin n, if ¬ z.val < j ∧ A.E z y ∧ v ∈ A.C z y i then 1 else 0

/-- Expected number of marked predecessors in part `i`. -/
noncomputable def Bm (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) : ℝ :=
  ∑ z : Fin n, if A.E z y then
    (if z.val < j then ind (s.part z = i ∧ s.φ z ∈ A.C z y i) else ∑ v ∈ A.C z y i, s.μ z i v)
    else 0

noncomputable def aux (y : Fin n) (i : ι) (v : V) : ℝ :=
  A.base y i v * A.J i ^ #{z | A.E z y ∧ v ∈ A.C z y i}

/-- The auxiliary measure, changed by external stars only and never normalized. -/
noncomputable def nu (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) (v : V) : ℝ :=
  A.aux y i v * ∏ z : Fin n, if z.val < j ∧ A.E z y ∧ s.part z ≠ i
    then A.P * ind (A.R z y (s.φ z) v) else 1

/-- Expected wrong colour on the edge `yz` with stipulated parts. -/
noncomputable def Tm (j : ℕ) (s : St V ι n) (y z : Fin n) (i i' : ι) : ℝ :=
  if z.val < j then ind (s.part y = i ∧ s.part z = i' ∧ A.Bl y z (s.φ y) (s.φ z))
  else if y.val < j then ind (s.part y = i) * ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v)
  else A.P * ∑ u, s.μ y i u * ∑ v, s.μ z i' v * ind (A.Bl y z u v)

noncomputable def F (y z : Fin n) (i : ι) (u v : V) : ℝ := (1 - A.w y z i u v) / A.Km

noncomputable def P1 (j : ℕ) (s : St V ι n) : ℝ :=
  ∑ y : Fin n, if j ≤ y.val then ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) else 0
noncomputable def P2 (j : ℕ) (s : St V ι n) : ℝ :=
  ∑ y : Fin n, ∑ z : Fin n, if A.E y z then
    ∑ i, ∑ i', if i ≠ i' then A.Tm j s y z i i' else 0 else 0
noncomputable def P3 (j : ℕ) (s : St V ι n) : ℝ :=
  ∑ y : Fin n, ∑ z : Fin n, if A.E y z ∧ j ≤ y.val then
    ∑ i, A.W i * D (A.F y z i) (A.nu j s y i) (A.nu j s z i) else 0
noncomputable def pot (j : ℕ) (s : St V ι n) : ℝ := A.c1 * A.P1 j s + A.P2 j s + A.P3 j s

structure Inv (j : ℕ) (s : St V ι n) : Prop where
  pos : ∀ y i v, 0 ≤ s.μ y i v
  sum1 : ∀ y : Fin n, j ≤ y.val → ∀ i, A.live j s y i → ∑ v, s.μ y i v = 1
  dead : ∀ y : Fin n, j ≤ y.val → ∀ i, ¬ A.live j s y i → ∀ v, s.μ y i v = 0
  grow : ∀ y : Fin n, j ≤ y.val → ∀ i v, s.μ y i v * A.J i ^ A.rem j y i v
    ≤ A.q i ^ A.n1 j s y i * A.J i ^ A.n2 j s y i * (1 / (1 - A.ζ)) ^ j * A.nu j s y i v
  sup1 : ∀ y : Fin n, j ≤ y.val → ∀ i v, s.μ y i v ≠ 0 → ∀ z : Fin n, z.val < j → A.E z y →
    s.part z = i → A.w z y i (s.φ z) v ≠ 0
  sup2 : ∀ y : Fin n, j ≤ y.val → ∀ i v, s.μ y i v ≠ 0 → ∀ z : Fin n, z.val < j → A.E z y →
    s.part z ≠ i → A.R z y (s.φ z) v
  done1 : ∀ z y : Fin n, y.val < j → A.E z y → s.part z = s.part y →
    2 ≤ A.a (s.part y) ∧ A.w z y (s.part y) (s.φ z) (s.φ y) ≠ 0
  done2 : ∀ z y : Fin n, y.val < j → A.E z y → s.part z ≠ s.part y →
    A.R z y (s.φ z) (s.φ y)
  inj : ∀ z y : Fin n, z.val < j → y.val < j → s.φ z = s.φ y → z = y
  bound : A.pot j s ≤ 1 / 4 + j / (2 * n)

/-! ### Elementary consequences -/

lemma Km1 : 1 ≤ A.Km := A.hP.trans A.hKP
lemma c_pos : 0 < 1 / (1 - A.ζ) := by have := A.hζ1; have := A.hζ; positivity
lemma c_one : 1 ≤ 1 / (1 - A.ζ) := by
  have h1 := A.hζ1; have h2 := A.hζ
  rw [le_div_iff₀ (by linarith)]; linarith

lemma w_le_Km (z y : Fin n) (i : ι) (u v : V) : A.w z y i u v ≤ A.Km := by
  refine (A.w_le z y i u v).trans (le_trans ?_ (A.hKm i))
  have hJ := A.hJ i
  have hq := A.hq i
  have e : ∀ p : Prop, ∀ [Decidable p], (0:ℝ) ≤ (if p then A.J i else 1) ∧
      (if p then A.J i else 1) ≤ A.J i := by
    intro p _; split_ifs <;> constructor <;> linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left (e _).2 (by linarith)) (e _).2 (e _).1
    (by positivity)

lemma F_abs (y z : Fin n) (i : ι) (u v : V) : |A.F y z i u v| ≤ 1 := by
  have h := A.Km1
  rw [F, abs_div, abs_of_pos (by linarith : (0:ℝ) < A.Km), div_le_one (by linarith), abs_le]
  constructor <;> linarith [A.w0 y z i u v, A.w_le_Km y z i u v]

lemma aux_nonneg (y : Fin n) (i : ι) (v : V) : 0 ≤ A.aux y i v :=
  mul_nonneg (A.base0 _ _ _) (pow_nonneg (by linarith [A.hJ i]) _)

lemma nu_nonneg (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) (v : V) : 0 ≤ A.nu j s y i v := by
  refine mul_nonneg (A.aux_nonneg _ _ _) (prod_nonneg fun z _ => ?_)
  split_ifs
  · exact mul_nonneg (by linarith [A.hP]) (ind_nonneg _)
  · exact zero_le_one

lemma nu_le (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) (v : V) :
    A.nu j s y i v ≤ A.base y i v * A.J i ^ A.t i * A.P ^ A.d := by
  have hJ := A.hJ i
  have hP := A.hP
  have h1 : A.aux y i v ≤ A.base y i v * A.J i ^ A.t i := by
    by_cases h : A.base y i v = 0
    · simp [aux, h]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (A.marks y i v h)) (A.base0 _ _ _)
  have h2 : (∏ z : Fin n, if z.val < j ∧ A.E z y ∧ s.part z ≠ i
      then A.P * ind (A.R z y (s.φ z) v) else 1) ≤ A.P ^ A.d := by
    calc _ ≤ ∏ z : Fin n, if A.E z y then A.P else 1 := by
          refine prod_le_prod₀ (fun z _ => ?_) fun z _ => ?_
          · split_ifs
            · exact mul_nonneg (by linarith) (ind_nonneg _)
            · exact zero_le_one
          · split_ifs with h1 h2 h2
            · exact mul_le_of_le_one_right (by linarith) (ind_le_one _)
            · exact absurd h1.2.1 h2
            · exact hP
            · exact le_rfl
      _ = A.P ^ #{z | A.E z y} := by rw [prod_ite]; simp
      _ ≤ _ := pow_le_pow_right₀ hP (A.deg y)
  refine mul_le_mul h1 h2 (prod_nonneg fun z _ => ?_)
    (mul_nonneg (A.base0 _ _ _) (by positivity))
  split_ifs
  · exact mul_nonneg (by linarith) (ind_nonneg _)
  · exact zero_le_one

lemma gq_one (i : ι) : 1 ≤ A.q i ^ A.a i * A.J i ^ A.t i * 2 := by
  have h1 := one_le_pow₀ (A.hq i) (n := A.a i)
  have h2 := one_le_pow₀ (A.hJ i) (n := A.t i)
  nlinarith

lemma nu_atom (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) (v : V) : A.nu j s y i v ≤ A.α := by
  refine (A.nu_le j s y i v).trans (le_trans ?_ (A.atom y i v))
  refine le_mul_of_one_le_right ?_ (A.gq_one i)
  have := A.hJ i; have := A.hP; have := A.base0 y i v
  positivity

variable {A}

lemma Inv.le_nu {j : ℕ} {s : St V ι n} (h : A.Inv j s) (hj : j ≤ n) {y : Fin n}
    (hy : j ≤ y.val) (i : ι) (v : V) :
    s.μ y i v ≤ A.q i ^ A.a i * A.J i ^ A.t i * 2 * A.nu j s y i v := by
  have hν := A.nu_nonneg j s y i v
  by_cases hl : A.live j s y i
  · have hJ := A.hJ i
    have hq := A.hq i
    have g := h.grow y hy i v
    have r : 1 ≤ A.J i ^ A.rem j y i v := one_le_pow₀ hJ
    have c : (1 / (1 - A.ζ)) ^ j ≤ 2 := (pow_le_pow_right₀ A.c_one hj).trans A.norm2
    have c0 : 0 ≤ (1 / (1 - A.ζ)) ^ j := pow_nonneg A.c_pos.le _
    calc s.μ y i v ≤ s.μ y i v * A.J i ^ A.rem j y i v := le_mul_of_one_le_right (h.pos _ _ _) r
      _ ≤ _ := g
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hν
        refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ hq hl.1.le) (pow_le_pow_right₀ hJ hl.2)
          (by positivity) (by positivity)) c c0 (by positivity)
  · rw [h.dead y hy i hl v]
    exact mul_nonneg (by linarith [A.gq_one i]) hν

lemma Inv.atom {j : ℕ} {s : St V ι n} (h : A.Inv j s) (hj : j ≤ n) {y : Fin n}
    (hy : j ≤ y.val) (i : ι) (v : V) : s.μ y i v ≤ A.α := by
  refine (h.le_nu hj hy i v).trans (le_trans ?_ (A.atom y i v))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (A.nu_le j s y i v) (by linarith [A.gq_one i])

lemma Inv.sum_le {j : ℕ} {s : St V ι n} (h : A.Inv j s) {y : Fin n} (hy : j ≤ y.val) (i : ι) :
    ∑ v, s.μ y i v ≤ 1 := by
  by_cases hl : A.live j s y i
  · exact (h.sum1 y hy i hl).le
  · simp [h.dead y hy i hl]

lemma Tm_nonneg {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) (y z : Fin n) (i i' : ι) :
    0 ≤ A.Tm j s y z i i' := by
  unfold Tm
  split_ifs
  · exact ind_nonneg _
  · exact mul_nonneg (ind_nonneg _) (sum_nonneg fun v _ => mul_nonneg (h _ _ _) (ind_nonneg _))
  · exact mul_nonneg (by linarith [A.hP]) (sum_nonneg fun u _ => mul_nonneg (h _ _ _)
      (sum_nonneg fun v _ => mul_nonneg (h _ _ _) (ind_nonneg _)))

lemma Bm_nonneg {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) (y : Fin n) (i : ι) :
    0 ≤ A.Bm j s y i := by
  refine sum_nonneg fun z _ => ?_
  split_ifs
  · exact ind_nonneg _
  · exact sum_nonneg fun v _ => h _ _ _
  · exact le_rfl

lemma fac_one {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) (y : Fin n) (i : ι) :
    1 ≤ 1 + A.lam i * A.Bm j s y i := by
  linarith [mul_nonneg (A.hlam i) (Bm_nonneg (A := A) (j := j) h y i)]

lemma P1_nonneg {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) : 0 ≤ A.P1 j s := by
  refine sum_nonneg fun y _ => ?_
  split_ifs
  · exact prod_nonneg fun i _ => zero_le_one.trans (fac_one h y i)
  · exact le_rfl

lemma P2_nonneg {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) : 0 ≤ A.P2 j s := by
  refine sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
  split_ifs
  · refine sum_nonneg fun i _ => sum_nonneg fun i' _ => ?_
    split_ifs
    · exact Tm_nonneg h y z i i'
    · exact le_rfl
  · exact le_rfl

lemma P3_nonneg {j : ℕ} {s : St V ι n} : 0 ≤ A.P3 j s := by
  refine sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
  split_ifs
  · exact sum_nonneg fun i _ => mul_nonneg (A.hW i) (D_nonneg _ _ _)
  · exact le_rfl

lemma pot_nonneg {j : ℕ} {s : St V ι n} (h : ∀ y i v, 0 ≤ s.μ y i v) : 0 ≤ A.pot j s :=
  add_nonneg (add_nonneg (mul_nonneg A.hc1 (P1_nonneg h)) (P2_nonneg h)) P3_nonneg

/-- The potential is monotone in the distributions, up to the normalization factor. -/
lemma pot_mono {j : ℕ} {s s' : St V ι n} {c : ℝ} (hc : 1 ≤ c)
    (hφ : s'.φ = s.φ) (hp : s'.part = s.part) (h0 : ∀ y i v, 0 ≤ s'.μ y i v)
    (h : ∀ y i v, s'.μ y i v ≤ c * s.μ y i v) :
    A.pot j s' ≤ c ^ (#A.sh + 2) * A.pot j s := by
  have c0 : 0 ≤ c := by linarith
  have hs : ∀ y i v, 0 ≤ s.μ y i v := fun y i v => by
    have := (h0 y i v).trans (h y i v); exact nonneg_of_mul_nonneg_right this (by linarith)
  have hBm : ∀ y i, A.Bm j s' y i ≤ c * A.Bm j s y i := by
    intro y i
    rw [Bm, Bm, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [hφ, hp]
    split_ifs
    · exact le_mul_of_one_le_left (ind_nonneg _) hc
    · rw [mul_sum]; exact sum_le_sum fun v _ => h _ _ _
    · simp
  have c2 : c ^ 2 ≤ c ^ (#A.sh + 2) := pow_le_pow_right₀ hc (by omega)
  have cs : c ^ #A.sh ≤ c ^ (#A.sh + 2) := pow_le_pow_right₀ hc (by omega)
  have c3 : 1 ≤ c ^ (#A.sh + 2) := one_le_pow₀ hc
  have h1 : A.P1 j s' ≤ c ^ (#A.sh + 2) * A.P1 j s := by
    rw [P1, P1, mul_sum]
    refine sum_le_sum fun y _ => ?_
    split_ifs
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right cs
        (prod_nonneg fun i _ => zero_le_one.trans (fac_one hs y i)))
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => zero_le_one.trans (fac_one h0 y i)) fun i _ => ?_
      nlinarith [mul_le_mul_of_nonneg_left (hBm y i) (A.hlam i)]
    · simp
  have hT : ∀ y z i i', A.Tm j s' y z i i' ≤ c ^ 2 * A.Tm j s y z i i' := by
    intro y z i i'
    have c12 : c ≤ c ^ 2 := by nlinarith
    have in1 : ∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
        ∑ v, s'.μ z i' v * f v ≤ c * ∑ v, s.μ z i' v * f v := fun f hf => by
      rw [mul_sum]
      exact sum_le_sum fun v _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h _ _ _) (hf v)
    unfold Tm
    rw [hφ, hp]
    split_ifs
    · exact le_mul_of_one_le_left (ind_nonneg _) (by nlinarith)
    · have nn : 0 ≤ ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v) :=
        sum_nonneg fun v _ => mul_nonneg (hs _ _ _) (ind_nonneg _)
      calc _ ≤ ind (s.part y = i) * (c * ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v)) :=
            mul_le_mul_of_nonneg_left (in1 _ fun v => ind_nonneg _) (ind_nonneg _)
        _ = c * (ind (s.part y = i) * ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c12 (mul_nonneg (ind_nonneg _) nn)
    · have : ∑ u, s'.μ y i u * ∑ v, s'.μ z i' v * ind (A.Bl y z u v)
          ≤ c ^ 2 * ∑ u, s.μ y i u * ∑ v, s.μ z i' v * ind (A.Bl y z u v) := by
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        have nn : 0 ≤ ∑ v, s'.μ z i' v * ind (A.Bl y z u v) :=
          sum_nonneg fun v _ => mul_nonneg (h0 _ _ _) (ind_nonneg _)
        calc _ ≤ (c * s.μ y i u) * (c * ∑ v, s.μ z i' v * ind (A.Bl y z u v)) :=
              mul_le_mul (h _ _ _) (in1 _ fun v => ind_nonneg _) nn (mul_nonneg c0 (hs _ _ _))
          _ = _ := by ring
      calc _ ≤ A.P * (c ^ 2 * ∑ u, s.μ y i u * ∑ v, s.μ z i' v * ind (A.Bl y z u v)) :=
            mul_le_mul_of_nonneg_left this (by linarith [A.hP])
        _ = _ := by ring
  have h2 : A.P2 j s' ≤ c ^ (#A.sh + 2) * A.P2 j s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right c2 (P2_nonneg hs))
    rw [P2, P2, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    split_ifs
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun i' _ => ?_
      split_ifs
      · exact hT _ _ _ _
      · simp
    · simp
  have h3 : A.P3 j s' ≤ c ^ (#A.sh + 2) * A.P3 j s := by
    have : A.P3 j s' = A.P3 j s := by unfold P3 nu; rw [hφ, hp]
    rw [this]
    exact le_mul_of_one_le_left P3_nonneg c3
  unfold pot
  calc _ ≤ A.c1 * (c ^ (#A.sh + 2) * A.P1 j s) + c ^ (#A.sh + 2) * A.P2 j s
        + c ^ (#A.sh + 2) * A.P3 j s :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 A.hc1) h2) h3
    _ = _ := by ring

/-- A vertex always has an available part at its turn. -/
lemma Inv.exists_live {j : ℕ} {s : St V ι n} (h : A.Inv j s) (hj : j < n) :
    ∃ i, A.live j s ⟨j, hj⟩ i := by
  by_contra hcon
  push Not at hcon
  set y : Fin n := ⟨j, hj⟩
  let T : Finset ι := univ.filter fun i => A.t i < A.n2 j s y i
  have hTsh : T ⊆ A.sh := by
    intro i hi
    by_contra hsh
    have : A.n2 j s y i = 0 := by
      unfold n2
      exact sum_eq_zero fun z _ => by rw [ite_eq_right]; rintro ⟨-, -, -, h4⟩; simp [A.C_sh i hsh] at h4
    have := (mem_filter.mp hi).2
    omega
  have full : ∀ i, i ∉ T → A.a i ≤ A.n1 j s y i := by
    intro i hi
    by_contra hlt
    exact hcon i ⟨not_le.mp hlt, not_lt.mp fun h' => hi (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩
  have tot : ∑ i, A.n1 j s y i ≤ A.d := by
    unfold n1
    rw [sum_comm]
    calc _ ≤ ∑ z : Fin n, if A.E z y then 1 else 0 := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : z.val < j ∧ A.E z y
          · simp [hz.1, hz.2]
          · have : ∀ i, ¬ (z.val < j ∧ A.E z y ∧ s.part z = i) := fun i h => hz ⟨h.1, h.2.1⟩
            simp [this]
      _ = #{z | A.E z y} := by simp
      _ ≤ _ := A.deg y
  have cap : ∑ i, A.a i ≤ ∑ i ∈ T, A.a i + A.d := by
    rw [← sum_add_sum_compl T]
    refine Nat.add_le_add_left (le_trans (sum_le_sum fun i hi => full i (mem_compl.mp hi)) ?_) _
    exact (sum_le_sum_of_subset (subset_univ _)).trans tot
  have big := A.lossy T hTsh cap
  have hB : ∀ i ∈ T, 1 + A.lam i * (A.t i + 1) ≤ 1 + A.lam i * A.Bm j s y i := by
    intro i hi
    have h1 : (A.t i : ℝ) + 1 ≤ A.n2 j s y i := by exact_mod_cast (mem_filter.mp hi).2
    have h2 : (A.n2 j s y i : ℝ) ≤ A.Bm j s y i := by
      unfold n2 Bm
      push_cast
      refine sum_le_sum fun z _ => ?_
      by_cases hz : z.val < j ∧ A.E z y ∧ s.part z = i ∧ s.φ z ∈ A.C z y i
      · rw [ite_eq_left hz, ite_eq_left hz.2.1, ite_eq_left hz.1, ind_true hz.2.2]
      · rw [ite_eq_right hz]
        split_ifs
        · exact ind_nonneg _
        · exact sum_nonneg fun v _ => h.pos _ _ _
        · exact le_rfl
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) (A.hlam i)]
  have p1 : ∏ i ∈ T, (1 + A.lam i * (A.t i + 1)) ≤ ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) := by
    refine (prod_le_prod₀ (fun i _ => ?_) hB).trans ?_
    · have := A.hlam i; positivity
    · rw [← prod_sdiff hTsh]
      refine le_mul_of_one_le_left
        (prod_nonneg fun i _ => zero_le_one.trans (fac_one h.pos y i)) ?_
      have : ∏ _i ∈ A.sh \ T, (1:ℝ) ≤ ∏ i ∈ A.sh \ T, (1 + A.lam i * A.Bm j s y i) :=
        prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => fac_one h.pos y i
      simpa using this
  have p2 : ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) ≤ A.P1 j s := by
    unfold P1
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun y : Fin n =>
      if j ≤ y.val then ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) else 0) (fun y _ => ?_)
      (mem_univ y))
    · simp [y]
    · split_ifs
      · exact prod_nonneg fun i _ => zero_le_one.trans (fac_one h.pos y i)
      · exact le_rfl
  have p3 : 1 ≤ A.pot j s := by
    unfold pot
    have := mul_le_mul_of_nonneg_left (p1.trans p2) A.hc1
    linarith [P2_nonneg (A := A) (j := j) h.pos, P3_nonneg (A := A) (j := j) (s := s)]
  have p4 := h.bound
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : (j:ℝ) / (2 * n) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (j:ℝ) ≤ n := by exact_mod_cast hj.le
    linarith
  linarith

end Arena
end FoxLi
