import FoxLi.Cut

set_option linter.unusedSectionVars false

/-! Split trees, their weighted measures and defect potentials, and packings of sparse pairs. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Binary trees whose splits carry a colour. -/
inductive BT (α : Type*) where
  | leaf (a : α)
  | node (c : Bool) (l r : BT α)

/-- The uniform measure on a set. -/
noncomputable def unif (S : Finset V) (v : V) : ℝ := ind (v ∈ S) / S.card

lemma unif_nonneg (S : Finset V) (v : V) : 0 ≤ unif S v :=
  div_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

noncomputable def pair (μ φ : V → ℝ) : ℝ := ∑ v, μ v * φ v

lemma pair_unif (S : Finset V) (φ : V → ℝ) : pair (unif S) φ = (∑ v ∈ S, φ v) / S.card := by
  unfold pair unif
  rw [sum_div, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [show ∑ x ∈ univ.filter (fun x => ¬ x ∈ S), ind (x ∈ S) / (S.card : ℝ) * φ x = 0 from
    sum_eq_zero fun x hx => by rw [ind_false (mem_filter.mp hx).2]; simp, add_zero]
  have : univ.filter (· ∈ S) = S := by ext; simp
  rw [this]
  exact sum_congr rfl fun x hx => by rw [ind_true hx]; ring

lemma pair_mono {μ ν φ : V → ℝ} (φ0 : ∀ v, 0 ≤ φ v) (h : ∀ v, μ v ≤ ν v) :
    pair μ φ ≤ pair ν φ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (φ0 v)

noncomputable def cross (E : V → V → ℝ) (μ ν : V → ℝ) : ℝ := ∑ u, ∑ v, E u v * μ u * ν v

lemma cross_nonneg {E : V → V → ℝ} {μ ν : V → ℝ} (E0 : ∀ u v, 0 ≤ E u v) (μ0 : ∀ v, 0 ≤ μ v)
    (ν0 : ∀ v, 0 ≤ ν v) : 0 ≤ cross E μ ν :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (E0 u v) (μ0 u)) (ν0 v)

lemma cross_mono {E E' : V → V → ℝ} {μ μ' ν ν' : V → ℝ} {c : ℝ}
    (E0 : ∀ u v, 0 ≤ E u v) (hE : ∀ u v, E u v ≤ E' u v)
    (μ0 : ∀ v, 0 ≤ μ v) (ν0 : ∀ v, 0 ≤ ν v) (hc : 0 ≤ c)
    (hμ : ∀ v, μ v ≤ c * μ' v) (hν : ∀ v, ν v ≤ c * ν' v) :
    cross E μ ν ≤ c ^ 2 * cross E' μ' ν' := by
  unfold cross
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h1 : 0 ≤ c * μ' u := (μ0 u).trans (hμ u)
  calc _ ≤ E' u v * (c * μ' u) * (c * ν' v) :=
        mul_le_mul (mul_le_mul (hE u v) (hμ u) (μ0 u) ((E0 u v).trans (hE u v))) (hν v) (ν0 v)
          (mul_nonneg ((E0 u v).trans (hE u v)) h1)
    _ = _ := by ring

/-- Numerical parameters of the search. -/
structure Sp where
  b : ℕ
  h : ℕ
  /-- required coverage of a weak packing at each depth -/
  f : ℕ → ℝ
  /-- weight factor of a strong split, and coverage of a strong packing -/
  θ : ℝ
  gs : ℝ
  ω : ℝ
  /-- relative size of the tested sets -/
  ρ : ℕ → ℝ
  /-- density thresholds -/
  ϑs : ℝ
  ϑw : ℝ
  /-- charge of a split and bonus of a strong split -/
  ch : ℕ → ℝ
  bon : ℕ → ℝ
  sz : ℕ → ℕ → ℝ
  hb : b < h
  f0 : ∀ k, 0 < f k
  θ0 : 0 < θ
  gs0 : 0 < gs
  ω0 : 0 < ω
  ρ0 : ∀ k, 0 < ρ k
  ϑs0 : 0 ≤ ϑs
  ϑw0 : 0 ≤ ϑw
  ch0 : ∀ k, 0 ≤ ch k
  bon0 : ∀ k, 0 ≤ bon k
  sz0 : ∀ j k, 0 < sz j k
  hω : ∀ j k, j ≤ k → k ≤ max b j → ω ≤ ∏ i ∈ Ico j k, f i / 2
  hθ : 2 * θ ≤ ω * gs
  sz_weak : ∀ j k, j ≤ k → k < b → sz j (k+1) ≤ sz j k * ρ k
  sz_strong : ∀ j k, j ≤ k → k ≤ max b j → sz (j+1) (j+1) ≤ sz j k * ρ k
  bonus : ∀ j k, j ≤ k → k ≤ max b j → ∑ i ∈ Ico j (max b j), ch i + ch k ≤ ch j + bon j

abbrev WT (V : Type*) := BT (Finset V)
abbrev ST (V : Type*) := BT (WT V)

namespace Sp
variable (p : Sp)

/-- Measure of a weak tree with root at depth `k`. -/
noncomputable def mW : ℕ → WT V → V → ℝ
  | _, .leaf S, v => unif S v
  | k, .node _ l r, v => p.f k / 2 * (mW (k+1) l v + mW (k+1) r v)

/-- Measure of a strong tree with root at depth `j`. -/
noncomputable def mS : ℕ → ST V → V → ℝ
  | j, .leaf t, v => p.mW j t v
  | j, .node _ l r, v => p.θ * (mS (j+1) l v + mS (j+1) r v)

/-- Weighted defects across weak splits. `E c` counts edges not of colour `c`. -/
noncomputable def pW (E : Bool → V → V → ℝ) : ℕ → WT V → ℝ
  | _, .leaf _ => 0
  | k, .node c l r => pW E (k+1) l + pW E (k+1) r + cross (E c) (p.mW (k+1) l) (p.mW (k+1) r)

/-- Weighted defects, across strong splits with factor `x` and across weak splits with `y`. -/
noncomputable def pS (x y : ℝ) (E : Bool → V → V → ℝ) : ℕ → ST V → ℝ
  | j, .leaf t => y * p.pW E j t
  | j, .node c l r => pS x y E (j+1) l + pS x y E (j+1) r
      + x * cross (E c) (p.mS (j+1) l) (p.mS (j+1) r)

lemma mW_nonneg (t : WT V) : ∀ (k : ℕ) (v : V), 0 ≤ p.mW k t v := by
  induction t with
  | leaf S =>
    exact fun _ v => unif_nonneg S v
  | node c l r hl hr =>
    exact fun k v =>
      mul_nonneg (by linarith [p.f0 k]) (add_nonneg (hl _ v) (hr _ v))

lemma mS_nonneg (s : ST V) : ∀ (j : ℕ) (v : V), 0 ≤ p.mS j s v := by
  induction s with
  | leaf t =>
    exact fun j v => p.mW_nonneg t j v
  | node c l r hl hr =>
    exact fun k v => mul_nonneg p.θ0.le (add_nonneg (hl _ v) (hr _ v))

lemma pW_nonneg {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) (t : WT V) :
    ∀ k, 0 ≤ p.pW E k t := by
  induction t with
  | leaf S =>
    exact fun _ => le_rfl
  | node c l r hl hr =>
    exact fun k => add_nonneg (add_nonneg (hl _) (hr _))
      (cross_nonneg (E0 c) (p.mW_nonneg l _) (p.mW_nonneg r _))

lemma pS_nonneg {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) {E : Bool → V → V → ℝ}
    (E0 : ∀ c u v, 0 ≤ E c u v) (s : ST V) : ∀ j, 0 ≤ p.pS x y E j s := by
  induction s with
  | leaf t =>
    exact fun j => mul_nonneg y0 (p.pW_nonneg E0 t j)
  | node c l r hl hr =>
    exact fun k => add_nonneg (add_nonneg (hl _) (hr _))
      (mul_nonneg x0 (cross_nonneg (E0 c) (p.mS_nonneg l _) (p.mS_nonneg r _)))

/-- The potentials are linear in the edge weights. -/
lemma cross_sum {β : Type*} (B : Finset β) (E : β → V → V → ℝ) (μ ν : V → ℝ) :
    ∑ i ∈ B, cross (E i) μ ν = cross (fun u v => ∑ i ∈ B, E i u v) μ ν := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [sum_mul, sum_mul]

lemma pW_sum {β : Type*} (B : Finset β) (E : β → Bool → V → V → ℝ) (t : WT V) :
    ∀ k, ∑ i ∈ B, p.pW (E i) k t = p.pW (fun c u v => ∑ i ∈ B, E i c u v) k t := by
  induction t with
  | leaf S =>
    exact fun _ => by simp [pW]
  | node c l r hl hr =>
    exact fun k => by
      simp only [pW, sum_add_distrib, hl, hr, cross_sum]

lemma pS_sum {β : Type*} (B : Finset β) (x y : ℝ) (E : β → Bool → V → V → ℝ) (s : ST V) :
    ∀ j, ∑ i ∈ B, p.pS x y (E i) j s = p.pS x y (fun c u v => ∑ i ∈ B, E i c u v) j s := by
  induction s with
  | leaf t =>
    exact fun j => by simp only [pS, ← mul_sum, pW_sum]
  | node c l r hl hr =>
    exact fun k => by
      simp only [pS, sum_add_distrib, hl, hr, ← mul_sum, cross_sum]

/-- All leaves of a weak tree satisfy a predicate of the set and its depth. -/
def allW (P : Finset V → ℕ → Prop) : ℕ → WT V → Prop
  | k, .leaf S => P S k
  | k, .node _ l r => allW P (k+1) l ∧ allW P (k+1) r

def allS (P : ℕ → Finset V → ℕ → Prop) : ℕ → ST V → Prop
  | j, .leaf t => allW (P j) j t
  | j, .node _ l r => allS P (j+1) l ∧ allS P (j+1) r

/-- Intersect every leaf with `W`. -/
def resW (W : Finset V) : WT V → WT V
  | .leaf S => .leaf (S ∩ W)
  | .node c l r => .node c (resW W l) (resW W r)

def resS (W : Finset V) : ST V → ST V
  | .leaf t => .leaf (resW W t)
  | .node c l r => .node c (resS W l) (resS W r)

lemma unif_res {S W : Finset V} {c : ℝ} (hS : (0:ℝ) < S.card)
    (h : (S.card : ℝ) ≤ c * (S ∩ W).card) (v : V) : unif (S ∩ W) v ≤ c * unif S v := by
  have hc : 0 < c * (S ∩ W).card := hS.trans_le h
  have h1 : (0:ℝ) < (S ∩ W).card := by
    rcases (Nat.cast_nonneg (α := ℝ) (S ∩ W).card).eq_or_lt with e | e
    · rw [← e, mul_zero] at hc; exact absurd hc (lt_irrefl _)
    · exact e
  have c0 : 0 < c := by by_contra hn; nlinarith [not_lt.mp hn]
  unfold unif
  by_cases hv : v ∈ S ∩ W
  · rw [ind_true hv, ind_true (mem_inter.mp hv).1, div_le_iff₀ h1, mul_one_div, div_mul_eq_mul_div,
      le_div_iff₀ hS, one_mul]
    exact h
  · rw [ind_false hv, zero_div]
    exact mul_nonneg c0.le (div_nonneg (ind_nonneg _) (Nat.cast_nonneg _))

/-- The size condition used when intersecting with the vertex set of a child. -/
def Fits (W : Finset V) (c : ℝ) (S : Finset V) (_ : ℕ) : Prop :=
  (0:ℝ) < S.card ∧ (S.card : ℝ) ≤ c * (S ∩ W).card

lemma mW_res {W : Finset V} {c : ℝ} (t : WT V) :
    ∀ k, allW (Fits W c) k t → ∀ v, p.mW k (resW W t) v ≤ c * p.mW k t v := by
  induction t with
  | leaf S =>
    exact fun k h v => unif_res h.1 h.2 v
  | node d l r hl hr =>
    exact fun k h v => by
      have a := hl _ h.1 v
      have b := hr _ h.2 v
      have := p.f0 k
      simp only [resW, mW]
      calc _ ≤ p.f k / 2 * (c * p.mW (k+1) l v + c * p.mW (k+1) r v) :=
            mul_le_mul_of_nonneg_left (add_le_add a b) (by linarith)
        _ = _ := by ring

lemma mS_res {W : Finset V} {c : ℝ} (s : ST V) :
    ∀ j, allS (fun _ => Fits W c) j s → ∀ v, p.mS j (resS W s) v ≤ c * p.mS j s v := by
  induction s with
  | leaf t =>
    exact fun j h v => p.mW_res t j h v
  | node d l r hl hr =>
    exact fun k h v => by
      have a := hl _ h.1 v
      have b := hr _ h.2 v
      simp only [resS, mS]
      calc _ ≤ p.θ * (c * p.mS (k+1) l v + c * p.mS (k+1) r v) :=
            mul_le_mul_of_nonneg_left (add_le_add a b) p.θ0.le
        _ = _ := by ring

lemma pW_res {W : Finset V} {c : ℝ} (hc : 0 ≤ c) {E : Bool → V → V → ℝ}
    (E0 : ∀ c u v, 0 ≤ E c u v) (t : WT V) :
    ∀ k, allW (Fits W c) k t → p.pW E k (resW W t) ≤ c ^ 2 * p.pW E k t := by
  induction t with
  | leaf S =>
    exact fun k h => by simp [resW, pW]
  | node d l r hl hr =>
    exact fun k h => by
      have a := hl _ h.1
      have b := hr _ h.2
      have e := cross_mono (E0 d) (fun _ _ => le_rfl) (p.mW_nonneg (resW W l) (k+1))
        (p.mW_nonneg (resW W r) (k+1)) hc (p.mW_res l _ h.1) (p.mW_res r _ h.2)
      simp only [resW, pW]
      linarith

lemma pS_res {W : Finset V} {c x y : ℝ} (hc : 0 ≤ c) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) (s : ST V) :
    ∀ j, allS (fun _ => Fits W c) j s → p.pS x y E j (resS W s) ≤ c ^ 2 * p.pS x y E j s := by
  induction s with
  | leaf t =>
    exact fun j h => by
      have := mul_le_mul_of_nonneg_left (p.pW_res hc E0 t j h) y0
      simp only [resS, pS]; linarith
  | node d l r hl hr =>
    exact fun k h => by
      have a := hl _ h.1
      have b := hr _ h.2
      have e := mul_le_mul_of_nonneg_left (cross_mono (E0 d) (fun _ _ => le_rfl)
        (p.mS_nonneg (resS W l) (k+1)) (p.mS_nonneg (resS W r) (k+1)) hc (p.mS_res l _ h.1)
        (p.mS_res r _ h.2)) x0
      simp only [resS, pS]
      linarith

lemma pW_mono {E E' : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v)
    (h : ∀ c u v, E c u v ≤ E' c u v) (t : WT V) : ∀ k, p.pW E k t ≤ p.pW E' k t := by
  induction t with
  | leaf S =>
    exact fun _ => le_rfl
  | node d l r hl hr =>
    exact fun k => by
      have e := cross_mono (c := 1) (E0 d) (h d) (p.mW_nonneg l (k+1)) (p.mW_nonneg r (k+1))
        zero_le_one (fun v => (one_mul _).ge) (fun v => (one_mul _).ge)
      have := hl (k+1); have := hr (k+1)
      simp only [pW]; linarith

lemma pS_mono {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) {E E' : Bool → V → V → ℝ}
    (E0 : ∀ c u v, 0 ≤ E c u v) (h : ∀ c u v, E c u v ≤ E' c u v) (s : ST V) :
    ∀ j, p.pS x y E j s ≤ p.pS x y E' j s := by
  induction s with
  | leaf t =>
    exact fun j => mul_le_mul_of_nonneg_left (p.pW_mono E0 h t j) y0
  | node d l r hl hr =>
    exact fun k => by
      have e := mul_le_mul_of_nonneg_left (cross_mono (c := 1) (E0 d) (h d) (p.mS_nonneg l (k+1))
        (p.mS_nonneg r (k+1)) zero_le_one (fun v => (one_mul _).ge) (fun v => (one_mul _).ge)) x0
      have := hl (k+1); have := hr (k+1)
      simp only [pS]; linarith

end Sp

/-! ### Packings -/

/-- A packing of pairwise disjoint sparse pairs of `z`-sets in `S`, covering a `g`-fraction. -/
structure Pack (E : Bool → V → V → ℝ) (S : Finset V) (z : ℕ) (ϑ g : ℝ) where
  R : ℕ
  X : Fin R → Finset V
  Y : Fin R → Finset V
  c : Fin R → Bool
  R0 : 0 < R
  z0 : 0 < z
  XS : ∀ r, X r ⊆ S
  YS : ∀ r, Y r ⊆ S
  Xz : ∀ r, (X r).card = z
  Yz : ∀ r, (Y r).card = z
  once : ∀ v, (∑ r, (ind (v ∈ X r) + ind (v ∈ Y r))) ≤ 1
  thin : ∀ r, ∑ u ∈ X r, ∑ v ∈ Y r, E (c r) u v ≤ ϑ * z ^ 2
  cover : g * S.card ≤ 2 * R * z

/-- Some pair of a packing is no worse than the uniform measure on `S`. -/
lemma Pack.choose {E : Bool → V → V → ℝ} {S : Finset V} {z : ℕ} {ϑ g : ℝ}
    (P : Pack E S z ϑ g) (hS : 0 < S.card) {φ : V → ℝ} (φ0 : ∀ v, 0 ≤ φ v) :
    ∃ r, g / 2 * (pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ) ≤ pair (unif S) φ := by
  by_contra hcon
  push Not at hcon
  have hR : (0:ℝ) < P.R := by exact_mod_cast P.R0
  have hz : (0:ℝ) < z := by exact_mod_cast P.z0
  have hS' : (0:ℝ) < S.card := by exact_mod_cast hS
  haveI : Nonempty (Fin P.R) := ⟨⟨0, P.R0⟩⟩
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin P.R)) fun r _ => hcon r
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at lt
  have total : ∑ r, (pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ) ≤ (∑ v ∈ S, φ v) / z := by
    have e : ∀ r, pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ
        = (∑ v ∈ S, (ind (v ∈ P.X r) + ind (v ∈ P.Y r)) * φ v) / z := by
      intro r
      have g : ∀ T ⊆ S, ∑ v ∈ T, φ v = ∑ v ∈ S, ind (v ∈ T) * φ v := by
        intro T hT
        have : ∀ v, ind (v ∈ T) * φ v = if v ∈ T then φ v else 0 := fun v => by
          unfold ind; split_ifs <;> simp
        simp only [this, sum_ite_mem, inter_eq_right.mpr hT]
      rw [pair_unif, pair_unif, P.Xz, P.Yz, g _ (P.XS r), g _ (P.YS r), ← add_div,
        ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun v _ => by ring
    simp only [e, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ hz.le
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (φ0 v) (P.once v)
  rw [pair_unif] at lt
  have F0 : 0 ≤ ∑ v ∈ S, φ v := sum_nonneg fun v _ => φ0 v
  by_cases hg : 0 ≤ g
  · have a : g / 2 * ∑ r, (pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ)
        ≤ g / 2 * ((∑ v ∈ S, φ v) / z) := mul_le_mul_of_nonneg_left total (by linarith)
    have b : g / 2 * ((∑ v ∈ S, φ v) / z) ≤ P.R * ((∑ v ∈ S, φ v) / S.card) := by
      rw [div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hS']
      nlinarith [mul_le_mul_of_nonneg_left P.cover F0]
    linarith
  · have a : 0 ≤ ∑ r, (pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ) :=
      sum_nonneg fun r _ => add_nonneg
        (sum_nonneg fun v _ => mul_nonneg (unif_nonneg _ _) (φ0 v))
        (sum_nonneg fun v _ => mul_nonneg (unif_nonneg _ _) (φ0 v))
    have b : g / 2 * ∑ r, (pair (unif (P.X r)) φ + pair (unif (P.Y r)) φ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hg]) a
    have : 0 ≤ (P.R:ℝ) * ((∑ v ∈ S, φ v) / S.card) := by positivity
    linarith

/-- Two disjoint `z`-sets with few edges of one kind. -/
def Thin (E : Bool → V → V → ℝ) (z : ℕ) (ϑ : ℝ) (X Y : Finset V) : Prop :=
  X.card = z ∧ Y.card = z ∧ Disjoint X Y ∧ ∃ c, ∑ u ∈ X, ∑ v ∈ Y, E c u v ≤ ϑ * z ^ 2

/-- Either there is a packing with the required coverage, or a small set meets all thin pairs. -/
lemma pack_or_cover (E : Bool → V → V → ℝ) (S : Finset V) {z : ℕ} (hz : 0 < z) (ϑ : ℝ) {g : ℝ}
    (hg : 0 < g) (hS : 0 < S.card) :
    Nonempty (Pack E S z ϑ g) ∨ ∃ C ⊆ S, (C.card : ℝ) ≤ g * S.card ∧
      ∀ X Y, X ⊆ S \ C → Y ⊆ S \ C → ¬ Thin E z ϑ X Y := by
  -- partial packings with `R` pairs
  let Q : ℕ → Prop := fun R => ∃ (X Y : Fin R → Finset V) (c : Fin R → Bool),
    (∀ r, X r ⊆ S) ∧ (∀ r, Y r ⊆ S) ∧ (∀ r, (X r).card = z) ∧ (∀ r, (Y r).card = z) ∧
    (∀ v, (∑ r, (ind (v ∈ X r) + ind (v ∈ Y r))) ≤ 1) ∧
    (∀ r, ∑ u ∈ X r, ∑ v ∈ Y r, E (c r) u v ≤ ϑ * z ^ 2)
  have Qcard : ∀ R (X Y : Fin R → Finset V), (∀ r, X r ⊆ S) → (∀ r, Y r ⊆ S) →
      (∀ r, (X r).card = z) → (∀ r, (Y r).card = z) →
      (∀ v, (∑ r, (ind (v ∈ X r) + ind (v ∈ Y r))) ≤ 1) →
      ((univ.biUnion fun r => X r ∪ Y r).card : ℝ) ≤ 2 * R * z ∧ 2 * R * z ≤ (S.card : ℝ) := by
    intro R X Y hX hY cX cY h1
    constructor
    · have : (univ.biUnion fun r => X r ∪ Y r).card ≤ ∑ r : Fin R, 2 * z := by
        refine card_biUnion_le.trans (sum_le_sum fun r _ => ?_)
        have := card_union_le (X r) (Y r)
        rw [cX, cY] at this; omega
      have : (univ.biUnion fun r => X r ∪ Y r).card ≤ R * (2 * z) := by simpa using this
      calc _ ≤ ((R * (2 * z) : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    · have e : (2 * R * z : ℝ) = ∑ v ∈ S, ∑ r, (ind (v ∈ X r) + ind (v ∈ Y r)) := by
        rw [sum_comm]
        have g : ∀ T ⊆ S, ∑ v ∈ S, ind (v ∈ T) = (T.card : ℝ) := by
          intro T hT
          have : ∀ v, ind (v ∈ T) = if v ∈ T then (1:ℝ) else 0 := fun v => by
            unfold ind; split_ifs <;> rfl
          simp only [this, sum_ite_mem, inter_eq_right.mpr hT, sum_const, nsmul_eq_mul, mul_one]
        have : ∀ r, ∑ v ∈ S, (ind (v ∈ X r) + ind (v ∈ Y r)) = 2 * z := by
          intro r
          rw [sum_add_distrib, g _ (hX r), g _ (hY r), cX, cY]; ring
        simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [e]
      calc _ ≤ ∑ v ∈ S, (1:ℝ) := sum_le_sum fun v _ => h1 v
        _ = _ := by simp
  have Q0 : Q 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun r => r.elim0, fun r => r.elim0,
    fun r => r.elim0, fun r => r.elim0, fun v => by simp, fun r => r.elim0⟩
  have Qb : ∀ R, Q R → R ≤ S.card := by
    rintro R ⟨X, Y, c, h1, h2, h3, h4, h5, -⟩
    have := (Qcard R X Y h1 h2 h3 h4 h5).2
    have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
    have : (R:ℝ) ≤ S.card := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
    exact_mod_cast this
  let R := Nat.findGreatest Q S.card
  have hR : Q R := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) Q0
  obtain ⟨X, Y, c, h1, h2, h3, h4, h5, h6⟩ := hR
  by_cases hc : g * S.card ≤ 2 * R * z
  · have R0 : 0 < R := by
      rcases Nat.eq_zero_or_pos R with e | e
      · rw [e] at hc
        have : (0:ℝ) < g * S.card := mul_pos hg (by exact_mod_cast hS)
        simp at hc; linarith
      · exact e
    exact Or.inl ⟨⟨R, X, Y, c, R0, hz, h1, h2, h3, h4, h5, h6, hc⟩⟩
  · refine Or.inr ⟨univ.biUnion fun r => X r ∪ Y r, ?_, ?_, ?_⟩
    · exact biUnion_subset.mpr fun r _ => union_subset (h1 r) (h2 r)
    · exact (Qcard R X Y h1 h2 h3 h4 h5).1.trans (not_le.mp hc).le
    · rintro X' Y' hX' hY' ⟨k1, k2, k3, c', k4⟩
      have out : ∀ T, T ⊆ S \ (univ.biUnion fun r => X r ∪ Y r) → ∀ v ∈ T, ∀ r,
          v ∉ X r ∧ v ∉ Y r := by
        intro T hT v hv r
        have := (mem_sdiff.mp (hT hv)).2
        simp only [mem_biUnion, mem_univ, true_and, mem_union, not_exists, not_or] at this
        exact this r
      have big : Q (R+1) := by
        refine ⟨Fin.snoc X X', Fin.snoc Y Y', Fin.snoc c c', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r; refine Fin.lastCases ?_ (fun i => ?_) r
          · simpa using hX'.trans sdiff_subset
          · simpa using h1 i
        · intro r; refine Fin.lastCases ?_ (fun i => ?_) r
          · simpa using hY'.trans sdiff_subset
          · simpa using h2 i
        · intro r; refine Fin.lastCases ?_ (fun i => ?_) r
          · simpa using k1
          · simpa using h3 i
        · intro r; refine Fin.lastCases ?_ (fun i => ?_) r
          · simpa using k2
          · simpa using h4 i
        · intro v
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          by_cases hv : v ∈ X' ∨ v ∈ Y'
          · have z0 : ∑ r, (ind (v ∈ X r) + ind (v ∈ Y r)) = 0 := by
              refine sum_eq_zero fun r _ => ?_
              have := hv.elim (fun hv => out X' hX' v hv r) (fun hv => out Y' hY' v hv r)
              rw [ind_false this.1, ind_false this.2, add_zero]
            rw [z0, zero_add]
            by_cases hx : v ∈ X'
            · rw [ind_true hx, ind_false (disjoint_left.mp k3 hx)]; norm_num
            · rw [ind_false hx]; linarith [ind_le_one (v ∈ Y')]
          · push Not at hv
            rw [ind_false hv.1, ind_false hv.2]; linarith [h5 v]
        · intro r; refine Fin.lastCases ?_ (fun i => ?_) r
          · simpa using k4
          · simpa using h6 i
      have := Nat.le_findGreatest (Qb _ big) big
      omega

end FoxLi
