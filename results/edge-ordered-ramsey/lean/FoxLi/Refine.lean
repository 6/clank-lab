import FoxLi.Tree

set_option linter.unusedSectionVars false

/-! One refinement of a split tree along the sparse pairs found in one bin. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Sp
variable (p : Sp)

def dW : ℕ → WT V → Prop
  | _, .leaf _ => True
  | k, .node _ l r => k < p.b ∧ dW (k+1) l ∧ dW (k+1) r

def dS : ℕ → ST V → Prop
  | j, .leaf t => j ≤ p.h ∧ p.dW j t
  | j, .node _ l r => dS (j+1) l ∧ dS (j+1) r

/-- Average over the leaves, a leaf at relative depth `k` having weight `2^{-k}`. -/
noncomputable def avW (F : Finset V → ℕ → ℝ) : ℕ → WT V → ℝ
  | k, .leaf S => F S k
  | k, .node _ l r => (avW F (k+1) l + avW F (k+1) r) / 2

noncomputable def avS (F : Finset V → ℕ → ℝ) : ℕ → ST V → ℝ
  | j, .leaf t => avW F j t
  | j, .node _ l r => (avS F (j+1) l + avS F (j+1) r) / 2

/-- Progress. -/
noncomputable def gW : ℕ → WT V → ℝ
  | _, .leaf _ => 0
  | k, .node _ l r => p.ch k + (gW (k+1) l + gW (k+1) r) / 2

noncomputable def gS : ℕ → ST V → ℝ
  | j, .leaf t => p.gW j t
  | j, .node _ l r => p.ch j + p.bon j + (gS (j+1) l + gS (j+1) r) / 2

/-- Charge of a set of flagged leaves. -/
noncomputable def flag (B : Finset V → ℕ → Prop) (S : Finset V) (k : ℕ) : ℝ := ind (B S k) * p.ch k

/-- Size condition with a common scale, inside an ambient set. -/
def Big (U : Finset V) (g : ℝ) (j : ℕ) (S : Finset V) (k : ℕ) : Prop :=
  g * p.sz j k ≤ S.card ∧ S ⊆ U

noncomputable def tz (S : Finset V) (k : ℕ) : ℕ := ⌈S.card * p.ρ k⌉₊

lemma tz_ge (S : Finset V) (k : ℕ) : S.card * p.ρ k ≤ p.tz S k := Nat.le_ceil _

lemma cross_left (E : V → V → ℝ) (μ ν : V → ℝ) :
    cross E μ ν = pair μ fun u => ∑ v, E u v * ν v := by
  unfold cross pair
  exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma cross_right (E : V → V → ℝ) (μ ν : V → ℝ) :
    cross E μ ν = pair ν fun v => ∑ u, E u v * μ u := by
  unfold cross pair
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma pair_add (μ φ ψ : V → ℝ) : pair μ (fun v => φ v + ψ v) = pair μ φ + pair μ ψ := by
  unfold pair; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

lemma pair_smul (μ φ : V → ℝ) (c : ℝ) : pair μ (fun v => c * φ v) = c * pair μ φ := by
  unfold pair; rw [mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma pair_comb (μ ν φ : V → ℝ) (c : ℝ) :
    pair (fun v => c * (μ v + ν v)) φ = c * pair μ φ + c * pair ν φ := by
  unfold pair; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

lemma pair_nonneg {μ φ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (h' : ∀ v, 0 ≤ φ v) : 0 ≤ pair μ φ :=
  sum_nonneg fun v _ => mul_nonneg (h v) (h' v)

lemma cross_unif {E : V → V → ℝ} {X Y : Finset V} {z : ℕ} {ϑ : ℝ} (hz : 0 < z)
    (hX : X.card = z) (hY : Y.card = z) (h : ∑ u ∈ X, ∑ v ∈ Y, E u v ≤ ϑ * z ^ 2) :
    cross E (unif X) (unif Y) ≤ ϑ := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have : cross E (unif X) (unif Y) = (∑ u ∈ X, ∑ v ∈ Y, E u v) / z / z := by
    rw [cross_left, pair_unif, hX, sum_div, sum_div, sum_div]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    have := pair_unif Y (fun v => E u v)
    rw [hY] at this
    rw [← this]; unfold pair
    exact sum_congr rfl fun v _ => by ring
  rw [this, div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The common shape of the two-child step. -/
lemma two_step {E : V → V → ℝ} (E0 : ∀ u v, 0 ≤ E u v) {ml mr φ : V → ℝ} {c x : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (φ0 : ∀ v, 0 ≤ φ v) (mr0 : ∀ v, 0 ≤ mr v)
    {Pl Pr κ : ℝ} {A : Type*} (QA : A → Prop) (PA : A → ℝ) (mA : A → V → ℝ)
    (mA0 : ∀ a v, 0 ≤ mA a v)
    (hl : ∀ ψ : V → ℝ, (∀ v, 0 ≤ ψ v) → ∃ a, QA a ∧ PA a + pair (mA a) ψ ≤ Pl + pair ml ψ + κ)
    {B : Type*} (QB : B → Prop) (PB : B → ℝ) (mB : B → V → ℝ)
    (hr : ∀ ψ : V → ℝ, (∀ v, 0 ≤ ψ v) → ∃ a, QB a ∧ PB a + pair (mB a) ψ ≤ Pr + pair mr ψ + κ) :
    ∃ a b, QA a ∧ QB b ∧ PA a + PB b + x * cross E (mA a) (mB b)
        + pair (fun v => c * (mA a v + mB b v)) φ
      ≤ Pl + Pr + x * cross E ml mr + pair (fun v => c * (ml v + mr v)) φ + 2 * κ := by
  obtain ⟨a, qa, ha⟩ := hl (fun u => c * φ u + x * ∑ v, E u v * mr v) fun u =>
    add_nonneg (mul_nonneg hc (φ0 u))
      (mul_nonneg hx (sum_nonneg fun v _ => mul_nonneg (E0 u v) (mr0 v)))
  obtain ⟨b, qb, hb⟩ := hr (fun v => c * φ v + x * ∑ u, E u v * mA a u) fun v =>
    add_nonneg (mul_nonneg hc (φ0 v))
      (mul_nonneg hx (sum_nonneg fun u _ => mul_nonneg (E0 u v) (mA0 a u)))
  refine ⟨a, b, qa, qb, ?_⟩
  rw [pair_add, pair_add, pair_smul, pair_smul, pair_smul, pair_smul, ← cross_left,
    ← cross_left] at ha
  rw [pair_add, pair_add, pair_smul, pair_smul, pair_smul, pair_smul, ← cross_right,
    ← cross_right] at hb
  rw [pair_comb, pair_comb]
  linarith

variable {p}

lemma tz_pos {S : Finset V} (hS : (0:ℝ) < S.card) (k : ℕ) : 0 < p.tz S k :=
  Nat.ceil_pos.mpr (mul_pos hS (p.ρ0 k))

lemma Big.pos {U : Finset V} {g : ℝ} (hg : 0 < g) {j k : ℕ} {S : Finset V}
    (h : p.Big U g j S k) : (0:ℝ) < S.card := (mul_pos hg (p.sz0 j k)).trans_le h.1

theorem refineW {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) {U : Finset V} {g : ℝ}
    (hg : 0 < g) {B : Finset V → ℕ → Prop} {j : ℕ}
    (hB : ∀ S k, B S k → k < p.b ∧ Nonempty (Pack E S (p.tz S k) p.ϑw (p.f k))) (t : WT V) :
    ∀ k, j ≤ k → p.dW k t → allW (p.Big U g j) k t → ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) →
    ∃ t', (p.dW k t' ∧ allW (p.Big U g j) k t' ∧ p.gW k t + avW (p.flag B) k t ≤ p.gW k t') ∧
      p.pW E k t' + pair (p.mW k t') φ ≤ p.pW E k t + pair (p.mW k t) φ + 2 ^ (p.b - k) * p.ϑw := by
  induction t with
  | leaf S =>
    intro k hjk _ hbig φ φ0
    have ϑ0 := p.ϑw0
    by_cases h : B S k
    · obtain ⟨hk, ⟨P⟩⟩ := hB S k h
      have hS : (0:ℝ) < S.card := Big.pos hg hbig
      obtain ⟨r, hr⟩ := P.choose (by exact_mod_cast hS) φ0
      refine ⟨.node (P.c r) (.leaf (P.X r)) (.leaf (P.Y r)), ⟨⟨hk, trivial, trivial⟩, ?_, ?_⟩, ?_⟩
      · have e : g * p.sz j (k+1) ≤ p.tz S k := by
          refine le_trans ?_ (p.tz_ge S k)
          have := p.sz_weak j k hjk hk
          have h1 := mul_le_mul_of_nonneg_right hbig.1 (p.ρ0 k).le
          nlinarith
        exact ⟨⟨by rw [P.Xz]; exact e, (P.XS r).trans hbig.2⟩,
          ⟨by rw [P.Yz]; exact e, (P.YS r).trans hbig.2⟩⟩
      · simp [gW, avW, flag, ind_true h]
      · have e1 := cross_unif P.z0 (P.Xz r) (P.Yz r) (P.thin r)
        have e2 : p.ϑw ≤ 2 ^ (p.b - k) * p.ϑw := le_mul_of_one_le_left ϑ0 (one_le_pow₀ one_le_two)
        have e3 : pair (p.mW k (.node (P.c r) (.leaf (P.X r)) (.leaf (P.Y r)))) φ
            = p.f k / 2 * pair (unif (P.X r)) φ + p.f k / 2 * pair (unif (P.Y r)) φ :=
          pair_comb _ _ _ _
        rw [e3]
        have e4 : pair (p.mW k (.leaf S)) φ = pair (unif S) φ := rfl
        rw [e4]
        simp only [pW]
        have : cross (E (P.c r)) (p.mW (k+1) (.leaf (P.X r))) (p.mW (k+1) (.leaf (P.Y r)))
            = cross (E (P.c r)) (unif (P.X r)) (unif (P.Y r)) := rfl
        rw [this]; linarith
    · refine ⟨.leaf S, ⟨trivial, hbig, ?_⟩, ?_⟩
      · simp [gW, avW, flag, ind_false h]
      · have : 0 ≤ 2 ^ (p.b - k) * p.ϑw := by positivity
        linarith
  | node c l r hl hr =>
    intro k hjk hd hbig φ φ0
    obtain ⟨hk, d1, d2⟩ := hd
    obtain ⟨a, b, qa, qb, hab⟩ := two_step (E0 c) (c := p.f k / 2) (x := 1)
      (by linarith [p.f0 k]) zero_le_one φ0 (p.mW_nonneg r (k+1))
      (κ := 2 ^ (p.b - (k+1)) * p.ϑw)
      _ (fun t => p.pW E (k+1) t) (fun t => p.mW (k+1) t) (fun t v => p.mW_nonneg t _ v)
      (hl (k+1) (by omega) d1 hbig.1) _ (fun t => p.pW E (k+1) t) (fun t => p.mW (k+1) t)
      (hr (k+1) (by omega) d2 hbig.2)
    refine ⟨.node c a b, ⟨⟨hk, qa.1, qb.1⟩, ⟨qa.2.1, qb.2.1⟩, ?_⟩, ?_⟩
    · have := qa.2.2; have := qb.2.2
      simp only [gW, avW]; linarith
    · have e : (2:ℝ) ^ (p.b - k) = 2 * 2 ^ (p.b - (k+1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      have e3 : ∀ s t : WT V, p.mW k (.node c s t) = fun v => p.f k / 2 * (p.mW (k+1) s v + p.mW (k+1) t v) :=
        fun _ _ => rfl
      simp only [pW, e3]
      linarith

lemma gW_le (t : WT V) : ∀ k, p.dW k t → p.gW k t ≤ ∑ i ∈ Ico k (max p.b k), p.ch i := by
  induction t with
  | leaf S => exact fun k _ => sum_nonneg fun i _ => p.ch0 i
  | node c l r hl hr =>
    intro k h
    have h1 := hl _ h.2.1
    have h2 := hr _ h.2.2
    have hk := h.1
    rw [max_eq_left (by omega)] at h1 h2 ⊢
    rw [sum_eq_sum_Ico_succ_bot hk]
    simp only [gW]; linarith

lemma avW_le {F : Finset V → ℕ → ℝ} {M : ℝ} (t : WT V) :
    ∀ k, p.dW k t → (∀ S k', k ≤ k' → k' ≤ max p.b k → F S k' ≤ M) → avW F k t ≤ M := by
  induction t with
  | leaf S => exact fun k _ h => h S k le_rfl (le_max_right _ _)
  | node c l r hl hr =>
    intro k h hF
    have hk := h.1
    have g : ∀ S k', k + 1 ≤ k' → k' ≤ max p.b (k+1) → F S k' ≤ M := fun S k' h1 h2 =>
      hF S k' (by omega) (by omega)
    have h1 := hl _ h.2.1 g
    have h2 := hr _ h.2.2 g
    simp only [avW]; linarith

/-- A flagged leaf carries at least a fixed share of the measure. -/
lemma exists_leaf {P Q : Finset V → ℕ → Prop} (t : WT V) :
    ∀ k, p.dW k t → allW P k t → ¬ allW Q k t → ∃ S k', k ≤ k' ∧ k' ≤ max p.b k ∧ P S k' ∧ ¬ Q S k' ∧
      ∀ v, (∏ i ∈ Ico k k', p.f i / 2) * unif S v ≤ p.mW k t v := by
  induction t with
  | leaf S => exact fun k _ hP hQ => ⟨S, k, le_rfl, le_max_right _ _, hP, hQ, fun v => by simp [mW]⟩
  | node c l r hl hr =>
    intro k h hP hQ
    have hk := h.1
    have hf := p.f0 k
    have : ¬ allW Q (k+1) l ∨ ¬ allW Q (k+1) r := by
      by_contra hc; push Not at hc; exact hQ hc
    have fin : ∀ s, (∀ v, p.mW (k+1) s v ≤ p.mW (k+1) l v + p.mW (k+1) r v) →
        (∃ S k', k + 1 ≤ k' ∧ k' ≤ max p.b (k+1) ∧ P S k' ∧ ¬ Q S k' ∧
          ∀ v, (∏ i ∈ Ico (k+1) k', p.f i / 2) * unif S v ≤ p.mW (k+1) s v) →
        ∃ S k', k ≤ k' ∧ k' ≤ max p.b k ∧ P S k' ∧ ¬ Q S k' ∧
          ∀ v, (∏ i ∈ Ico k k', p.f i / 2) * unif S v ≤ p.mW k (.node c l r) v := by
      rintro s hs ⟨S, k', h1, h2, h3, h4, h5⟩
      refine ⟨S, k', by omega, by omega, h3, h4, fun v => ?_⟩
      rw [prod_eq_prod_Ico_succ_bot (by omega), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h5 v).trans (hs v)) (by linarith)
    rcases this with q | q
    · exact fin l (fun v => by linarith [p.mW_nonneg r (k+1) v]) (hl _ h.2.1 hP.1 q)
    · exact fin r (fun v => by linarith [p.mW_nonneg l (k+1) v]) (hr _ h.2.2 hP.2 q)

lemma avW_congr {F G : Finset V → ℕ → ℝ} {Q : Finset V → ℕ → Prop} (h : ∀ S k, Q S k → F S k = G S k)
    (t : WT V) : ∀ k, allW Q k t → avW F k t = avW G k t := by
  induction t with
  | leaf S => exact fun k hQ => h _ _ hQ
  | node c l r hl hr => exact fun k hQ => by simp only [avW]; rw [hl _ hQ.1, hr _ hQ.2]

theorem refineS {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) {U : Finset V} {g x y cost : ℝ}
    (hg : 0 < g) (hx : 0 ≤ x) (hy : 0 < y) {Bs Bw : Finset V → ℕ → Prop}
    (hs : ∀ S k, Bs S k → k < p.h ∧ Nonempty (Pack E S (p.tz S k) p.ϑs p.gs))
    (hw : ∀ S k, Bw S k → k < p.b ∧ Nonempty (Pack E S (p.tz S k) p.ϑw (p.f k)))
    (c1 : x * p.ϑs ≤ cost) (c2 : y * (2 ^ p.b * p.ϑw) ≤ cost) (s : ST V) :
    ∀ j, p.dS j s → allS (p.Big U g) j s → ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) →
    ∃ s', (p.dS j s' ∧ allS (p.Big U g) j s' ∧
        p.gS j s + avS (p.flag fun S k => Bs S k ∨ Bw S k) j s ≤ p.gS j s') ∧
      p.pS x y E j s' + pair (p.mS j s') φ
        ≤ p.pS x y E j s + pair (p.mS j s) φ + 2 ^ (p.h - j) * cost := by
  have cost0 : 0 ≤ cost := (mul_nonneg hx p.ϑs0).trans c1
  induction s with
  | leaf t =>
    intro j hd hbig φ φ0
    have one : cost ≤ 2 ^ (p.h - j) * cost := le_mul_of_one_le_left cost0 (one_le_pow₀ one_le_two)
    by_cases h : allW (fun S k => ¬ Bs S k) j t
    · obtain ⟨t', ⟨q1, q2, q3⟩, q4⟩ := refineW E0 hg hw t j le_rfl hd.2 hbig (fun v => φ v / y)
        fun v => div_nonneg (φ0 v) hy.le
      refine ⟨.leaf t', ⟨⟨hd.1, q1⟩, q2, ?_⟩, ?_⟩
      · have : avW (p.flag fun S k => Bs S k ∨ Bw S k) j t = avW (p.flag Bw) j t :=
          avW_congr (Q := fun S k => ¬ Bs S k) (fun S k hk => by simp [flag, hk]) t j h
        simp only [gS, avS]; rw [this]; exact q3
      · have e : ∀ μ : V → ℝ, y * pair μ (fun v => φ v / y) = pair μ φ := by
          intro μ; rw [← pair_smul]; congr 1; ext v; field_simp
        have := mul_le_mul_of_nonneg_left q4 hy.le
        rw [mul_add, mul_add, mul_add, e, e] at this
        have e2 : y * (2 ^ (p.b - j) * p.ϑw) ≤ cost := by
          refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ p.ϑw0) hy.le) c2
          exact pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
        have e3 : ∀ t : WT V, p.mS j (.leaf t) = p.mW j t := fun _ => rfl
        simp only [pS, e3]; linarith
    · obtain ⟨S, k, h1, h2, h3, h4, h5⟩ := exists_leaf t j hd.2 hbig h
      obtain ⟨hk, ⟨P⟩⟩ := hs S k (not_not.mp h4)
      have hS : (0:ℝ) < S.card := Big.pos hg h3
      obtain ⟨r, hr⟩ := P.choose (by exact_mod_cast hS) φ0
      refine ⟨.node (P.c r) (.leaf (.leaf (P.X r))) (.leaf (.leaf (P.Y r))),
        ⟨⟨⟨by omega, trivial⟩, ⟨by omega, trivial⟩⟩, ?_, ?_⟩, ?_⟩
      · have e : g * p.sz (j+1) (j+1) ≤ p.tz S k := by
          refine le_trans ?_ (p.tz_ge S k)
          have := p.sz_strong j k h1 h2
          have h1 := mul_le_mul_of_nonneg_right h3.1 (p.ρ0 k).le
          nlinarith
        exact ⟨⟨by rw [P.Xz]; exact e, (P.XS r).trans h3.2⟩,
          ⟨by rw [P.Yz]; exact e, (P.YS r).trans h3.2⟩⟩
      · have a1 := gW_le t j hd.2
        have a2 : avW (p.flag fun S k => Bs S k ∨ Bw S k) j t
            ≤ p.ch j + p.bon j - ∑ i ∈ Ico j (max p.b j), p.ch i := by
          refine avW_le t j hd.2 fun S k' k1 k2 => ?_
          have := p.bonus j k' k1 k2
          have : p.flag (fun S k => Bs S k ∨ Bw S k) S k' ≤ p.ch k' :=
            mul_le_of_le_one_left (p.ch0 _) (ind_le_one _)
          linarith
        simp only [gS, avS, gW]; linarith
      · have e1 := mul_le_mul_of_nonneg_left (cross_unif P.z0 (P.Xz r) (P.Yz r) (P.thin r)) hx
        have e3 : pair (p.mS j (.node (P.c r) (.leaf (.leaf (P.X r))) (.leaf (.leaf (P.Y r))))) φ
            = p.θ * pair (unif (P.X r)) φ + p.θ * pair (unif (P.Y r)) φ :=
          pair_comb _ _ _ _
        have e4 : p.ω * pair (unif S) φ ≤ pair (p.mS j (.leaf t)) φ := by
          have : p.ω * pair (unif S) φ = pair (fun v => p.ω * unif S v) φ := by
            unfold pair; rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
          rw [this]
          refine pair_mono φ0 fun v => le_trans ?_ (h5 v)
          exact mul_le_mul_of_nonneg_right (p.hω j k h1 h2) (unif_nonneg _ _)
        have n1 := pair_nonneg (unif_nonneg (P.X r)) φ0
        have n2 := pair_nonneg (unif_nonneg (P.Y r)) φ0
        have e5 := mul_le_mul_of_nonneg_left hr p.ω0.le
        have e6 := mul_le_mul_of_nonneg_right p.hθ (add_nonneg n1 n2)
        have e7 := p.pS_nonneg hx hy.le E0 (.leaf t) j
        rw [e3]
        have e8 : p.pS x y E j (.node (P.c r) (.leaf (.leaf (P.X r))) (.leaf (.leaf (P.Y r))))
            = x * cross (E (P.c r)) (unif (P.X r)) (unif (P.Y r)) := by
          simp only [pS, pW]
          rw [mul_zero, add_zero, zero_add]; rfl
        rw [e8]
        nlinarith
  | node c l r hl hr =>
    intro j hd hbig φ φ0
    have hj : j < p.h := by
      have : ∀ (s : ST V) j, p.dS j s → j ≤ p.h := by
        intro s
        induction s with
        | leaf t => exact fun j h => h.1
        | node c l r hl hr => exact fun j h => by have := hl _ h.1; omega
      have := this l _ hd.1; omega
    obtain ⟨a, b, qa, qb, hab⟩ := two_step (E0 c) (c := p.θ) (x := x)
      p.θ0.le hx φ0 (p.mS_nonneg r (j+1)) (κ := 2 ^ (p.h - (j+1)) * cost)
      _ (fun t => p.pS x y E (j+1) t) (fun t => p.mS (j+1) t) (fun t v => p.mS_nonneg t _ v)
      (hl (j+1) hd.1 hbig.1) _ (fun t => p.pS x y E (j+1) t) (fun t => p.mS (j+1) t)
      (hr (j+1) hd.2 hbig.2)
    refine ⟨.node c a b, ⟨⟨qa.1, qb.1⟩, ⟨qa.2.1, qb.2.1⟩, ?_⟩, ?_⟩
    · have := qa.2.2; have := qb.2.2
      simp only [gS, avS]; linarith
    · have e : (2:ℝ) ^ (p.h - j) = 2 * 2 ^ (p.h - (j+1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      have e3 : ∀ s t : ST V, p.mS j (.node c s t) = fun v => p.θ * (p.mS (j+1) s v + p.mS (j+1) t v) :=
        fun _ _ => rfl
      simp only [pS, e3]
      linarith

end Sp
end FoxLi
