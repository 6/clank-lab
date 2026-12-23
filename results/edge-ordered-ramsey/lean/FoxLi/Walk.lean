import FoxLi.Refine

set_option linter.unusedSectionVars false

/-! The walk down the host: it stops at a node whose split tree has many usable leaves. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {L M : ℕ}

/-- What the walk needs from the host once the edges are coloured. `Ed π c` counts the edges
below the node `π` that do not have colour `c`, and `EB π β c` those in bin `β`. -/
structure Field (V : Type*) [Fintype V] [DecidableEq V] (L M T : ℕ) (c0 a0 bad : ℝ) where
  W : List (Fin L × Fin M) → Finset V
  Ed : List (Fin L × Fin M) → Bool → V → V → ℝ
  EB : List (Fin L × Fin M) → Fin L → Bool → V → V → ℝ
  Ed0 : ∀ π c u v, 0 ≤ Ed π c u v
  EB0 : ∀ π β c u v, 0 ≤ EB π β c u v
  bins : ∀ π c u v, ∑ β, EB π β c u v ≤ Ed π c u v
  kids : ∀ π β c u v, ∑ i, Ed ((β, i) :: π) c u v ≤ EB π β c u v
  reg : ∀ π, π.length < T → ∀ β, ∀ A ⊆ W π, a0 ≤ A.card →
    (#{i | ¬ (A.card : ℝ) ≤ c0 * (A ∩ W ((β, i) :: π)).card} : ℝ) ≤ bad

namespace Sp
variable (p : Sp)

lemma dS_le (s : ST V) : ∀ j, p.dS j s → j ≤ p.h := by
  induction s with
  | leaf t => exact fun j h => h.1
  | node c l r hl hr => exact fun j h => by have := hl _ h.1; omega

lemma gS_le (s : ST V) : ∀ j, p.dS j s → p.gS j s ≤ ∑ i ∈ Ico j p.h, (p.ch i + p.bon i) := by
  induction s with
  | leaf t =>
    intro j h
    refine (p.gW_le t j h.2).trans ?_
    have hb := p.hb
    calc _ ≤ ∑ i ∈ Ico j (max p.b j), (p.ch i + p.bon i) :=
          sum_le_sum fun i _ => by linarith [p.bon0 i]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (Ico_subset_Ico le_rfl (by have := h.1; omega)) fun i _ _ =>
          add_nonneg (p.ch0 i) (p.bon0 i)
  | node c l r hl hr =>
    intro j h
    have h1 := hl _ h.1
    have h2 := hr _ h.2
    have hj := p.dS_le l _ h.1
    rw [sum_eq_sum_Ico_succ_bot (show j < p.h by omega)]
    simp only [gS]; linarith

lemma avW_mono {F G : Finset V → ℕ → ℝ} (h : ∀ S k, F S k ≤ G S k) (t : WT V) :
    ∀ k, avW F k t ≤ avW G k t := by
  induction t with
  | leaf S => exact fun k => h _ _
  | node c l r hl hr => exact fun k => by simp only [avW]; linarith [hl (k+1), hr (k+1)]

lemma avS_mono {F G : Finset V → ℕ → ℝ} (h : ∀ S k, F S k ≤ G S k) (s : ST V) :
    ∀ k, avS F k s ≤ avS G k s := by
  induction s with
  | leaf S => exact fun k => avW_mono h _ _
  | node c l r hl hr => exact fun k => by simp only [avS]; linarith [hl (k+1), hr (k+1)]

lemma avW_lin {F : Finset V → ℕ → ℝ} (a b : ℝ) (t : WT V) :
    ∀ k, avW (fun S k => a + b * F S k) k t = a + b * avW F k t := by
  induction t with
  | leaf S => exact fun k => rfl
  | node c l r hl hr => exact fun k => by simp only [avW, hl, hr]; ring

lemma avS_lin {F : Finset V → ℕ → ℝ} (a b : ℝ) (s : ST V) :
    ∀ k, avS (fun S k => a + b * F S k) k s = a + b * avS F k s := by
  induction s with
  | leaf S => exact fun k => avW_lin a b _ _
  | node c l r hl hr => exact fun k => by simp only [avS, hl, hr]; ring

lemma avW_sum {ι : Type*} (B : Finset ι) (F : ι → Finset V → ℕ → ℝ) (t : WT V) :
    ∀ k, ∑ i ∈ B, avW (F i) k t = avW (fun S k => ∑ i ∈ B, F i S k) k t := by
  induction t with
  | leaf S => exact fun k => rfl
  | node c l r hl hr => exact fun k => by simp only [avW, ← sum_div, sum_add_distrib, hl, hr]

lemma avS_sum {ι : Type*} (B : Finset ι) (F : ι → Finset V → ℕ → ℝ) (s : ST V) :
    ∀ k, ∑ i ∈ B, avS (F i) k s = avS (fun S k => ∑ i ∈ B, F i S k) k s := by
  induction s with
  | leaf S => exact fun k => avW_sum B F _ _
  | node c l r hl hr => exact fun k => by simp only [avS, ← sum_div, sum_add_distrib, hl, hr]

/-- Few children fail a property that each leaf loses for few children. -/
lemma bad_kids_W {ι : Type*} [Fintype ι] {P : Finset V → ℕ → Prop} {Q : ι → Finset V → ℕ → Prop}
    {bad : ℝ} (h0 : 0 ≤ bad) (h : ∀ S k, P S k → (#{i | ¬ Q i S k} : ℝ) ≤ bad) (t : WT V) :
    ∀ k, p.dW k t → allW P k t → (#{i | ¬ allW (Q i) k t} : ℝ) ≤ 2 ^ (p.b - k) * bad := by
  induction t with
  | leaf S => exact fun k _ hP => (h S k hP).trans (le_mul_of_one_le_left h0 (one_le_pow₀ one_le_two))
  | node c l r hl hr =>
    intro k hd hP
    have h1 := hl _ hd.2.1 hP.1
    have h2 := hr _ hd.2.2 hP.2
    have hk := hd.1
    have e : (2:ℝ) ^ (p.b - k) = 2 * 2 ^ (p.b - (k+1)) := by rw [← pow_succ']; congr 1; omega
    have : (#{i | ¬ allW (Q i) k (.node c l r)} : ℝ)
        ≤ (#{i | ¬ allW (Q i) (k+1) l} : ℝ) + #{i | ¬ allW (Q i) (k+1) r} := by
      norm_cast
      refine le_trans (card_le_card fun i hi => ?_) (card_union_le _ _)
      have hi := (mem_filter.mp hi).2
      simp only [mem_filter, mem_univ, true_and, mem_union]
      exact not_and_or.mp hi
    rw [e]; linarith

lemma bad_kids_S {ι : Type*} [Fintype ι] {P : ℕ → Finset V → ℕ → Prop}
    {Q : ι → Finset V → ℕ → Prop}
    {bad : ℝ} (h0 : 0 ≤ bad) (h : ∀ j S k, j ≤ p.h → P j S k → (#{i | ¬ Q i S k} : ℝ) ≤ bad)
    (s : ST V) : ∀ j, p.dS j s → allS P j s →
    (#{i | ¬ allS (fun _ => Q i) j s} : ℝ) ≤ 2 ^ (p.h - j) * (2 ^ p.b * bad) := by
  induction s with
  | leaf t =>
    intro j hd hP
    have h1 := p.bad_kids_W h0 (fun S k => h j S k hd.1) t j hd.2 hP
    have h2 : (2:ℝ) ^ (p.b - j) * bad ≤ 2 ^ p.b * bad :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) h0
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)))
  | node c l r hl hr =>
    intro k hd hP
    have h1 := hl _ hd.1 hP.1
    have h2 := hr _ hd.2 hP.2
    have hk := p.dS_le l _ hd.1
    have e : (2:ℝ) ^ (p.h - k) = 2 * 2 ^ (p.h - (k+1)) := by rw [← pow_succ']; congr 1; omega
    have : (#{i | ¬ allS (fun _ => Q i) k (.node c l r)} : ℝ)
        ≤ (#{i | ¬ allS (fun _ => Q i) (k+1) l} : ℝ) + #{i | ¬ allS (fun _ => Q i) (k+1) r} := by
      norm_cast
      refine le_trans (card_le_card fun i hi => ?_) (card_union_le _ _)
      have hi := (mem_filter.mp hi).2
      simp only [mem_filter, mem_univ, true_and, mem_union]
      exact not_and_or.mp hi
    rw [e]; linarith

lemma res_dW (W : Finset V) (t : WT V) : ∀ k, p.dW k t → p.dW k (resW W t) := by
  induction t with
  | leaf S => exact fun _ h => h
  | node c l r hl hr => exact fun k h => ⟨h.1, hl _ h.2.1, hr _ h.2.2⟩

lemma res_dS (W : Finset V) (s : ST V) : ∀ k, p.dS k s → p.dS k (resS W s) := by
  induction s with
  | leaf S => exact fun _ h => ⟨h.1, p.res_dW W _ _ h.2⟩
  | node c l r hl hr => exact fun k h => ⟨hl _ h.1, hr _ h.2⟩

lemma res_gW (W : Finset V) (t : WT V) : ∀ k, p.gW k (resW W t) = p.gW k t := by
  induction t with
  | leaf S => exact fun _ => rfl
  | node c l r hl hr => exact fun k => by simp only [resW, gW, hl, hr]

lemma res_gS (W : Finset V) (s : ST V) : ∀ k, p.gS k (resS W s) = p.gS k s := by
  induction s with
  | leaf S => exact fun _ => p.res_gW W _ _
  | node c l r hl hr => exact fun k => by simp only [resS, gS, hl, hr]

variable {p}

lemma res_bigW {U W : Finset V} {g c : ℝ} (hc : 0 < c) {j : ℕ} (t : WT V) :
    ∀ k, allW (p.Big U g j) k t → allW (Fits W c) k t → allW (p.Big W (g / c) j) k (resW W t) := by
  induction t with
  | leaf S =>
    refine fun k h h' => ⟨?_, inter_subset_right⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c]
    exact h.1.trans h'.2
  | node c l r hl hr => exact fun k h h' => ⟨hl _ h.1 h'.1, hr _ h.2 h'.2⟩

lemma res_bigS {U W : Finset V} {g c : ℝ} (hc : 0 < c) (s : ST V) :
    ∀ j, allS (p.Big U g) j s → allS (fun _ => Fits W c) j s →
      allS (p.Big W (g / c)) j (resS W s) := by
  induction s with
  | leaf S => exact fun j h h' => res_bigW hc _ _ h h'
  | node c l r hl hr => exact fun k h h' => ⟨hl _ h.1 h'.1, hr _ h.2 h'.2⟩

end Sp

variable {T : ℕ} {c0 a0 bad : ℝ}

/-- Leaf `S` at depth `k` has a sparse packing in bin `β`. -/
def Field.Bs (H : Field V L M T c0 a0 bad) (p : Sp) (π : List (Fin L × Fin M)) (β : Fin L)
    (S : Finset V) (k : ℕ) : Prop := k < p.h ∧ Nonempty (Pack (H.EB π β) S (p.tz S k) p.ϑs p.gs)
def Field.Bw (H : Field V L M T c0 a0 bad) (p : Sp) (π : List (Fin L × Fin M)) (β : Fin L)
    (S : Finset V) (k : ℕ) : Prop := k < p.b ∧ Nonempty (Pack (H.EB π β) S (p.tz S k) p.ϑw (p.f k))

/-- A usable leaf has a sparse packing in few bins. -/
def Field.Use (H : Field V L M T c0 a0 bad) (p : Sp) (γ : ℝ) (π : List (Fin L × Fin M))
    (S : Finset V) (k : ℕ) : Prop := p.ch k * #{β | H.Bs p π β S k ∨ H.Bw p π β S k} ≤ 4 * γ * L

structure Field.Good (H : Field V L M T c0 a0 bad) (p : Sp) (x y g0 : ℝ)
    (π : List (Fin L × Fin M)) (s : ST V) : Prop where
  depth : p.dS 0 s
  big : Sp.allS (p.Big (H.W π) (g0 / c0 ^ π.length)) 0 s

theorem Field.step (H : Field V L M T c0 a0 bad) (p : Sp) {x y g0 γ cost κ G : ℝ}
    (hL : 0 < L) (hc0 : 0 < c0) (hg0 : 0 < g0) (hx : 0 ≤ x) (hy : 0 < y) (hγ : 0 < γ)
    (hbad : 0 ≤ bad) (hκ : 1 ≤ κ)
    (c1 : x * p.ϑs ≤ cost) (c2 : y * (2 ^ p.b * p.ϑw) ≤ cost)
    (hG : ∑ i ∈ Ico 0 p.h, (p.ch i + p.bon i) ≤ G)
    (ha0 : ∀ j k, j ≤ p.h → ∀ t < T, a0 ≤ g0 / c0 ^ t * p.sz j k)
    (hK : c0 ^ 2 ≤ κ * L * (M - 2 ^ p.h * (2 ^ p.b * bad)))
    (small : (κ - 1) * (2 * G + L * (2 ^ p.h * cost)) + L * (2 ^ p.h * cost) ≤ γ)
    {π : List (Fin L × Fin M)} (hπ : π.length < T) {s : ST V} (hs : H.Good p x y g0 π s)
    (hΦ : p.pS x y (H.Ed π) 0 s + γ * π.length ≤ p.gS 0 s)
    (hu : Sp.avS (fun S k => ind (H.Use p γ π S k)) 0 s < 1 / 2) :
    ∃ e s', H.Good p x y g0 (e :: π) s' ∧
      p.pS x y (H.Ed (e :: π)) 0 s' + γ * (e :: π).length ≤ p.gS 0 s' := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have cost0 : 0 ≤ cost := (mul_nonneg hx p.ϑs0).trans c1
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set g := g0 / c0 ^ π.length with hg
  have g_pos : 0 < g := by positivity
  let B : Fin L → Finset V → ℕ → Prop := fun β S k => H.Bs p π β S k ∨ H.Bw p π β S k
  let chg : Fin L → ℝ := fun β => Sp.avS (p.flag (B β)) 0 s
  -- the average charge
  have e1 : 2 * γ * L ≤ ∑ β, chg β := by
    simp only [chg]
    rw [Sp.avS_sum]
    have h1 : ∀ S k, 4 * γ * L + (-(4 * γ * L)) * ind (H.Use p γ π S k)
        ≤ ∑ β, p.flag (B β) S k := by
      intro S k
      have : ∑ β, p.flag (B β) S k = p.ch k * #{β | B β S k} := by
        unfold Sp.flag
        rw [← sum_mul, mul_comm]
        congr 1
        rw [card_filter]; push_cast
        exact sum_congr rfl fun β _ => by unfold ind; split_ifs <;> rfl
      rw [this]
      by_cases h : H.Use p γ π S k
      · rw [ind_true h]
        have := mul_nonneg (p.ch0 k) (Nat.cast_nonneg (α := ℝ) #{β | B β S k})
        linarith
      · rw [ind_false h]
        have : 4 * γ * L < p.ch k * #{β | B β S k} := not_le.mp h
        linarith
    refine le_trans ?_ (Sp.avS_mono h1 s 0)
    rw [Sp.avS_lin]
    nlinarith [mul_pos hγ hL']
  have e2 : ∑ β, p.pS x y (H.EB π β) 0 s ≤ p.pS x y (H.Ed π) 0 s := by
    rw [p.pS_sum]
    exact p.pS_mono hx hy.le (fun c u v => sum_nonneg fun β _ => H.EB0 _ _ _ _ _)
      (H.bins π) s 0
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (univ : Finset (Fin L)), L * p.pS x y (H.EB π β) 0 s - chg β
      ≤ p.pS x y (H.Ed π) 0 s - 2 * γ := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_sub_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left e2 hL'.le]
  obtain ⟨s1, ⟨d1, b1, g1⟩, f1⟩ := Sp.refineS (H.EB0 π β) (U := H.W π) (g := g) g_pos hx hy
    (Bs := H.Bs p π β) (Bw := H.Bw p π β) (fun S k h => h) (fun S k h => h) c1 c2 s 0
    hs.depth hs.big (fun _ => 0) (fun _ => le_rfl)
  have z : ∀ μ : V → ℝ, pair μ (fun _ => 0) = 0 := fun μ => by simp [pair]
  rw [z, z, add_zero, add_zero, Nat.sub_zero] at f1
  -- good children
  let Gd : Finset (Fin M) := univ.filter fun i => Sp.allS (fun _ => Sp.Fits (H.W ((β, i) :: π)) c0) 0 s1
  have cnt : (M:ℝ) - 2 ^ p.h * (2 ^ p.b * bad) ≤ Gd.card := by
    have h1 := p.bad_kids_S (ι := Fin M) (P := p.Big (H.W π) g)
      (Q := fun i => Sp.Fits (H.W ((β, i) :: π)) c0) hbad (fun j S k hj hP => by
        have pos : (0:ℝ) < S.card := Sp.Big.pos g_pos hP
        refine le_trans ?_ (H.reg π hπ β S hP.2 ((ha0 j k hj _ hπ).trans hP.1))
        have : (univ.filter fun i => ¬ Sp.Fits (H.W ((β, i) :: π)) c0 S k)
            = univ.filter fun i => ¬ (S.card : ℝ) ≤ c0 * (S ∩ H.W ((β, i) :: π)).card := by
          ext i; simp [Sp.Fits, pos, -Finset.card_pos]
        exact_mod_cast (congrArg Finset.card this).le) s1 0 d1 b1
    rw [Nat.sub_zero] at h1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun i => Sp.allS (fun _ => Sp.Fits (H.W ((β, i) :: π)) c0) 0 s1)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 : (Gd.card : ℝ) + #{i | ¬ Sp.allS (fun _ => Sp.Fits (H.W ((β, i) :: π)) c0) 0 s1} = M := by
      exact_mod_cast h2
    linarith
  have hκL : 0 < κ * L := by positivity
  have cK : c0 ^ 2 ≤ κ * L * Gd.card := hK.trans (mul_le_mul_of_nonneg_left cnt hκL.le)
  have GdN : Gd.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    rw [h] at cK; simp at cK; nlinarith [pow_pos hc0 2]
  set Φ1 := p.pS x y (H.EB π β) 0 s1
  have Φ10 : 0 ≤ Φ1 := p.pS_nonneg hx hy.le (H.EB0 π β) s1 0
  obtain ⟨i, hi, hiv⟩ : ∃ i ∈ Gd, p.pS x y (H.Ed ((β, i) :: π)) 0 (Sp.resS (H.W ((β, i) :: π)) s1)
      ≤ κ * L * Φ1 := by
    refine exists_le_of_sum_le GdN ?_
    calc _ ≤ ∑ i ∈ Gd, c0 ^ 2 * p.pS x y (H.Ed ((β, i) :: π)) 0 s1 :=
          sum_le_sum fun i hi => p.pS_res hc0.le hx hy.le (H.Ed0 _) s1 0 (mem_filter.mp hi).2
      _ ≤ ∑ i, c0 ^ 2 * p.pS x y (H.Ed ((β, i) :: π)) 0 s1 :=
          sum_le_univ_sum_of_nonneg fun i => mul_nonneg (by positivity)
            (p.pS_nonneg hx hy.le (H.Ed0 _) s1 0)
      _ ≤ c0 ^ 2 * Φ1 := by
          rw [← mul_sum, p.pS_sum]
          exact mul_le_mul_of_nonneg_left (p.pS_mono hx hy.le
            (fun c u v => sum_nonneg fun i _ => H.Ed0 _ _ _ _) (H.kids π β) s1 0) (by positivity)
      _ ≤ κ * L * Gd.card * Φ1 := mul_le_mul_of_nonneg_right cK Φ10
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  refine ⟨(β, i), Sp.resS (H.W ((β, i) :: π)) s1, ⟨p.res_dS _ _ _ d1, ?_⟩, ?_⟩
  · have := Sp.res_bigS hc0 s1 0 b1 (mem_filter.mp hi).2
    rw [List.length_cons, pow_succ, ← div_div]
    exact this
  · rw [p.res_gS, List.length_cons]
    push_cast
    have g2 : p.gS 0 s1 ≤ G := (p.gS_le s1 0 d1).trans hG
    have g3 : p.gS 0 s ≤ G := (p.gS_le s 0 hs.depth).trans hG
    have g1' : p.gS 0 s + chg β ≤ p.gS 0 s1 := g1
    have g4 : 0 ≤ p.gS 0 s := le_trans (add_nonneg (p.pS_nonneg hx hy.le (H.Ed0 π) s 0)
      (by positivity)) hΦ
    have h1 : L * Φ1 ≤ p.pS x y (H.Ed π) 0 s - 2 * γ + chg β + L * (2 ^ p.h * cost) := by
      have := mul_le_mul_of_nonneg_left f1 hL'.le
      rw [mul_add] at this; linarith
    have h2 : p.pS x y (H.Ed π) 0 s ≤ G := by
      have : 0 ≤ γ * (π.length : ℝ) := by positivity
      linarith
    have h3 : (κ - 1) * (L * Φ1) ≤ (κ - 1) * (2 * G + L * (2 ^ p.h * cost)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : κ * L * Φ1 = L * Φ1 + (κ - 1) * (L * Φ1) := by ring
    linarith

/-- **The search.** The walk stops at a node where at least half of the leaves are usable. -/
theorem Field.search (H : Field V L M T c0 a0 bad) (p : Sp) {x y g0 γ cost κ G : ℝ}
    (hL : 0 < L) (hc0 : 0 < c0) (hg0 : 0 < g0) (hx : 0 ≤ x) (hy : 0 < y) (hγ : 0 < γ)
    (hbad : 0 ≤ bad) (hκ : 1 ≤ κ)
    (c1 : x * p.ϑs ≤ cost) (c2 : y * (2 ^ p.b * p.ϑw) ≤ cost)
    (hG : ∑ i ∈ Ico 0 p.h, (p.ch i + p.bon i) ≤ G)
    (ha0 : ∀ j k, j ≤ p.h → ∀ t < T, a0 ≤ g0 / c0 ^ t * p.sz j k)
    (hK : c0 ^ 2 ≤ κ * L * (M - 2 ^ p.h * (2 ^ p.b * bad)))
    (small : (κ - 1) * (2 * G + L * (2 ^ p.h * cost)) + L * (2 ^ p.h * cost) ≤ γ)
    (hstart : g0 * p.sz 0 0 ≤ (H.W []).card) (hT : G < γ * T) :
    ∃ π s, π.length < T ∧ H.Good p x y g0 π s ∧ p.pS x y (H.Ed π) 0 s ≤ G ∧
      1 / 2 ≤ Sp.avS (fun S k => ind (H.Use p γ π S k)) 0 s := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m ≤ T, ∃ π s, π.length = m ∧ H.Good p x y g0 π s ∧
      p.pS x y (H.Ed π) 0 s + γ * π.length ≤ p.gS 0 s := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], .leaf (.leaf (H.W [])), rfl, ⟨⟨Nat.zero_le _, trivial⟩, ?_, subset_rfl⟩, ?_⟩
      · simpa using hstart
      · simp [Sp.pS, Sp.pW, Sp.gS, Sp.gW]
    | succ m ih =>
      intro hm
      obtain ⟨π, s, h1, h2, h3⟩ := ih (by omega)
      have h4 : p.pS x y (H.Ed π) 0 s ≤ G := by
        have := (p.gS_le s 0 h2.depth).trans hG
        have : 0 ≤ γ * (π.length : ℝ) := by positivity
        linarith
      obtain ⟨e, s', q1, q2⟩ := H.step p hL hc0 hg0 hx hy hγ hbad hκ c1 c2 hG ha0 hK small
        (by omega) h2 h3 (hcon π s (by omega) h2 h4)
      exact ⟨e :: π, s', by simp [h1], q1, q2⟩
  obtain ⟨π, s, h1, h2, h3⟩ := key T le_rfl
  have a := (p.gS_le s 0 h2.depth).trans hG
  have b := p.pS_nonneg hx hy.le (H.Ed0 π) s 0
  rw [h1] at h3
  linarith

end FoxLi
