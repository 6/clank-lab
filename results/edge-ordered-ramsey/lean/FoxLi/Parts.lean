import FoxLi.Walk

set_option linter.unusedSectionVars false

/-! From a split tree with many usable leaves to a colour and a family of parts of large total
capacity such that few edges between two parts have another colour. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A leaf set with its depth. -/
abbrev Lf (V : Type*) := Finset V × ℕ

def cap (a : ℕ → ℕ) (l : List (Lf V)) : ℕ := (l.map fun x => a x.2).sum

@[simp] lemma cap_append (a : ℕ → ℕ) (l l' : List (Lf V)) : cap a (l ++ l') = cap a l + cap a l' := by
  simp [cap]

/-- A family of leaves in which few edges between two members miss the colour `c`. -/
def Fam (E : Bool → V → V → ℝ) (ε : ℝ) (Q : Lf V → Prop) (c : Bool) (l : List (Lf V)) : Prop :=
  (∀ x ∈ l, Q x) ∧ l.Pairwise fun x y => cross (E c) (unif x.1) (unif y.1) ≤ ε

/-- Merging the families of two subtrees at a split of colour `c`. -/
lemma merge {E : Bool → V → V → ℝ} {ε : ℝ} {Q : Lf V → Prop} (a : ℕ → ℕ) (c : Bool)
    {l r : Bool → List (Lf V)} (hl : ∀ c, Fam E ε Q c (l c)) (hr : ∀ c, Fam E ε Q c (r c))
    (h : ∀ x ∈ l c, ∀ y ∈ r c, cross (E c) (unif x.1) (unif y.1) ≤ ε) :
    ∃ m : Bool → List (Lf V), (∀ c, Fam E ε Q c (m c)) ∧
      (∀ c, ∀ x ∈ m c, x ∈ l c ∨ x ∈ r c) ∧
      cap a (l true) * cap a (l false) + cap a (r true) * cap a (r false)
        ≤ cap a (m true) * cap a (m false) := by
  let big : List (Lf V) := if cap a (l (!c)) ≤ cap a (r (!c)) then r (!c) else l (!c)
  have b1 : Fam E ε Q (!c) big := by simp only [big]; split_ifs; exacts [hr _, hl _]
  have b2 : cap a (l (!c)) ≤ cap a big := by simp only [big]; split_ifs <;> omega
  have b3 : cap a (r (!c)) ≤ cap a big := by simp only [big]; split_ifs <;> omega
  have b4 : ∀ x ∈ big, x ∈ l (!c) ∨ x ∈ r (!c) := by
    simp only [big]; split_ifs <;> intro x hx <;> tauto
  have m1 : Fam E ε Q c (l c ++ r c) :=
    ⟨fun x hx => (List.mem_append.mp hx).elim ((hl c).1 x) ((hr c).1 x),
      List.pairwise_append.mpr ⟨(hl c).2, (hr c).2, h⟩⟩
  refine ⟨fun c' => if c' = c then l c ++ r c else big, fun c' => ?_, fun c' x hx => ?_, ?_⟩
  · by_cases e : c' = c
    · subst e; simpa using m1
    · have : c' = !c := by cases c <;> cases c' <;> simp_all
      simpa [e, this] using b1
  · by_cases e : c' = c
    · subst e; simpa using hx
    · have e' : c' = !c := by cases c <;> cases c' <;> simp_all
      have : x ∈ big := by simpa [e] using hx
      rw [e']; exact b4 x this
  · have e1 := Nat.mul_le_mul_left (cap a (l c)) b2
    have e2 := Nat.mul_le_mul_left (cap a (r c)) b3
    cases c <;> simp at e1 e2 ⊢ <;> nlinarith

lemma cross_scale {E : V → V → ℝ} (E0 : ∀ u v, 0 ≤ E u v) {μ ν μ' ν' : V → ℝ} {w w' ε : ℝ}
    (hw : 0 < w) (hw' : 0 < w') (μ0 : ∀ v, 0 ≤ μ v) (ν0 : ∀ v, 0 ≤ ν v)
    (h : ∀ v, w * μ v ≤ μ' v) (h' : ∀ v, w' * ν v ≤ ν' v) (hc : cross E μ' ν' ≤ ε * (w * w')) :
    cross E μ ν ≤ ε := by
  have : w * w' * cross E μ ν ≤ cross E μ' ν' := by
    unfold cross
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have a := mul_le_mul (h u) (h' v) (mul_nonneg hw'.le (ν0 v))
      ((mul_nonneg hw.le (μ0 u)).trans (h u))
    calc _ = E u v * ((w * μ u) * (w' * ν v)) := by ring
      _ ≤ E u v * (μ' u * ν' v) := mul_le_mul_of_nonneg_left a (E0 u v)
      _ = _ := by ring
  have pos := mul_pos hw hw'
  by_contra hn
  push Not at hn
  have := mul_lt_mul_of_pos_left hn pos
  linarith

namespace Sp
variable {p : Sp}

/-- Share of the root measure guaranteed to the leaf `x`. -/
def Share (μ : V → ℝ) (w : ℝ) (x : Lf V) : Prop := ∀ v, w * unif x.1 v ≤ μ v

theorem partsW {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) {ε : ℝ}
    {Q : Lf V → Prop} {U : Finset V → ℕ → Prop} (a : ℕ → ℕ) {D : ℝ}
    (ha : ∀ k, D ^ 2 / 2 ^ k ≤ (a k : ℝ) ^ 2) (hf : ∀ k, p.f k ≤ 2)
    {j : ℕ} (t : WT V) :
    ∀ k, j ≤ k → p.dW k t → p.pW E k t ≤ ε * (p.ω * p.ω) →
    allW (fun S k => U S k → k ≤ max p.b j → Q (S, k)) k t →
    ∃ m : Bool → List (Lf V), (∀ c, Fam E ε Q c (m c)) ∧ (∀ c, ∀ x ∈ m c, Share (p.mW k t) p.ω x) ∧
      D ^ 2 / 2 ^ k * avW (fun S k => ind (U S k ∧ k ≤ max p.b j)) k t
        ≤ (cap a (m true) * cap a (m false) : ℕ) := by
  -- a stronger statement with the exact products of coverages
  suffices H : ∀ k, j ≤ k → p.dW k t → p.pW E k t ≤ ε * (p.ω * p.ω) →
      allW (fun S k => U S k → k ≤ max p.b j → Q (S, k)) k t →
      ∃ m : Bool → List (Lf V), (∀ c, Fam E ε Q c (m c)) ∧
        (∀ c, ∀ x ∈ m c, ∃ k', k ≤ k' ∧ k' ≤ max p.b j ∧
          Share (p.mW k t) (∏ i ∈ Ico k k', p.f i / 2) x) ∧
        D ^ 2 / 2 ^ k * avW (fun S k => ind (U S k ∧ k ≤ max p.b j)) k t
          ≤ (cap a (m true) * cap a (m false) : ℕ) by
    intro k hk hd hp hQ
    obtain ⟨m, h1, h2, h3⟩ := H k hk hd hp hQ
    refine ⟨m, h1, fun c x hx v => ?_, h3⟩
    obtain ⟨k', q1, q2, q3⟩ := h2 c x hx
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (unif_nonneg _ _)) (q3 v)
    refine (p.hω j k' (hk.trans q1) q2).trans ?_
    rw [← prod_Ico_consecutive _ hk q1]
    refine mul_le_of_le_one_left (prod_nonneg fun i _ => by linarith [p.f0 i]) ?_
    exact prod_le_one₀ (fun i _ => by linarith [p.f0 i]) (fun i _ => by linarith [hf i])
  induction t with
  | leaf S =>
    intro k hk _ _ hQ
    by_cases h : U S k ∧ k ≤ max p.b j
    · refine ⟨fun _ => [(S, k)], fun c => ⟨?_, List.pairwise_singleton _ _⟩, fun c x hx => ?_, ?_⟩
      · intro x hx; rw [List.mem_singleton.mp hx]; exact hQ h.1 h.2
      · rw [List.mem_singleton.mp hx]
        exact ⟨k, le_rfl, h.2, fun v => by simp [mW]⟩
      · have := ha k
        simp only [avW, cap, ind_true h]
        push_cast; simp; nlinarith
    · exact ⟨fun _ => [], fun c => ⟨by simp, List.Pairwise.nil⟩, by simp, by simp only [avW, ind_false h, cap]; simp⟩
  | node c l r hl hr =>
    intro k hk hd hp hQ
    have p1 := p.pW_nonneg E0 l (k+1)
    have p2 := p.pW_nonneg E0 r (k+1)
    have p3 := cross_nonneg (E0 c) (p.mW_nonneg l (k+1)) (p.mW_nonneg r (k+1))
    have hp' : p.pW E (k+1) l + p.pW E (k+1) r + cross (E c) (p.mW (k+1) l) (p.mW (k+1) r)
      ≤ ε * (p.ω * p.ω) := hp
    obtain ⟨ml, a1, a2, a3⟩ := hl (k+1) (by omega) hd.2.1 (by linarith) hQ.1
    obtain ⟨mr, b1, b2, b3⟩ := hr (k+1) (by omega) hd.2.2 (by linarith) hQ.2
    have ω0 := p.ω0
    have ε0 : 0 ≤ ε := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos ω0 ω0]
    have pr : ∀ {k'}, k + 1 ≤ k' → k' ≤ max p.b j → p.ω ≤ ∏ i ∈ Ico (k+1) k', p.f i / 2 := by
      intro k' q1 q2
      refine (p.hω j k' (by omega) q2).trans ?_
      rw [← prod_Ico_consecutive _ (show j ≤ k + 1 by omega) q1]
      refine mul_le_of_le_one_left (prod_nonneg fun i _ => by linarith [p.f0 i]) ?_
      exact prod_le_one₀ (fun i _ => by linarith [p.f0 i]) (fun i _ => by linarith [hf i])
    obtain ⟨m, c1, c2, c3⟩ := merge a c a1 b1 fun x hx y hy => by
      obtain ⟨k1, q1, q2, q3⟩ := a2 c x hx
      obtain ⟨k2, r1, r2, r3⟩ := b2 c y hy
      have w1 := pr q1 q2
      have w2 := pr r1 r2
      refine cross_scale (E0 c) (ω0.trans_le w1) (ω0.trans_le w2) (unif_nonneg _) (unif_nonneg _)
        q3 r3 ?_
      have : ε * (p.ω * p.ω) ≤ ε * ((∏ i ∈ Ico (k+1) k1, p.f i / 2) * ∏ i ∈ Ico (k+1) k2, p.f i / 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul w1 w2 ω0.le (ω0.le.trans w1)) ε0
      linarith
    refine ⟨m, c1, fun c' x hx => ?_, ?_⟩
    · have fin : ∀ s, (∀ v, p.mW (k+1) s v ≤ p.mW (k+1) l v + p.mW (k+1) r v) →
          (∃ k', k + 1 ≤ k' ∧ k' ≤ max p.b j ∧
            Share (p.mW (k+1) s) (∏ i ∈ Ico (k+1) k', p.f i / 2) x) →
          ∃ k', k ≤ k' ∧ k' ≤ max p.b j ∧
            Share (p.mW k (.node c l r)) (∏ i ∈ Ico k k', p.f i / 2) x := by
        rintro s hs ⟨k', q1, q2, q3⟩
        refine ⟨k', by omega, q2, fun v => ?_⟩
        rw [prod_eq_prod_Ico_succ_bot (by omega), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((q3 v).trans (hs v)) (by linarith [p.f0 k])
      rcases c2 c' x hx with h | h
      · exact fin l (fun v => by linarith [p.mW_nonneg r (k+1) v]) (a2 c' x h)
      · exact fin r (fun v => by linarith [p.mW_nonneg l (k+1) v]) (b2 c' x h)
    · have : (cap a (ml true) * cap a (ml false) : ℕ) + (cap a (mr true) * cap a (mr false) : ℕ)
          ≤ ((cap a (m true) * cap a (m false) : ℕ) : ℝ) := by exact_mod_cast c3
      refine le_trans (le_of_eq ?_) ((add_le_add a3 b3).trans this)
      simp only [avW]; rw [pow_succ]; field_simp; ring

/-- **Colour and parts.** The capacities of the two families multiply to at least `D²` times the
share of the usable leaves. -/
theorem partsS {E : Bool → V → V → ℝ} (E0 : ∀ c u v, 0 ≤ E c u v) {ε x y : ℝ}
    {Q : Lf V → Prop} {U : Finset V → ℕ → Prop} (a : ℕ → ℕ) {D : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ k, D ^ 2 / 2 ^ k ≤ (a k : ℝ) ^ 2) (hf : ∀ k, p.f k ≤ 2) (hθ1 : p.θ ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (s : ST V) :
    ∀ j, p.dS j s → p.pS x y E j s ≤ y * (ε * (p.ω * p.ω)) →
    p.pS x y E j s ≤ x * (ε * (p.θ ^ p.h * p.ω * (p.θ ^ p.h * p.ω))) →
    allS (fun j S k => U S k → j ≤ p.h → k ≤ p.h → Q (S, k)) j s →
    ∃ m : Bool → List (Lf V), (∀ c, Fam E ε Q c (m c)) ∧
      (∀ c, ∀ z ∈ m c, Share (p.mS j s) (p.θ ^ (p.h - j) * p.ω) z) ∧
      D ^ 2 / 2 ^ j * avS (fun S k => ind (U S k)) j s ≤ (cap a (m true) * cap a (m false) : ℕ) := by
  have θ0 := p.θ0
  have ω0 := p.ω0
  induction s with
  | leaf t =>
    intro j hd h1 _ hQ
    have hb := p.hb
    have hj := hd.1
    have h1' : p.pW E j t ≤ ε * (p.ω * p.ω) := le_of_mul_le_mul_left h1 hy
    obtain ⟨m, a1, a2, a3⟩ := partsW (Q := Q) E0 (U := U) a ha hf t j le_rfl hd.2 h1' (by
      have imp : ∀ (P P' : Finset V → ℕ → Prop) (t : WT V), (∀ S k, P S k → P' S k) →
          ∀ k, allW P k t → allW P' k t := by
        intro P P' t h
        induction t with
        | leaf S => exact fun k => h S k
        | node c l r hl hr => exact fun k q => ⟨hl _ q.1, hr _ q.2⟩
      exact imp _ _ t (fun S k q u hk => q u hj (by omega)) j hQ)
    refine ⟨m, a1, fun c z hz v => ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (unif_nonneg _ _)) (a2 c z hz v)
      exact mul_le_of_le_one_left ω0.le (pow_le_one₀ θ0.le hθ1)
    · refine le_trans (le_of_eq ?_) a3
      congr 1
      have : ∀ (t : WT V) k, p.dW k t → j ≤ k → k ≤ max p.b j →
          avW (fun S k => ind (U S k)) k t = avW (fun S k => ind (U S k ∧ k ≤ max p.b j)) k t := by
        intro t
        induction t with
        | leaf S => intro k _ _ hk; simp only [avW]; congr 1; simp [hk]
        | node c l r hl hr =>
          intro k h q1 q2
          have := h.1
          simp only [avW]
          rw [hl _ h.2.1 (by omega) (by omega), hr _ h.2.2 (by omega) (by omega)]
      exact this t j hd.2 le_rfl (le_max_right _ _)
  | node c l r hl hr =>
    intro j hd h1 h2 hQ
    have hj := p.dS_le l _ hd.1
    have p1 := p.pS_nonneg hx.le hy.le E0 l (j+1)
    have p2 := p.pS_nonneg hx.le hy.le E0 r (j+1)
    have p3 := mul_nonneg hx.le (cross_nonneg (E0 c) (p.mS_nonneg l (j+1)) (p.mS_nonneg r (j+1)))
    have e : p.pS x y E j (.node c l r) = p.pS x y E (j+1) l + p.pS x y E (j+1) r
      + x * cross (E c) (p.mS (j+1) l) (p.mS (j+1) r) := rfl
    rw [e] at h1 h2
    obtain ⟨ml, a1, a2, a3⟩ := hl (j+1) hd.1 (by linarith) (by linarith) hQ.1
    obtain ⟨mr, b1, b2, b3⟩ := hr (j+1) hd.2 (by linarith) (by linarith) hQ.2
    have w0 : 0 < p.θ ^ (p.h - (j+1)) * p.ω := by positivity
    have w1 : p.θ ^ p.h * p.ω ≤ p.θ ^ (p.h - (j+1)) * p.ω :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one θ0.le hθ1 (Nat.sub_le _ _)) ω0.le
    have w2 : 0 ≤ p.θ ^ p.h * p.ω := by positivity
    obtain ⟨m, c1, c2, c3⟩ := merge a c a1 b1 fun u hu v hv => by
      refine cross_scale (E0 c) w0 w0 (unif_nonneg _) (unif_nonneg _) (a2 c u hu) (b2 c v hv) ?_
      refine le_trans (le_of_mul_le_mul_left (by linarith) hx)
        (mul_le_mul_of_nonneg_left (mul_le_mul w1 w1 w2 w0.le) hε)
    refine ⟨m, c1, fun c' z hz v => ?_, ?_⟩
    · have e1 : p.θ ^ (p.h - j) = p.θ * p.θ ^ (p.h - (j+1)) := by
        rw [← pow_succ']; congr 1; omega
      have e2 : p.mS j (.node c l r) v = p.θ * (p.mS (j+1) l v + p.mS (j+1) r v) := rfl
      rw [e1, e2, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ θ0.le
      rw [← mul_assoc]
      rcases c2 c' z hz with h | h
      · linarith [a2 c' z h v, p.mS_nonneg r (j+1) v]
      · linarith [b2 c' z h v, p.mS_nonneg l (j+1) v]
    · have : (cap a (ml true) * cap a (ml false) : ℕ) + (cap a (mr true) * cap a (mr false) : ℕ)
          ≤ ((cap a (m true) * cap a (m false) : ℕ) : ℝ) := by exact_mod_cast c3
      refine le_trans (le_of_eq ?_) ((add_le_add a3 b3).trans this)
      simp only [avS]; rw [pow_succ]; field_simp; ring

end Sp

/-- A family can be shortened to a prescribed total capacity. -/
lemma trim (a : ℕ → ℕ) {A lo : ℕ} (hA : ∀ k, a k ≤ A) (l : List (Lf V)) (h : lo ≤ cap a l) :
    ∃ l', l'.Sublist l ∧ lo ≤ cap a l' ∧ cap a l' ≤ lo + A := by
  induction l with
  | nil => exact ⟨[], List.Sublist.refl _, h, by simp [cap]⟩
  | cons x l ih =>
    by_cases h' : lo ≤ cap a l
    · obtain ⟨l', q1, q2, q3⟩ := ih h'
      exact ⟨l', q1.trans (List.sublist_cons_self _ _), q2, q3⟩
    · refine ⟨x :: l, List.Sublist.refl _, h, ?_⟩
      have : cap a (x :: l) = a x.2 + cap a l := by simp [cap]
      have := hA x.2; omega

end FoxLi
