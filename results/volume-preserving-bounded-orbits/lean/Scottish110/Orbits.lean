import Scottish110.Field

/-! Orbits of the glued field stay within a fixed distance in forward time. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Set

namespace Scottish110

lemma dist_line (z : P) (r r' : ℝ) : dist (line z r) (line z r') ≤ 2 * |r - r'| := by
  obtain ⟨u1, u2, -, -⟩ := UV_bound z.1
  have h0 := abs_nonneg (r - r')
  apply dist_P_le
  · simp [line]
  · rw [show (line z r).2.1 - (line z r').2.1 = (r - r') * U1 z.1 by simp only [line]; ring,
      abs_mul]; nlinarith
  · rw [show (line z r).2.2 - (line z r').2.2 = (r - r') * U2 z.1 by simp only [line]; ring,
      abs_mul]; nlinarith

lemma box_diam {o : ℤ → ℝ} (ho : IsOffset o) {i : Idx} {z z' : P} (h : z ∈ box o i)
    (h' : z' ∈ box o i) : dist z z' ≤ 7 := by
  obtain ⟨a1, a2⟩ := box_plane ho h
  obtain ⟨b1, b2⟩ := box_plane ho h'
  have h1 := h.1; have h2 := h.2.1; have h3 := h'.1; have h4 := h'.2.1
  simp only [chart] at h1 h2 h3 h4
  rw [abs_le] at a1 a2 b1 b2
  apply dist_P_le <;> rw [abs_le] <;> constructor <;> linarith

lemma line_hasDerivAt (z : P) (r : ℝ) : HasDerivAt (line z) (X₀ (line z r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => z.2.1 + r * U1 z.1) (U1 z.1) r := by
    simpa using ((hasDerivAt_id r).mul_const (U1 z.1)).const_add z.2.1
  have h2 : HasDerivAt (fun r : ℝ => z.2.2 + r * U2 z.1) (U2 z.1) r := by
    simpa using ((hasDerivAt_id r).mul_const (U2 z.1)).const_add z.2.2
  exact HasDerivAt.prodMk (hasDerivAt_const r z.1) (HasDerivAt.prodMk h1 h2)

/-- Orbits agree backwards too. -/
lemma Sol.back {V : P → P} (hV : ContDiff ℝ ∞ V) {f g : ℝ → P} (hf : Sol V f) (hg : Sol V g)
    {a b : ℝ} (hab : a ≤ b) (h : f b = g b) : f a = g a := by
  have rev : ∀ {f : ℝ → P}, Sol V f → Sol (fun w => -V w) fun t => f (-t) := fun {f} hf t => by
    have h1 : HasDerivAt (fun t => f (-t)) ((-1 : ℝ) • V (f (-t))) t :=
      (hf (-t)).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul] at h1
  have := (rev hf).follow hV.neg (a := -b) (b := -a) (fun t _ => rev hg t) (by simpa using h)
    (show -a ∈ Icc (-b) (-a) from ⟨by linarith, le_rfl⟩)
  simpa using this

lemma vert_sol {Y : P → P} (hY : IsPlug Y) {w : P} (hw : pl w ∉ Dom) (t₀ : ℝ) :
    Sol Y fun t => (w.1, w.2.1, w.2.2 + (t - t₀)) := fun t => by
  have e : Y (w.1, w.2.1, w.2.2 + (t - t₀)) = (0, 0, 1) := hY.out _ (Or.inl hw)
  simp only [e]
  refine hasDerivAt_mk (hasDerivAt_const _ _) (hasDerivAt_const _ _) ?_
  simpa using ((hasDerivAt_id t).sub_const t₀).const_add w.2.2

/-- An orbit that starts over the closed rectangle stays over it. -/
lemma stays_over {Y : P → P} (hY : IsPlug Y) {ζ : ℝ → P} (hζ : Sol Y ζ) {a b : ℝ} (hab : a ≤ b)
    (h : -(1 / 100) ≤ (ζ a).1 ∧ (ζ a).1 ≤ 6 + 1 / 100 ∧ |(ζ a).2.1| ≤ 51 / 100) :
    -(1 / 100) ≤ (ζ b).1 ∧ (ζ b).1 ≤ 6 + 1 / 100 ∧ |(ζ b).2.1| ≤ 51 / 100 := by
  by_cases hD : pl (ζ b) ∈ Dom
  · obtain ⟨h1, h2, h3⟩ := hD
    simp only [pl] at h1 h2 h3
    exact ⟨h1.le, h2.le, by linarith⟩
  · have := hζ.back hY.smooth (vert_sol hY hD b) hab (by simp)
    rw [this] at h
    exact h

/-- A point is in the closed rectangle `[0,6] × [-1/2,1/2]` of its box. -/
def InG (w : P) : Prop := 0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2.1| ≤ 1 / 2

/-- Entry `w` and exit `w'` allowed by the plug: unchanged off the closed rectangle, and
otherwise what came from `d` leaves for `d`. -/
def Rel (w w' : P) : Prop :=
  (w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ ¬InG w) ∨
  (InG w ∧ 0 < w'.1 ∧ w'.1 < 6 ∧ |w'.2.1| < 1 / 2 ∧
    ∃ d, Bwd w.1 w.2.1 d ∧ Fwd w'.1 w'.2.1 d)

lemma rel_of {w w' : P} (h : TR (pl w) (pl w')) : Rel w w' := by
  by_cases hG : InG w
  · obtain ⟨a, b, c, d⟩ := label h hG
    exact Or.inr ⟨hG, a, b, c, d⟩
  · rcases h with ⟨-, h⟩ | ⟨s, -, -, -, j, hj, j1, j2, -⟩
    · simp only [pl, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1, h.2, hG⟩
    · refine absurd ⟨?_, ?_, s.le⟩ hG
      · exact (Nat.cast_nonneg j).trans j1
      · have : (j : ℝ) ≤ 5 := by exact_mod_cast hj
        simp only [pl] at j2; linarith

/-- Bottom face of box `i`. -/
def Bot (o : ℤ → ℝ) (i : Idx) (z : P) : Prop := z ∈ box o i ∧ (chart o i z).2.2 = 0

/-- `z` is outside the boxes or on a top face. -/
def Out (o : ℤ → ℝ) (z : P) : Prop := ∀ i, z ∈ box o i → (chart o i z).2.2 = 1 / 100

/-- First bottom face met by a line. -/
lemma first_hit {o : ℤ → ℝ} (ho : IsOffset o) {z : P} (hz : Out o z) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    {j : Idx} (hj : Bot o j (line z r₀)) :
    ∃ r₁ i, 0 ≤ r₁ ∧ r₁ ≤ r₀ ∧ Bot o i (line z r₁) ∧
      (∀ r ∈ Ico 0 r₁, ∀ i', chart o i' (line z r) ∉ Qo) ∧
      ((∃ i', z ∈ box o i') → 1 / 200 ≤ r₁) := by
  set T : Set ℝ := {r | 0 ≤ r ∧ ∃ i, Bot o i (line z r)} with hT
  have hne : T.Nonempty := ⟨r₀, h0, j, hj⟩
  have hbd : BddBelow T := ⟨0, fun r hr => hr.1⟩
  have hdisc : ∀ r ∈ T, ∀ r' ∈ T, |r - r'| ≤ 1 / 200 → r = r' := by
    rintro r ⟨-, i, hi⟩ r' ⟨-, i', hi'⟩ hr
    have : i = i' := line_sep ho (r := r' - r) hi.1
      (by rw [line_line, add_sub_cancel]; exact hi'.1) (by rwa [abs_sub_comm])
    subst this
    have h1 := hi.2; have h2 := hi'.2
    rw [chart_line] at h1 h2
    simp only at h1 h2
    linarith
  obtain ⟨r₁, hr₁, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf T < sInf T + 1 / 200 by linarith)
  have hmin : ∀ r ∈ T, r₁ ≤ r := by
    intro r hr
    by_contra hc; push Not at hc
    have h1 := csInf_le hbd hr
    have := hdisc r hr r₁ hr₁ (by rw [abs_le]; constructor <;> linarith)
    linarith
  obtain ⟨h01, i, hi⟩ := hr₁
  refine ⟨r₁, i, h01, hmin _ ⟨h0, j, hj⟩, hi, ?_, ?_⟩
  · intro r hr i' hq
    rw [chart_line] at hq
    obtain ⟨q1, q2, q3, q4, q5⟩ := hq
    simp only at q1 q2 q3 q4 q5
    rcases le_or_gt 0 (r - ((chart o i' z).2.2 + r)) with hc | hc
    · have : r₁ ≤ r - ((chart o i' z).2.2 + r) := by
        refine hmin _ ⟨hc, i', ?_, ?_⟩
        · change chart o i' _ ∈ Q
          rw [chart_line]
          exact ⟨q1.le, q2.le, q3.le, by simp only; linarith, by simp only; linarith⟩
        · rw [chart_line]; simp only; ring
      have := hr.2; linarith
    · have hb : z ∈ box o i' := ⟨q1.le, q2.le, q3.le, by linarith, by linarith [hr.1]⟩
      have := hz i' hb
      linarith [hr.1]
  · rintro ⟨i', hi'⟩
    by_contra hc; push Not at hc
    have := line_sep ho hi' hi.1 (by rw [abs_of_nonneg h01]; exact hc.le)
    subst this
    have h1 := hz _ hi'
    have h2 := hi.2
    rw [chart_line] at h2; simp only at h2
    linarith

section
variable {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} (ho : IsOffset o) {γ : ℝ → P}
  (hγ : ∀ t, HasDerivAt γ (X Y o (γ t)) t)
include hY ho hγ

/-- Off the boxes the orbit runs along a line. -/
lemma flight {t₀ b : ℝ}
    (h : ∀ r ∈ Ico 0 b, ∀ i, chart o i (line (γ t₀) r) ∉ Qo) :
    ∀ r ∈ Icc 0 b, γ (t₀ + r) = line (γ t₀) r := by
  refine sol_unique (X_contDiff hY ho) (f := fun r => γ (t₀ + r)) ?_ ?_ ?_ ?_
    (by simp [line_zero])
  · intro r _
    exact ((hγ (t₀ + r)).comp_const_add t₀ r).continuousAt.continuousWithinAt
  · intro r _
    exact (line_hasDerivAt _ r).continuousAt.continuousWithinAt
  · intro r _
    exact (hγ (t₀ + r)).comp_const_add t₀ r
  · intro r hr
    rw [X_eq_base hY (h r hr)]; exact line_hasDerivAt _ _

/-- The plug property for an orbit in a box. -/
lemma through {t₁ : ℝ} {i : Idx} (h : γ t₁ ∈ box o i) :
    (∀ t ≥ t₁, γ t ∈ box o i) ∨ ∃ t₂ ≥ t₁, (∀ t ∈ Icc t₁ t₂, γ t ∈ box o i) ∧
      (chart o i (γ t₂)).2.2 = 1 / 100 ∧
      ((chart o i (γ t₁)).2.2 = 0 → Rel (chart o i (γ t₁)) (chart o i (γ t₂))) := by
  obtain ⟨M, hM⟩ := hY.exists_bound
  obtain ⟨ζ, z0, z1⟩ := exists_sol hY.smooth hM (chart o i (γ t₁)) t₁
  have h' : chart o i (γ t₁) ∈ Q := h
  have hov : ∀ t ≥ t₁, 0 ≤ (ζ t).2.2 ∧ (ζ t).2.2 ≤ 1 / 100 → ζ t ∈ Q := fun t ht hh => by
    obtain ⟨a, b, c⟩ := stays_over hY z1 ht (by rw [z0]; exact ⟨h'.1, h'.2.1, h'.2.2.1⟩)
    exact ⟨a, b, c, hh⟩
  -- as long as `ζ` is between the two faces, the orbit is `ζ` carried to space
  have key : ∀ b, (∀ t ∈ Icc t₁ b, 0 ≤ (ζ t).2.2 ∧ (ζ t).2.2 ≤ 1 / 100) →
      ∀ t ∈ Icc t₁ b, chart o i (γ t) = ζ t := by
    intro b hb t ht
    have e : EqOn γ (fun t => unchart o i (ζ t)) (Icc t₁ b) := by
      refine Sol.follow (X_contDiff hY ho) hγ ?_ (by rw [z0, unchart_chart])
      intro t ht
      have hm : unchart o i (ζ t) ∈ box o i := by
        change chart o i _ ∈ Q
        rw [chart_unchart]; exact hov t ht.1 (hb t ht)
      rw [X_eq_push_of_mem hY ho hm]
      exact unchart_hasDerivAt (z1 t)
    rw [e ht, chart_unchart]
  have hin : ∀ b, (∀ t ∈ Icc t₁ b, 0 ≤ (ζ t).2.2 ∧ (ζ t).2.2 ≤ 1 / 100) →
      ∀ t ∈ Icc t₁ b, γ t ∈ box o i := fun b hb t ht => by
    change chart o i _ ∈ Q
    rw [key b hb t ht]; exact hov t ht.1 (hb t ht)
  rcases hY.trans ζ z1 t₁ (by rw [z0]; exact h'.2.2.2.1) (by rw [z0]; exact h'.2.2.2.2) with
    h2 | ⟨t₂, a1, a2, a3, a4⟩
  · exact Or.inl fun t ht => hin t (fun s hs => h2 s hs.1) t ⟨ht, le_rfl⟩
  · refine Or.inr ⟨t₂, a1, hin t₂ a2, ?_, fun h5 => ?_⟩
    · rw [key t₂ a2 t₂ ⟨a1, le_rfl⟩, a3]
    · rw [key t₂ a2 t₂ ⟨a1, le_rfl⟩]
      have := a4 (by rw [z0]; exact h5)
      rw [z0] at this
      exact rel_of this

omit hY hγ in
lemma out_of_top {z : P} {i : Idx} (h : z ∈ box o i) (h' : (chart o i z).2.2 = 1 / 100) :
    Out o z := by
  intro j hj
  have := box_disj ho hj h
  rw [this]; exact h'

/-- From a point outside the boxes, on a line that meets a closed gate at `r'`, the orbit is
trapped or arrives at a closed gate no later on that line. -/
lemma toGate {z : P} {r' : ℝ} {i' : Idx} (hb : Bot o i' (line z r'))
    (hg : InG (chart o i' (line z r'))) (n : ℕ) : ∀ t₁ r₁ : ℝ, 0 ≤ r₁ → γ t₁ = line z r₁ →
    Out o (γ t₁) → r₁ ≤ r' → r' - r₁ ≤ n / 100 →
    (∀ t ≥ t₁, dist (γ t) z ≤ 2 * r' + 7) ∨ ∃ t₂ ≥ t₁, ∃ r₂ ≥ r₁, ∃ i, r₂ ≤ r' ∧ γ t₂ = line z r₂ ∧
      Bot o i (γ t₂) ∧ InG (chart o i (γ t₂)) ∧ (∀ t ∈ Icc t₁ t₂, dist (γ t) z ≤ 2 * r' + 7) ∧
      ((∃ j, γ t₁ ∈ box o j) → t₁ + 1 / 200 ≤ t₂) := by
  induction n with
  | zero =>
    intro t₁ r₁ h0 h1 hO h2 h3
    have : r' = r₁ := by simp at h3; linarith
    subst this
    rw [← h1] at hb hg
    refine Or.inr ⟨t₁, le_rfl, r', le_rfl, i', le_rfl, h1, hb, hg, ?_, fun _ => ?_⟩
    · intro t ht
      have : t = t₁ := le_antisymm ht.2 ht.1
      rw [this, h1]
      have := dist_line z r' 0
      rw [line_zero, sub_zero, abs_of_nonneg h0] at this; linarith
    · have h4 := hO _ hb.1
      rw [hb.2] at h4; norm_num at h4
  | succ n ih =>
    intro t₁ r₁ h0 h1 hO h2 h3
    have hb' : Bot o i' (line (γ t₁) (r' - r₁)) := by rw [h1, line_line]; simpa using hb
    obtain ⟨r, i, r0, r1, hi, hfree, hgap⟩ := first_hit ho hO (by linarith) hb'
    have hfl := flight hY ho hγ hfree
    have hfl2 : ∀ t ∈ Icc t₁ (t₁ + r), dist (γ t) z ≤ 2 * r' := by
      intro t ht
      have h4 := hfl (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [add_sub_cancel] at h4
      rw [h4, h1, line_line]
      have h5 := dist_line z (r₁ + (t - t₁)) 0
      rw [line_zero, sub_zero, abs_of_nonneg (by linarith [ht.1])] at h5
      linarith [ht.2]
    have he : γ (t₁ + r) = line z (r₁ + r) := by rw [hfl r ⟨r0, le_rfl⟩, h1, line_line]
    rw [h1, line_line, ← he] at hi
    by_cases hG : InG (chart o i (γ (t₁ + r)))
    · exact Or.inr ⟨t₁ + r, by linarith, r₁ + r, by linarith, i, by linarith, he, hi, hG,
        fun t ht => by linarith [hfl2 t ht], fun h => by linarith [hgap h]⟩
    · have hnear : ∀ t, γ t ∈ box o i → dist (γ t) z ≤ 2 * r' + 7 := by
        intro t ht
        have h4 := box_diam ho ht hi.1
        have h5 := hfl2 (t₁ + r) ⟨by linarith, le_rfl⟩
        linarith [dist_triangle (γ t) (γ (t₁ + r)) z]
      have hpath : ∀ t, t₁ ≤ t → (t₁ + r ≤ t → γ t ∈ box o i) → dist (γ t) z ≤ 2 * r' + 7 := by
        intro t ht h4
        rcases le_total t (t₁ + r) with h5 | h5
        · linarith [hfl2 t ⟨ht, h5⟩]
        · exact hnear t (h4 h5)
      rcases through hY ho hγ hi.1 with htr | ⟨t₂, ht₂, hin, htop, hrel⟩
      · exact Or.inl fun t ht => hpath t ht (htr t)
      · have hbox := hin t₂ ⟨ht₂, le_rfl⟩
        have e2 : γ t₂ = line z (r₁ + r + 1 / 100) := by
          rcases hrel hi.2 with ⟨a1, a2, -⟩ | h4
          · apply chart_inj (o := o) (i := i)
            rw [← line_line, ← he, chart_line, hi.2]
            exact Prod.ext a1 (Prod.ext a2 (by simpa using htop))
          · exact absurd h4.1 hG
        have hr' : r₁ + r + 1 / 100 ≤ r' := by
          by_contra hc; push Not at hc
          have h6 : chart o i (line z r') = ((chart o i (γ (t₁ + r))).1,
              (chart o i (γ (t₁ + r))).2.1, r' - (r₁ + r)) := by
            have : line z r' = line (γ (t₁ + r)) (r' - (r₁ + r)) := by
              rw [he, line_line]; congr 1; ring
            rw [this, chart_line, hi.2, zero_add]
          have h7 : line z r' ∈ box o i := by
            change chart o i _ ∈ Q
            rw [h6]
            exact ⟨hi.1.1, hi.1.2.1, hi.1.2.2.1, by simp only; linarith, by simp only; linarith⟩
          have h8 := box_disj ho hb.1 h7
          subst h8
          rw [h6] at hg
          exact hG hg
        have hpt : ∀ t ∈ Icc t₁ t₂, dist (γ t) z ≤ 2 * r' + 7 := fun t ht =>
          hpath t ht.1 fun h => hin t ⟨h, ht.2⟩
        rcases ih t₂ _ (by linarith) e2 (out_of_top ho hbox htop) hr'
          (by push_cast at h3; linarith) with h | ⟨t₃, a1, r₃, a2, j, a3, a4, a5, a6, a7, a8⟩
        · refine Or.inl fun t ht => ?_
          rcases le_total t t₂ with h5 | h5
          · exact hpt t ⟨ht, h5⟩
          · exact h t h5
        · refine Or.inr ⟨t₃, by linarith, r₃, by linarith, j, a3, a4, a5, a6, ?_, ?_⟩
          · intro t ht
            rcases le_total t t₂ with h5 | h5
            · exact hpt t ⟨ht.1, h5⟩
            · exact a7 t ⟨h5, ht.2⟩
          · intro _
            have := a8 ⟨i, hbox⟩
            linarith

/-- The orbit leaves box `i` at time `t`, bound for the lattice step `d`. -/
def Ex (o : ℤ → ℝ) (γ : ℝ → P) (t : ℝ) (i : Idx) (d : ℤ × ℤ) : Prop :=
  γ t ∈ box o i ∧ (chart o i (γ t)).2.2 = 1 / 100 ∧ 0 < (chart o i (γ t)).1 ∧
    (chart o i (γ t)).1 < 6 ∧ |(chart o i (γ t)).2.1| < 1 / 2 ∧
    Fwd (chart o i (γ t)).1 (chart o i (γ t)).2.1 d

omit hY ho hγ in
lemma chart_add (k : ℤ) (q e : ℤ × ℤ) (z : P) : chart o (k, q + e) z = ((chart o (k, q) z).1,
    (chart o (k, q) z).2.1 - loff (chart o (k, q) z).1 e,
    (chart o (k, q) z).2.2 - lprog (chart o (k, q) z).1 e) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [chart, loff, lprog, off, prog, U1_per, U2_per, V1_per, V2_per, Prod.fst_add,
      Prod.snd_add] <;> push_cast <;> ring

/-- Crossing a gate. -/
lemma cross {t₁ : ℝ} {i : Idx} (hb : Bot o i (γ t₁)) (hg : InG (chart o i (γ t₁))) :
    (∀ t ≥ t₁, γ t ∈ box o i) ∨ ∃ t₂ ≥ t₁, (∀ t ∈ Icc t₁ t₂, γ t ∈ box o i) ∧
      ∃ d, Bwd (chart o i (γ t₁)).1 (chart o i (γ t₁)).2.1 d ∧ Ex o γ t₂ i d := by
  rcases through hY ho hγ hb.1 with h | ⟨t₂, h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨t₂, h1, h2, ?_⟩
    rcases h4 hb.2 with h5 | ⟨-, a1, a2, a3, d, a4, a5⟩
    · exact absurd hg h5.2.2
    · exact ⟨d, a4, h2 t₂ ⟨h1, le_rfl⟩, h3, a1, a2, a3, a5⟩

/-- One step: from an exit of box `(k, q)` bound for `d`, the orbit is trapped or leaves box
`(k, q + d)` bound for `-d`, staying near the starting point or in the second box. -/
lemma step {t : ℝ} {k : ℤ} {q d : ℤ × ℤ} (h : Ex o γ t (k, q) d) :
    (∃ w ∈ box o (k, q + d), dist w (γ t) ≤ 24) ∧
    ((∀ t' ≥ t, dist (γ t') (γ t) ≤ 31 ∨ γ t' ∈ box o (k, q + d)) ∨
      ∃ t₂ ≥ t + 1 / 200, (∀ t' ∈ Icc t t₂, dist (γ t') (γ t) ≤ 31 ∨ γ t' ∈ box o (k, q + d)) ∧
        Ex o γ t₂ (k, q + d) (-d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set z := γ t with hz
  have hc := chart_add (o := o) k q d z
  set x := (chart o (k, q) z).1 with hx
  set s := (chart o (k, q) z).2.1 with hs
  have hd10 : lprog x d ≤ 12 := by
    obtain ⟨e, e1, e2, e3⟩ := exists_target x (0 * U1 x - s * V2 x) (0 * U2 x + s * V1 x)
    obtain ⟨k1, k2⟩ := off_prog x s 0
    rw [k1] at e1; rw [k2, sub_zero] at e2 e3
    by_contra hcon; push Not at hcon
    have := h6.2.2 e (by linarith) (by linarith)
    linarith
  have hlow : 1 / 100 ≤ lprog x d := by
    by_contra hcon; push Not at hcon
    have hm : z ∈ box o (k, q + d) := by
      change chart o _ z ∈ Q
      rw [hc, h2]
      exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith [h6.1],
        by simp only; linarith, by simp only; linarith [h6.2.1]⟩
    have h7 := h6.2.1
    have h8 := box_disj ho hm h1
    simp only [Prod.mk.injEq, true_and, add_eq_left] at h8
    rw [h8] at h7
    simp [lprog, prog] at h7
  set r' := lprog x d - 1 / 100 with hr'
  have hcl : ∀ r, chart o (k, q + d) (line z r) = (x, s - loff x d, 1 / 100 - lprog x d + r) := by
    intro r; rw [chart_line, hc, h2]
  have hB : Bot o (k, q + d) (line z r') := by
    refine ⟨?_, by rw [hcl]; simp only [hr']; ring⟩
    change chart o _ _ ∈ Q
    rw [hcl]
    exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith [h6.1],
      by simp only [hr']; linarith, by simp only [hr']; linarith⟩
  have hG : InG (chart o (k, q + d) (line z r')) := by
    rw [hcl]; exact ⟨h3.le, h4.le, h6.1.le⟩
  refine ⟨⟨_, hB.1, ?_⟩, ?_⟩
  · have := dist_line z r' 0
    rw [line_zero, sub_zero, abs_of_nonneg (by linarith)] at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((r' - 0) * 100)
  rcases toGate hY ho hγ hB hG n t 0 le_rfl (by rw [line_zero]) (out_of_top ho h1 h2)
    (by linarith) (by linarith) with h | ⟨t₂, a1, r₂, a2, ⟨k', q'⟩, a3, a4, a5, a6, a7, a8⟩
  · exact Or.inl fun t' ht' => Or.inl (by linarith [h t' ht'])
  -- the gate reached is the one at `d`
  have hk : k' = k := by
    have g1 := a6.1; have g2 := a6.2.1
    have g3 : (γ t₂).1 = z.1 := by rw [a4]; rfl
    have hx' : x = z.1 - 6 * k := rfl
    simp only [chart, g3] at g1 g2
    rw [hx'] at h3 h4
    have b1 : (k' : ℝ) < k + 1 := by
      by_contra hcon; push Not at hcon; nlinarith
    have b2 : (k : ℝ) < k' + 1 := by
      by_contra hcon; push Not at hcon; nlinarith
    have b1' : k' < k + 1 := by exact_mod_cast b1
    have b2' : k < k' + 1 := by exact_mod_cast b2
    omega
  subst hk
  obtain ⟨e, rfl⟩ : ∃ e, q' = q + e := ⟨q' - q, by abel⟩
  have hce : chart o (k', q + e) (γ t₂) = (x, s - loff x e, 1 / 100 - lprog x e + r₂) := by
    rw [a4, chart_line, chart_add, h2]
  have he0 : 1 / 100 - lprog x e + r₂ = 0 := by have := a5.2; rwa [hce] at this
  have heW : |s - loff x e| ≤ 1 / 2 := by have := a6.2.2; rwa [hce] at this
  have hed : e = d := by
    rcases lt_or_eq_of_le (show lprog x e ≤ lprog x d by linarith) with h7 | h7
    · exact absurd (h6.2.2 e (by linarith) h7) (not_lt.2 heW)
    · exact no_tie h7 h6.1.le heW
  subst hed
  have hpath : ∀ t', t ≤ t' → (t₂ ≤ t' → γ t' ∈ box o (k', q + e)) →
      dist (γ t') z ≤ 31 ∨ γ t' ∈ box o (k', q + e) := by
    intro t' ht' h7
    rcases le_total t' t₂ with h8 | h8
    · exact Or.inl (by linarith [a7 t' ⟨ht', h8⟩])
    · exact Or.inr (h7 h8)
  rcases cross hY ho hγ a5 a6 with h7 | ⟨t₃, b1, b2, d', b3, b4⟩
  · exact Or.inl fun t' ht' => hpath t' ht' (h7 t')
  · right
    have h8 : Bwd x (s - loff x e) (-e) := h6.pair h5
    rw [hce] at b3
    have := h8.unique b3
    subst this
    exact ⟨t₃, by linarith [a8 ⟨_, h1⟩], fun t' ht' => hpath t' ht'.1 fun h => b2 t' ⟨h, ht'.2⟩, b4⟩

/-- After an exit from a gate the orbit moves between two boxes for ever. -/
lemma two_boxes (n : ℕ) : ∀ (t : ℝ) (k : ℤ) (q d : ℤ × ℤ), Ex o γ t (k, q) d →
    ∀ t' ∈ Icc t (t + n / 200), ∃ w, dist (γ t') w ≤ 31 ∧
      (w ∈ box o (k, q) ∨ w ∈ box o (k, q + d)) := by
  induction n with
  | zero =>
    intro t k q d h t' ht'
    have : t' = t := le_antisymm (by simpa using ht'.2) ht'.1
    exact ⟨γ t, by simp [this], Or.inl h.1⟩
  | succ n ih =>
    intro t k q d h t' ht'
    have near : dist (γ t') (γ t) ≤ 31 ∨ γ t' ∈ box o (k, q + d) → ∃ w, dist (γ t') w ≤ 31 ∧
        (w ∈ box o (k, q) ∨ w ∈ box o (k, q + d)) := by
      rintro (h1 | h1)
      · exact ⟨_, h1, Or.inl h.1⟩
      · exact ⟨_, by simp, Or.inr h1⟩
    rcases (step hY ho hγ h).2 with h1 | ⟨t₂, a1, a2, a3⟩
    · exact near (h1 t' ht'.1)
    · rcases le_total t' t₂ with h2 | h2
      · exact near (a2 t' ⟨ht'.1, h2⟩)
      · have h3 := ht'.2
        push_cast at h3
        obtain ⟨w, w1, w2⟩ := ih t₂ k (q + d) (-d) a3 t' ⟨h2, by linarith⟩
        rw [add_neg_cancel_right] at w2
        exact ⟨w, w1, w2.symm⟩

lemma after_exit {t : ℝ} {i : Idx} {d : ℤ × ℤ} (h : Ex o γ t i d) :
    ∀ t' ≥ t, dist (γ t') (γ t) ≤ 70 := by
  intro t' ht'
  obtain ⟨k, q⟩ := i
  obtain ⟨n, hn⟩ := exists_nat_ge ((t' - t) * 200)
  obtain ⟨w, w1, w2⟩ := two_boxes hY ho hγ n t k q d h t' ⟨ht', by linarith⟩
  obtain ⟨v, v1, v2⟩ := (step hY ho hγ h).1
  have h3 := dist_triangle (γ t') w (γ t)
  rcases w2 with h4 | h4
  · linarith [box_diam ho h4 h.1]
  · linarith [box_diam ho h4 v1, dist_triangle w v (γ t)]

/-- From a point outside the boxes. -/
lemma after_out {t : ℝ} (h : Out o (γ t)) : ∀ t' ≥ t, dist (γ t') (γ t) ≤ 110 := by
  set z := γ t with hz
  set k := ⌊z.1 / 6⌋ with hk
  have k1 : 0 ≤ z.1 - 6 * k := by have := Int.floor_le (z.1 / 6); rw [← hk] at this; linarith
  have k2 : z.1 - 6 * k ≤ 6 := by
    have := (Int.lt_floor_add_one (z.1 / 6)).le; rw [← hk] at this; linarith
  obtain ⟨d, d1, d2, d3⟩ := exists_target z.1 z.2.1 z.2.2
  have ho1 := abs_le.1 (ho.bound k)
  set r' := lprog z.1 d - prog z.1 z.2.1 z.2.2 + o k with hr'
  have hc : chart o (k, d) (line z r') = (z.1 - 6 * k,
      off z.1 z.2.1 z.2.2 - loff z.1 d, 0) := by
    rw [chart_line]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      simp only [chart, hr', lprog, loff, off, prog] <;> ring
  have hB : Bot o (k, d) (line z r') := by
    refine ⟨?_, by rw [hc]⟩
    change chart o _ _ ∈ Q
    rw [hc]
    exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; norm_num, by simp only; norm_num⟩
  have hG : InG (chart o (k, d) (line z r')) := by
    rw [hc]; exact ⟨k1, k2, by simp only; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((r' - 0) * 100)
  rcases toGate hY ho hγ hB hG n t 0 le_rfl (by rw [line_zero]) h
    (by linarith) (by linarith) with h | ⟨t₂, a1, r₂, a2, i, a3, a4, a5, a6, a7, a8⟩
  · exact fun t' ht' => by linarith [h t' ht']
  have b := a7 t₂ ⟨a1, le_rfl⟩
  have hin : ∀ t', γ t' ∈ box o i → dist (γ t') z ≤ 39 := fun t' h1 => by
    linarith [box_diam ho h1 a5.1, dist_triangle (γ t') (γ t₂) z]
  intro t' ht'
  rcases le_total t' t₂ with h1 | h1
  · linarith [a7 t' ⟨ht', h1⟩]
  rcases cross hY ho hγ a5 a6 with h2 | ⟨t₃, b1, b2, d', b3, b4⟩
  · linarith [hin t' (h2 t' h1)]
  · rcases le_total t' t₃ with h2 | h2
    · linarith [hin t' (b2 t' ⟨h1, h2⟩)]
    · linarith [after_exit hY ho hγ b4 t' h2, hin t₃ b4.1, dist_triangle (γ t') (γ t₃) z]

lemma forward (t : ℝ) : ∀ t' ≥ t, dist (γ t') (γ t) ≤ 117 := by
  by_cases h : Out o (γ t)
  · exact fun t' ht' => by linarith [after_out hY ho hγ h t' ht']
  · simp only [Out, not_forall] at h
    obtain ⟨i, hi, -⟩ := h
    intro t' ht'
    rcases through hY ho hγ hi with h | ⟨t₂, h1, h2, h3, -⟩
    · linarith [box_diam ho (h t' ht') hi]
    · have h4 := h2 t₂ ⟨h1, le_rfl⟩
      rcases le_total t' t₂ with h5 | h5
      · linarith [box_diam ho (h2 t' ⟨ht', h5⟩) hi]
      · linarith [after_out hY ho hγ (out_of_top ho h4 h3) t' h5, box_diam ho h4 hi,
          dist_triangle (γ t') (γ t₂) (γ t)]

/-- Every orbit of the glued field has diameter at most `117`. -/
theorem orbit_bounded (s t : ℝ) : dist (γ s) (γ t) ≤ 117 := by
  rcases le_total s t with h | h
  · rw [dist_comm]; exact forward hY ho hγ s t h
  · exact forward hY ho hγ t s h

end

end Scottish110
