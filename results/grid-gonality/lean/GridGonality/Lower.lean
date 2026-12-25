import GridGonality.Defs

/-! The general lower bound: isoperimetry and burning imply a bound on gonality. -/

open Finset
open scoped Classical

namespace GridGonality
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem bd_eq_sum_int (S : Finset V) :
    (bd G S : ℤ) = ∑ u ∈ S, ∑ w ∈ Sᶜ, if G.Adj u w then (1 : ℤ) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, bd]
  congr 2
  ext p
  simp [and_assoc]

theorem bd_eq_sum_degIn (U : Finset V) : bd G U = ∑ v ∈ Uᶜ, degIn G U v := by
  have h := bd_eq_sum_int G U
  rw [Finset.sum_comm] at h
  have h2 : (bd G U : ℤ) = ((∑ v ∈ Uᶜ, degIn G U v : ℕ) : ℤ) := by
    rw [h]; push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degIn, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun w _ => by simp only [G.adj_comm]
  exact_mod_cast h2

theorem bd_le_of_closed {c : V → ℕ} {U : Finset V} (h : Closed G c U) : bd G U ≤ ∑ v, c v := by
  rw [bd_eq_sum_degIn]
  exact (Finset.sum_le_sum fun v hv => h v (by simpa using hv)).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

theorem mem_burnt (c : V → ℕ) (q : V) : q ∈ burnt G c q := by
  simp only [burnt, mem_filter, mem_univ, true_and]
  exact fun U hq _ => hq

theorem burnt_subset {c : V → ℕ} {q : V} {U : Finset V} (hq : q ∈ U) (hU : Closed G c U) :
    burnt G c q ⊆ U := by
  intro v hv
  simp only [burnt, mem_filter, mem_univ, true_and] at hv
  exact hv U hq hU

theorem burnt_closed (c : V → ℕ) (q : V) : Closed G c (burnt G c q) := by
  intro v hv
  have hv' : ¬ ∀ U : Finset V, q ∈ U → Closed G c U → v ∈ U := by
    simpa only [burnt, mem_filter, mem_univ, true_and] using hv
  push Not at hv'
  obtain ⟨U, hq, hU, hvU⟩ := hv'
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (burnt_subset G hq hU))).trans (hU v hvU)

theorem sum_lap_eq (S : Finset V) (f : V → ℤ) :
    ∑ u ∈ S, lap G f u = ∑ u ∈ S, ∑ w ∈ Sᶜ, if G.Adj u w then f u - f w else 0 := by
  have hz : ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then f u - f w else 0) = 0 := by
    have h1 : ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then f u - f w else 0)
        = - ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then f u - f w else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : G.Adj u w
      · simp [h, h.symm]
      · rw [ite_eq_right h, ite_eq_right fun h' : G.Adj w u => h h'.symm, neg_zero]
    linarith
  have h2 : ∀ u, lap G f u = ∑ w ∈ S, (if G.Adj u w then f u - f w else 0)
      + ∑ w ∈ Sᶜ, (if G.Adj u w then f u - f w else 0) := fun u =>
    (Finset.sum_add_sum_compl S _).symm
  simp only [h2, Finset.sum_add_distrib, hz, zero_add]

theorem sum_lap_univ (f : V → ℤ) : ∑ u, lap G f u = 0 := by
  have := sum_lap_eq G univ f; simpa using this

/-- The scripts `f` for which `D - Δf` is effective. -/
def Eff (D f : V → ℤ) : Prop := ∀ v, lap G f v ≤ D v

/-- Upper level set. -/
noncomputable def lev (f : V → ℤ) (t : ℤ) : Finset V := univ.filter fun v => t ≤ f v

variable {G}

theorem cut_sum_le {D f : V → ℤ} (hD : ∀ v, 0 ≤ D v) (hf : Eff G D f) (t : ℤ) :
    ∑ u ∈ lev f t, ∑ w ∈ (lev f t)ᶜ, (if G.Adj u w then f u - f w else 0) ≤ ∑ v, D v := by
  rw [← sum_lap_eq]
  exact (Finset.sum_le_sum fun v _ => hf v).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hD v)

theorem bd_lev_le {D f : V → ℤ} (hD : ∀ v, 0 ≤ D v) (hf : Eff G D f) (t : ℤ) :
    (bd G (lev f t) : ℤ) ≤ ∑ v, D v := by
  refine le_trans ?_ (cut_sum_le hD hf t)
  rw [bd_eq_sum_int]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => ?_
  simp only [lev, mem_filter, mem_univ, true_and, mem_compl] at hu hw
  split_ifs <;> omega

theorem edge_diff_le {D f : V → ℤ} (hD : ∀ v, 0 ≤ D v) (hf : Eff G D f) {u w : V}
    (h : G.Adj u w) : f u - f w ≤ ∑ v, D v := by
  by_cases hlt : f u ≤ f w
  · have := Finset.sum_nonneg fun v (_ : v ∈ (univ : Finset V)) => hD v
    omega
  · refine le_trans ?_ (cut_sum_le hD hf (f u))
    have nn : ∀ a ∈ lev f (f u), ∀ b ∈ (lev f (f u))ᶜ,
        (0 : ℤ) ≤ if G.Adj a b then f a - f b else 0 := by
      intro a ha b hb
      simp only [lev, mem_filter, mem_univ, true_and, mem_compl] at ha hb
      split_ifs <;> omega
    have hu : u ∈ lev f (f u) := by simp [lev]
    have hw : w ∈ (lev f (f u))ᶜ := by simp [lev]; omega
    calc f u - f w = if G.Adj u w then f u - f w else 0 := by simp [h]
      _ ≤ ∑ b ∈ (lev f (f u))ᶜ, (if G.Adj u b then f u - f b else 0) :=
          Finset.single_le_sum (f := fun b => if G.Adj u b then f u - f b else 0)
            (fun b hb => nn u hu b hb) hw
      _ ≤ _ := Finset.single_le_sum
            (f := fun a => ∑ b ∈ (lev f (f u))ᶜ, (if G.Adj a b then f a - f b else 0))
            (fun a ha => Finset.sum_nonneg fun b hb => nn a ha b hb) hu

theorem walk_diff_le {D f : V → ℤ} (hD : ∀ v, 0 ≤ D v) (hf : Eff G D f) {u w : V}
    (p : G.Walk u w) : f u - f w ≤ p.length * ∑ v, D v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := edge_diff_le hD hf h
    simp only [SimpleGraph.Walk.length_cons]; push_cast; linarith

theorem lap_sub_const (f : V → ℤ) (t : ℤ) (v : V) : lap G (fun x => f x - t) v = lap G f v := by
  unfold lap; exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring

theorem lap_max_le {D f g : V → ℤ} (hf : Eff G D f) (hg : Eff G D g) :
    Eff G D (fun v => max (f v) (g v)) := by
  intro v
  rcases le_total (g v) (f v) with h | h
  · refine le_trans (Finset.sum_le_sum fun w _ => ?_) (hf v)
    have := le_max_left (f w) (g w)
    simp only [max_eq_left h]; split_ifs <;> omega
  · refine le_trans (Finset.sum_le_sum fun w _ => ?_) (hg v)
    have := le_max_right (f w) (g w)
    simp only [max_eq_right h]; split_ifs <;> omega

/-- Normalized effective scripts. -/
def Norm (G : SimpleGraph V) (D f : V → ℤ) : Prop :=
  Eff G D f ∧ 4 * (univ.filter fun v => 0 < f v).card < Fintype.card V ∧
    4 * (univ.filter fun v => f v < 0).card < Fintype.card V

/-- Lower bound from the cut dichotomy and the burning property. -/
theorem lower_bound (hconn : G.Connected) (K : ℕ)
    (hiso : ∀ S : Finset V, bd G S < K →
      4 * S.card < Fintype.card V ∨ 3 * Fintype.card V < 4 * S.card)
    (hburn : ∀ c : V → ℕ, ∑ v, c v < K → ∃ q, c q = 0 ∧
      ∀ U : Finset V, q ∈ U → Closed G c U → 3 * Fintype.card V < 4 * U.card)
    (D₀ : V → ℤ) (hr₀ : PosRank G D₀) : (K : ℤ) ≤ ∑ v, D₀ v := by
  by_contra hlt
  push Not at hlt
  have := hconn.nonempty
  have hN : 0 < Fintype.card V := Fintype.card_pos
  -- replace by an effective divisor
  obtain ⟨D, ⟨f₀, hf₀⟩, hD, -⟩ := hr₀ (Classical.arbitrary V)
  have hdeg : ∑ v, D v = ∑ v, D₀ v := by
    simp only [hf₀, Finset.sum_sub_distrib, sum_lap_univ, sub_zero]
  have hK : ∑ v, D v < K := by rw [hdeg]; exact hlt
  have lapadd : ∀ (a b : V → ℤ) v, lap G (fun x => a x - b x) v = lap G a v - lap G b v := by
    intro a b v; unfold lap; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hr : ∀ q, ∃ h, Eff G D h ∧ 1 ≤ D q - lap G h q := by
    intro q
    obtain ⟨E, ⟨f, hf⟩, hE, hq⟩ := hr₀ q
    refine ⟨fun x => f x - f₀ x, fun v => ?_, ?_⟩
    · have := hE v; have := hf v; have := hf₀ v; rw [lapadd]; linarith
    · have := hf q; have := hf₀ q; rw [lapadd]; linarith
  have dich : ∀ f, Eff G D f → ∀ t, 4 * (lev f t).card < Fintype.card V ∨
      3 * Fintype.card V < 4 * (lev f t).card := by
    intro f hf t
    apply hiso
    have := bd_lev_le hD hf t
    exact_mod_cast this.trans_lt hK
  have compl_card : ∀ (f : V → ℤ) t, (univ.filter fun v => f v < t).card + (lev f t).card
      = Fintype.card V := by
    intro f t
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => f v < t)
    simpa [lev, not_lt] using this
  -- normalization
  have normalize : ∀ f, Eff G D f → ∃ t : ℤ, Norm G D (fun x => f x - t) := by
    intro f hf
    obtain ⟨a, ha⟩ := Finite.exists_min f
    obtain ⟨b, hb⟩ := Finite.exists_max f
    have ex : ∃ t : ℤ, 3 * Fintype.card V < 4 * (lev f t).card := by
      refine ⟨f a, ?_⟩
      have : lev f (f a) = univ := by ext v; simp [lev, ha v]
      rw [this, Finset.card_univ]; omega
    have bdd : ∀ t : ℤ, 3 * Fintype.card V < 4 * (lev f t).card → t ≤ f b := by
      intro t ht
      have hne : (lev f t).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      simp only [lev, mem_filter, mem_univ, true_and] at hv
      exact hv.trans (hb v)
    obtain ⟨t, ht, hmax⟩ := Int.exists_greatest_of_bdd ⟨f b, bdd⟩ ex
    refine ⟨t, fun v => by rw [lap_sub_const]; exact hf v, ?_, ?_⟩
    · have h1 : (univ.filter fun v => 0 < f v - t) = lev f (t + 1) := by
        ext v; simp only [lev, mem_filter, mem_univ, true_and]; omega
      rw [h1]
      rcases dich f hf (t + 1) with h | h
      · exact h
      · have := hmax _ h; omega
    · have h1 : (univ.filter fun v => f v - t < 0) = univ.filter fun v => f v < t := by
        ext v; simp only [mem_filter, mem_univ, true_and]; omega
      have := compl_card f t
      rw [h1]; omega
  -- closure under maxima
  have hmaxN : ∀ f g, Norm G D f → Norm G D g → Norm G D (fun v => max (f v) (g v)) := by
    rintro f g ⟨hf, hf1, hf2⟩ ⟨hg, hg1, hg2⟩
    have hh := lap_max_le hf hg
    refine ⟨hh, ?_, ?_⟩
    · have h1 : (univ.filter fun v => 0 < max (f v) (g v)) = lev (fun v => max (f v) (g v)) 1 := by
        ext v; simp only [lev, mem_filter, mem_univ, true_and]; omega
      have h2 : (univ.filter fun v => 0 < max (f v) (g v)) ⊆
          (univ.filter fun v => 0 < f v) ∪ (univ.filter fun v => 0 < g v) := by
        intro v; simp only [mem_union, mem_filter, mem_univ, true_and, lt_max_iff]; exact id
      have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      have h4 := dich _ hh 1
      rw [h1] at h3 ⊢
      omega
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_le_card ?_)) hf2
      intro v; simp only [mem_filter, mem_univ, true_and]; omega
  -- a uniform bound, hence a greatest element
  have hzero : Norm G D (fun _ => 0) := by
    refine ⟨fun v => by simpa [lap] using hD v, by simpa using hN, by simpa using hN⟩
  let B : ℤ := ∑ u, ∑ w, (G.dist u w : ℤ) * ∑ v, D v
  have hdnn : 0 ≤ ∑ v, D v := Finset.sum_nonneg fun v _ => hD v
  have hbound : ∀ f, Norm G D f → ∀ v, f v ≤ B := by
    rintro f ⟨hf, hf1, hf2⟩ v
    have : ∃ z, f z = 0 := by
      by_contra hne
      push Not at hne
      have h1 : (univ : Finset V) ⊆ (univ.filter fun v => 0 < f v) ∪ (univ.filter fun v => f v < 0) := by
        intro x _
        have := hne x
        simp only [mem_union, mem_filter, mem_univ, true_and]; omega
      have h3 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ] at h3; omega
    obtain ⟨z, hz⟩ := this
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v z
    have h1 := walk_diff_le hD hf p
    rw [hp, hz, sub_zero] at h1
    refine h1.trans ?_
    calc (G.dist v z : ℤ) * ∑ v, D v ≤ ∑ w, (G.dist v w : ℤ) * ∑ v, D v :=
          Finset.single_le_sum (f := fun w => (G.dist v w : ℤ) * ∑ v, D v)
            (fun w _ => by positivity) (mem_univ z)
      _ ≤ B := Finset.single_le_sum (f := fun u => ∑ w, (G.dist u w : ℤ) * ∑ v, D v)
            (fun u _ => Finset.sum_nonneg fun w _ => by positivity) (mem_univ v)
  obtain ⟨s, ⟨F, hF, hFs⟩, hs⟩ := Int.exists_greatest_of_bdd
    (P := fun s => ∃ f, Norm G D f ∧ ∑ v, f v = s)
    ⟨∑ _v : V, B, fun s ⟨f, hf, hfs⟩ => hfs ▸ Finset.sum_le_sum fun v _ => hbound f hf v⟩
    ⟨_, _, hzero, rfl⟩
  have hFmax : ∀ g, Norm G D g → ∀ v, g v ≤ F v := by
    intro g hg v
    by_contra hv
    push Not at hv
    have h1 := hs _ ⟨_, hmaxN F g hF hg, rfl⟩
    have h2 : ∑ v, F v < ∑ v, max (F v) (g v) :=
      Finset.sum_lt_sum (fun x _ => le_max_left _ _) ⟨v, mem_univ v, lt_max_of_lt_right hv⟩
    omega
  -- the canonical divisor
  let c : V → ℕ := fun v => (D v - lap G F v).toNat
  have hc : ∀ v, (c v : ℤ) = D v - lap G F v := fun v =>
    Int.toNat_of_nonneg (by have := hF.1 v; linarith)
  have hcsum : ((∑ v, c v : ℕ) : ℤ) = ∑ v, D v := by
    push_cast; simp only [hc, Finset.sum_sub_distrib, sum_lap_univ, sub_zero]
  have hcK : ∑ v, c v < K := by exact_mod_cast hcsum ▸ hK
  obtain ⟨q, hq0, hq⟩ := hburn c hcK
  obtain ⟨h, hh, hhq⟩ := hr q
  obtain ⟨t, hg⟩ := normalize h hh
  set g : V → ℤ := fun x => h x - t with hgdef
  have hgF := hFmax g hg
  have hgq : 1 ≤ D q - lap G g q := by rw [hgdef, lap_sub_const]; exact hhq
  let U : Finset V := univ.filter fun v => g v < F v
  have hdiff : ∀ v, v ∉ U → lap G F v - lap G g v ≤ -(degIn G U v : ℤ) := by
    intro v hv
    have hv' : g v = F v := by
      simp only [U, mem_filter, mem_univ, true_and, not_lt] at hv
      exact le_antisymm (hgF v) hv
    rw [← lapadd]
    have : (degIn G U v : ℤ) = ∑ w, if G.Adj v w ∧ w ∈ U then (1 : ℤ) else 0 := by
      rw [degIn, Finset.sum_boole]; congr 2; ext w; simp [and_comm]
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := hgF w
    by_cases ha : G.Adj v w <;> by_cases hw : w ∈ U
    · have hw' : g w < F w := by simpa [U] using hw
      simp only [ha, hw, and_self, ite_true]; omega
    · simp only [ha, hw, and_false, ite_true, ite_false]; omega
    · simp [ha]
    · simp [ha]
  have hclosed : Closed G c U := by
    intro v hv
    have h1 := hdiff v hv
    have h2 := hg.1 v
    have h3 := hc v
    have : (degIn G U v : ℤ) ≤ c v := by linarith
    exact_mod_cast this
  have hqU : q ∈ U := by
    by_contra hqU
    have h1 := hdiff q hqU
    have h3 := hc q
    rw [hq0] at h3; push_cast at h3
    have : (0 : ℤ) ≤ degIn G U q := by positivity
    linarith
  have h1 := hq U hqU hclosed
  have h2 : U ⊆ (univ.filter fun v => g v < 0) ∪ (univ.filter fun v => 0 < F v) := by
    intro v; simp only [U, mem_union, mem_filter, mem_univ, true_and]; omega
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 := hg.2.2
  have h5 := hF.2.1
  omega

end GridGonality
