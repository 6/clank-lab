import BoundedTreewidth.Width
import BoundedTreewidth.Statements

/-!
# Cliques and balanced bags
-/

namespace BTW

theorem widthClassExists (t : ℕ) : WidthClassExists t := ⟨widthClass t, fun _ _ _ => Iff.rfl⟩

theorem linearCliques (t : ℕ) : LinearCliques t := by
  classical
  refine ⟨(t + 1) ^ (t + 1), fun V _ G hG s hs => ?_⟩
  rcases isEmpty_or_nonempty {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)} with he | ⟨⟨f₀⟩⟩
  · simp
  have hs0 : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨H, k, hle, hk, -⟩ := hG.exists_elim (f₀.1 ⟨0, hs⟩)
  -- a clique lies in the bag of its first vertex
  have hbag : ∀ f : {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)}, ∃ v, ∀ i,
      f.1 i ∈ Elim.bag H k v := by
    intro f
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => k (f.1 i)
    refine ⟨f.1 i₀, fun i => Elim.mem_bag.2 ?_⟩
    by_cases h : i = i₀
    · exact .inl (by rw [h])
    · have hadj := f.2 i₀ i (Ne.symm h)
      exact .inr ⟨hle hadj, lt_of_le_of_ne (hi₀ i) fun he => G.ne_of_adj hadj (hk.inj he)⟩
  choose v hv using hbag
  have hinj : ∀ f : {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)},
      Function.Injective f.1 := fun f i j hij => by
    by_contra h
    exact G.ne_of_adj (f.2 i j h) hij
  have hst : s ≤ t + 1 := by
    have h1 : Function.Injective fun i => (⟨f₀.1 i, hv f₀ i⟩ : Elim.bag H k (v f₀)) :=
      fun i j hij => hinj f₀ (congrArg Subtype.val hij)
    have := Fintype.card_le_of_injective _ h1
    rw [Fintype.card_fin, Fintype.card_coe] at this
    exact this.trans (hk.card_bag _)
  let F : {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)} →
      Σ v : V, (Fin s → Elim.bag H k v) := fun f => ⟨v f, fun i => ⟨f.1 i, hv f i⟩⟩
  have hF : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    funext i
    have : ∀ (x y : Σ v : V, (Fin s → Elim.bag H k v)), x = y → (x.2 i : V) = y.2 i := by
      rintro x _ rfl; rfl
    exact this _ _ hfg
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ v : V, Fintype.card (Fin s → Elim.bag H k v)
      ≤ ∑ _v : V, (t + 1) ^ (t + 1) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (hk.card_bag v) s).trans
          (Nat.pow_le_pow_right (Nat.succ_pos t) hst)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ### Balanced bags -/

section desc
variable {V : Type}

/-- `u` is a descendant of `c`. -/
def Desc' (par : V → V) (r c u : V) : Prop := ∃ m, par^[m] u = c ∧ ∀ l < m, par^[l] u ≠ r

variable {par : V → V} {r : V}

theorem Desc'.refl (c : V) : Desc' par r c c := ⟨0, rfl, fun _ h => by omega⟩

theorem Desc'.step {c u : V} (hu : u ≠ r) (h : Desc' par r c (par u)) : Desc' par r c u := by
  obtain ⟨m, hm, hl⟩ := h
  refine ⟨m + 1, by rwa [Function.iterate_succ_apply], fun l hlm => ?_⟩
  cases l with
  | zero => exact hu
  | succ l => rw [Function.iterate_succ_apply]; exact hl l (by omega)

theorem Desc'.cases {c u : V} (h : Desc' par r c u) :
    u = c ∨ (u ≠ r ∧ Desc' par r c (par u)) := by
  obtain ⟨m, hm, hl⟩ := h
  cases m with
  | zero => exact .inl hm
  | succ m =>
    refine .inr ⟨hl 0 (by omega), m, by rwa [Function.iterate_succ_apply] at hm, fun l hlm => ?_⟩
    have := hl (l + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem Desc'.trans {a b c : V} (h : Desc' par r a b) (h' : Desc' par r b c) :
    Desc' par r a c := by
  obtain ⟨m, hm, hl⟩ := h'
  induction m generalizing c with
  | zero => have : c = b := hm; rwa [this]
  | succ m ih =>
    refine Desc'.step (hl 0 (by omega)) (ih (by rwa [Function.iterate_succ_apply] at hm)
      fun l hlm => ?_)
    have := hl (l + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

/-- A proper descendant of `v` is a descendant of a child of `v`. -/
theorem Desc'.child {v u : V} (h : Desc' par r v u) (hne : u ≠ v) :
    ∃ c, c ≠ r ∧ par c = v ∧ Desc' par r c u := by
  obtain ⟨m, hm, hl⟩ := h
  cases m with
  | zero => exact (hne hm).elim
  | succ m =>
    exact ⟨par^[m] u, hl m (by omega), by rwa [Function.iterate_succ_apply'] at hm,
      m, rfl, fun l hlm => hl l (by omega)⟩

end desc

section balanced
variable {V : Type} [Finite V] {H : SimpleGraph V} {t : ℕ} {f : V → ℕ} {r : V} {par : V → V}

omit [Finite V] in
theorem desc_adj (hr : ∀ v, f v ≤ f r) (hpar : ∀ v, v ≠ r → f v < f (par v))
    (hlater : ∀ v w, w ∈ Elim.later H f v → w = par v ∨ w ∈ Elim.later H f (par v))
    (hinj : Function.Injective f) {c u w : V} (hu : Desc' par r c u) (h : H.Adj u w) :
    Desc' par r c w ∨ w ∈ Elim.later H f c := by
  have low : ∀ (n : ℕ) (a b : V), f r - f a = n → b ∈ Elim.later H f a → Desc' par r b a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hn hb
      have har : a ≠ r := by
        rintro rfl
        exact absurd hb.2 (not_lt.2 (hr b))
      rcases hlater a b hb with rfl | hb'
      · exact .step har (.refl _)
      · have h1 := hpar a har
        have h2 := hr (par a)
        exact .step har (ih _ (by omega) (par a) b rfl hb')
  have high : ∀ (n : ℕ) (a : V), f r - f a = n → Desc' par r c a → w ∈ Elim.later H f a →
      Desc' par r c w ∨ w ∈ Elim.later H f c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hn ha hw
      rcases ha.cases with rfl | ⟨har, ha'⟩
      · exact .inr hw
      · rcases hlater a w hw with rfl | hw'
        · exact .inl ha'
        · have h1 := hpar a har
          have h2 := hr (par a)
          exact ih _ (by omega) (par a) rfl ha' hw'
  rcases lt_or_gt_of_ne (hinj.ne (H.ne_of_adj h)) with hlt | hlt
  · exact high _ u rfl hu ⟨h, hlt⟩
  · exact .inl (hu.trans (low _ w u rfl ⟨h.symm, hlt⟩))

omit [Finite V] in
theorem desc_closed (hr : ∀ v, f v ≤ f r) (hpar : ∀ v, v ≠ r → f v < f (par v))
    (hlater : ∀ v w, w ∈ Elim.later H f v → w = par v ∨ w ∈ Elim.later H f (par v))
    (hinj : Function.Injective f) {c : V} {A : Set V} (hA : (H.induce A).Preconnected)
    (hAc : ∀ a ∈ A, a ∉ Elim.later H f c) {u w : V} (hu : u ∈ A) (hw : w ∈ A)
    (hd : Desc' par r c u) : Desc' par r c w := by
  obtain ⟨p⟩ := hA ⟨u, hu⟩ ⟨w, hw⟩
  have : ∀ (a b : A) (_ : (H.induce A).Walk a b), Desc' par r c a.1 → Desc' par r c b.1 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rename_i a b _ _
      intro ha
      rcases desc_adj hr hpar hlater hinj ha h with h1 | h1
      · exact ih h1
      · exact (hAc b.1 b.2 h1).elim
  exact this _ _ p hd

end balanced

theorem balancedBag (t : ℕ) : BalancedBag t := by
  classical
  intro V _ G hG μ hμ
  by_cases hW : ∑ v, μ v ≤ 0
  · refine ⟨∅, by simp, hG.of_embed (Function.Embedding.refl _) fun a b h => ?_, fun A _ _ => ?_⟩
    · rcases h with h | h
      · exact h
      · simp [SimpleGraph.fromRel_adj] at h
    · have h1 : ∑ a ∈ A, μ a ≤ ∑ v, μ v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hμ v
      have h2 : 0 ≤ ∑ v, μ v := Finset.sum_nonneg fun v _ => hμ v
      linarith
  · push Not at hW
    have hV : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hW
    obtain ⟨H, f, hle, hf, -⟩ := hG.exists_elim hV.some
    obtain ⟨r, par, hr, hpar, hlater⟩ := hf.exists_par
    let D : V → ℝ := fun c => ∑ u ∈ Finset.univ.filter (Desc' par r c), μ u
    have hroot : ∀ (n : ℕ) (u : V), f r - f u = n → Desc' par r r u := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hn
        by_cases hu : u = r
        · rw [hu]; exact .refl _
        · have h1 := hpar u hu
          have h2 := hr (par u)
          exact .step hu (ih _ (by omega) _ rfl)
    have hDr : D r = ∑ v, μ v :=
      Finset.sum_congr (Finset.filter_true_of_mem fun u _ => hroot _ u rfl) fun _ _ => rfl
    obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image {v | (∑ v, μ v) / 2 < D v} f (Set.toFinite _)
      ⟨r, by change _ < D r; rw [hDr]; linarith⟩
    refine ⟨Elim.bag H f v, hf.card_bag v, ?_, fun A hAS hA => ?_⟩
    · refine hf.widthLE.of_embed (Function.Embedding.refl _) fun a b h => ?_
      rcases h with h | h
      · exact hle h
      · rw [SimpleGraph.fromRel_adj] at h
        rcases h.2 with h' | h'
        · exact hf.bag_clique h'.1 h'.2 h.1
        · exact hf.bag_clique h'.2 h'.1 h.1
    · have hA' : (H.induce (A : Set V)).Preconnected :=
        hA.mono fun a b h => hle h
      by_cases hex : ∃ u ∈ A, Desc' par r v u
      · obtain ⟨u, huA, hu⟩ := hex
        have huv : u ≠ v := fun h => hAS u huA (h ▸ Elim.mem_bag.2 (.inl rfl))
        obtain ⟨c, hcr, hcv, hcu⟩ := hu.child huv
        have hDc : D c ≤ (∑ v, μ v) / 2 := by
          by_contra hcon
          have h1 := hvmin c (not_le.1 hcon)
          have h2 := hpar c hcr
          rw [hcv] at h2
          omega
        refine le_trans ?_ hDc
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun v _ _ => hμ v
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, desc_closed hr hpar hlater hf.inj hA' (fun a ha hac => ?_)
          (Finset.mem_coe.2 huA) (Finset.mem_coe.2 hw) hcu⟩
        refine hAS a (Finset.mem_coe.1 ha) (Elim.mem_bag.2 ?_)
        have := hlater c a hac
        rwa [hcv] at this
      · push Not at hex
        have h1 : ∑ a ∈ A, μ a + D v ≤ ∑ v, μ v := by
          rw [← Finset.sum_union]
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hμ v
          · rw [Finset.disjoint_left]
            intro a ha ha'
            exact hex a ha (Finset.mem_filter.1 ha').2
        have h2 : (∑ v, μ v) / 2 < D v := hv
        linarith

end BTW
