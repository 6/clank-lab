import BoundedTreewidth.Moment
import BoundedTreewidth.Count

/-!
# The critical point

Joining a new root to the roots of several rooted graphs bounds the generating function of the
rooted graphs at its radius of convergence, and bounds the one of all graphs in terms of it.
-/

namespace BTW

open scoped ENNReal
open Filter Topology

variable {𝒢 : GClass}

/-- The star with centre `none` and `m` leaves. -/
def star (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj x y := (x = none ∧ y ≠ none) ∨ (x ≠ none ∧ y = none)
  symm := ⟨fun _ _ h => h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) fun h => h.1 h.2⟩

theorem star_width (m : ℕ) {t : ℕ} (ht : 1 ≤ t) : WidthLE (star m) t := by
  let f : Option (Fin m) → ℕ := fun x => x.elim m fun i => i
  have h0 : ∀ v a, (star m).Adj v a → f v < f a → a = none := by
    rintro (_ | v) (_ | a) h h'
    · rfl
    · exact absurd h' (not_lt.2 a.2.le)
    · rfl
    · rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
  refine Elim.widthLE (f := f) ⟨?_, ?_, ?_⟩
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h (ne_of_gt b.2)
    · exact absurd h (ne_of_lt a.2)
    · rw [Fin.ext h]
  · intro v a b h1 h2 h3 h4 h5
    exact (h5 ((h0 v a h1 h3).trans (h0 v b h2 h4).symm)).elim
  · intro v
    refine le_trans (le_trans (Set.ncard_le_ncard (t := {none}) ?_ (Set.toFinite _)) ?_) ht
    · rintro a ⟨h1, h2⟩
      exact h0 v a h1 h2
    · rw [Set.ncard_singleton]

/-- The class contains all stars. -/
def GClass.Stars (𝒢 : GClass) : Prop := ∀ m, 𝒢.mem (star m)

theorem GClass.Stars.single (h : 𝒢.Stars) : 𝒢.mem (⊥ : SimpleGraph (Fin 1)) :=
  𝒢.of_embed ⟨fun _ => none, fun a b _ => Subsingleton.elim a b⟩ (fun _ _ h => h.elim) (h 0)

theorem star_connected (m : ℕ) : (star m).Connected := by
  have h : ∀ x, (star m).Reachable x none := by
    rintro (_ | i)
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (.inr ⟨by simp, rfl⟩)
  exact { preconnected := fun x y => (h x).trans (h y).symm, nonempty := ⟨none⟩ }

section fan
variable (h : 𝒢.Stars) {m : ℕ} (c : Fin m → Col 𝒢)

noncomputable def fanRG : Option (Fin m) → RG 𝒢
  | none => ⟨0, ⊥, ⟨fun a b => by rw [Subsingleton.elim (α := Fin 1) a b]⟩, h.single⟩
  | some i => (c i).out

noncomputable abbrev fanG : SimpleGraph (Σ x, Fin ((fanRG h c x).n + 1)) :=
  attach (star m) (fun x => (fanRG h c x).n) fun x => (fanRG h c x).G

theorem fan_core (x : Σ x, Fin ((fanRG h c x).n + 1)) :
    x.2 = 0 ↔ x = rt _ none ∨ (fanG h c).Adj (rt _ none) x := by
  constructor
  · intro h0
    obtain ⟨v, rfl⟩ : ∃ v, rt _ v = x := ⟨_, rt_eta h0⟩
    rcases v with _ | i
    · exact .inl rfl
    · exact .inr (attach_rt.2 (.inl ⟨rfl, by simp⟩))
  · rintro (rfl | h1)
    · rfl
    · rcases attach_adj_cases h1 with h2 | h2
      · obtain ⟨v, i⟩ := x
        have : v = none := h2.symm
        subst this
        exact Subsingleton.elim (α := Fin 1) i 0
      · exact h2.2

theorem exists_fan : ∃ (d : Col 𝒢), d.size = 1 + ∑ i, (c i).size ∧
    ∃ Φ : fanG h c ≃g d.out.G, Φ (rt _ none) = 0 := by
  obtain ⟨y, hy, Φ, h0, -⟩ := exists_mrg (𝒢 := 𝒢) (G := fanG h c)
    (𝒢.attach_mem _ _ _ (h m) fun x => (fanRG h c x).mem)
    (attach_connected (star_connected m) fun x => (fanRG h c x).conn) (rt _ none) (rt _ none)
  let d : Col 𝒢 := Quotient.mk _ y.toRG
  obtain ⟨ψ, hψ⟩ := (Quotient.exact (Quotient.out_eq d).symm : y.toRG ≈ d.out)
  refine ⟨d, ?_, Φ.trans ψ, ?_⟩
  · change y.n + 1 = _
    rw [hy, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_option]
    simp only [Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Col.size_out _
  · change ψ (Φ _) = 0
    rw [h0, hψ]

noncomputable def fan : Col 𝒢 := (exists_fan h c).choose

theorem fan_size : (fan h c).size = 1 + ∑ i, (c i).size := (exists_fan h c).choose_spec.1

theorem fan_inj {m' : ℕ} {c' : Fin m' → Col 𝒢} (hf : fan h c = fan h c') :
    ∃ e : Fin m ≃ Fin m', ∀ i, c i = c' (e i) := by
  obtain ⟨Φ, h1⟩ := (exists_fan h c).choose_spec.2
  obtain ⟨Φ', h1'⟩ := (exists_fan h c').choose_spec.2
  change fanG h c ≃g (fan h c).out.G at Φ
  change fanG h c' ≃g (fan h c').out.G at Φ'
  have key : ∀ (d d' : Col 𝒢) (_ : d = d') (Φ : fanG h c ≃g d.out.G) (Φ' : fanG h c' ≃g d'.out.G),
      Φ (rt _ none) = 0 → Φ' (rt _ none) = 0 →
      ∃ Ψ : fanG h c ≃g fanG h c', Ψ (rt _ none) = rt _ none := by
    rintro d _ rfl Φ Φ' h1 h2
    refine ⟨Φ.trans Φ'.symm, ?_⟩
    change Φ'.symm (Φ _) = _
    rw [h1, ← h2]
    exact Φ'.symm_apply_apply _
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : fanG h c ≃g fanG h c', Ψ (rt _ none) = rt _ none :=
    key _ _ hf Φ Φ' h1 h1'
  obtain ⟨e, -, hφ⟩ := recover_of_core (fun x => (fanRG h c x).conn) Ψ fun x => by
    rw [fan_core, fan_core, ← hΨ, Ψ.map_adj_iff, Ψ.apply_eq_iff_eq]
  have he : e none = none := by
    obtain ⟨φ, -, h2⟩ := hφ none
    exact congrArg Sigma.fst ((h2 0).symm.trans hΨ)
  have hs : ∀ i, ∃ j, e (some i) = some j := fun i => by
    rcases hj : e (some i) with _ | j
    · rw [← he] at hj; exact absurd (e.injective hj) (by simp)
    · exact ⟨j, rfl⟩
  have hs' : ∀ j, ∃ i, e (some i) = some j := fun j => by
    obtain ⟨x, hx⟩ := e.surjective (some j)
    rcases x with _ | i
    · rw [he] at hx; cases hx
    · exact ⟨i, hx⟩
  choose g hg using hs
  have hgb : Function.Bijective g := by
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · have := (hg a).trans ((congrArg some hab).trans (hg b).symm)
      exact Option.some_injective _ (e.injective this)
    · obtain ⟨i, hi⟩ := hs' j
      exact ⟨i, Option.some_injective _ ((hg i).symm.trans hi)⟩
  refine ⟨Equiv.ofBijective g hgb, fun i => ?_⟩
  obtain ⟨φ, h0, -⟩ := hφ (some i)
  have : fanRG h c (some i) ≈ fanRG h c' (e (some i)) := ⟨φ, h0⟩
  rw [hg] at this
  exact Quotient.out_equiv_out.1 this

end fan

/-! ### The value at the radius of convergence -/

/-- The generating function of the rooted connected graphs. -/
noncomputable def Rgf (𝒢 : GClass) (x : ℝ≥0∞) : ℝ≥0∞ := ∑' c : Col 𝒢, x ^ c.size

/-- A map with fibres of size at most `n` multiplies a sum at most by `n`. -/
theorem tsum_comp_le {α β : Type} (g : α → β) (n : ℕ) (hg : ∀ b, Nonempty (g ⁻¹' {b} ↪ Fin n))
    (f : β → ℝ≥0∞) : ∑' a, f (g a) ≤ n * ∑' b, f b := by
  let j := fun b => (hg b).some
  let F : α → Σ _ : β, Fin n := fun a => ⟨g a, j (g a) ⟨a, rfl⟩⟩
  have hF : Function.Injective F := by
    intro a a' h
    have key : ∀ b (h' : g a' = b), F a = ⟨b, j b ⟨a', h'⟩⟩ → a = a' := by
      rintro b h' h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
      exact congrArg Subtype.val ((j _).injective (eq_of_heq h2))
    exact key _ rfl h
  calc ∑' a, f (g a) = ∑' a, (fun y : Σ _ : β, Fin n => f y.1) (F a) := rfl
    _ ≤ ∑' y : Σ _ : β, Fin n, f y.1 := ENNReal.tsum_comp_le_tsum_of_injective hF fun y => f y.1
    _ = _ := by
        rw [ENNReal.tsum_sigma' (fun y : Σ _ : β, Fin n => f y.1), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [tsum_fintype]
        simp

theorem Rgf_sq (h : 𝒢.Stars) (x : ℝ≥0∞) : x * (Rgf 𝒢 x * Rgf 𝒢 x) ≤ 2 * Rgf 𝒢 x := by
  classical
  let g : Col 𝒢 × Col 𝒢 → Col 𝒢 := fun p => fan h ![p.1, p.2]
  have hg : ∀ b, Nonempty (g ⁻¹' {b} ↪ Fin 2) := by
    intro b
    by_cases hb : Nonempty (g ⁻¹' {b})
    · obtain ⟨⟨q, hq⟩⟩ := hb
      have hs : ∀ p : g ⁻¹' {b}, p.1 = q ∨ p.1 = (q.2, q.1) := by
        rintro ⟨p, hp⟩
        obtain ⟨e, he⟩ := fan_inj h ![p.1, p.2] (c' := ![q.1, q.2])
          ((hp : g p = b).trans (hq : g q = b).symm)
        have h0 := he 0
        have h1 := he 1
        have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
        generalize e 0 = a at h0 hne
        generalize e 1 = b at h1 hne
        rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with h2 | h2 <;>
          rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with h3 | h3 <;> subst h2 <;> subst h3
        · exact (hne rfl).elim
        · exact .inl (Prod.ext h0 h1)
        · exact .inr (Prod.ext h0 h1)
        · exact (hne rfl).elim
      refine ⟨⟨fun p => if p.1 = q then 0 else 1, fun p p' hpp => ?_⟩⟩
      apply Subtype.ext
      by_cases h1 : p.1 = q <;> by_cases h2 : p'.1 = q
      · rw [h1, h2]
      · simp [h1, h2] at hpp
      · simp [h1, h2] at hpp
      · rw [(hs p).resolve_left h1, (hs p').resolve_left h2]
    · exact ⟨⟨fun p => (hb ⟨p⟩).elim, fun p => (hb ⟨p⟩).elim⟩⟩
  have h1 := tsum_comp_le g 2 hg fun c => x ^ c.size
  refine le_of_eq_of_le ?_ h1
  have h2 : ∀ p : Col 𝒢 × Col 𝒢, x ^ (g p).size = x * (x ^ p.1.size * x ^ p.2.size) := by
    intro p
    rw [show (g p).size = 1 + ∑ i, (![p.1, p.2] i).size from fan_size h _, Fin.sum_univ_two]
    simp [pow_add]
  rw [tsum_congr h2, ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  congr 1
  rw [Rgf, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun c => ENNReal.tsum_mul_left.symm

/-- The radius of convergence. -/
noncomputable def crit (𝒢 : GClass) : ℝ≥0∞ := sSup {x | Rgf 𝒢 x ≠ ⊤}

theorem Rgf_mono {x y : ℝ≥0∞} (h : x ≤ y) : Rgf 𝒢 x ≤ Rgf 𝒢 y :=
  ENNReal.tsum_le_tsum fun _ => pow_le_pow_left' h _

theorem Rgf_lt_crit {x : ℝ≥0∞} (h : x < crit 𝒢) : Rgf 𝒢 x ≠ ⊤ := by
  obtain ⟨y, hy, hxy⟩ := lt_sSup_iff.1 h
  exact ne_top_of_le_ne_top hy (Rgf_mono hxy.le)

theorem Rgf_gt_crit {x : ℝ≥0∞} (h : crit 𝒢 < x) : Rgf 𝒢 x = ⊤ := by
  by_contra hx
  exact absurd (le_sSup (s := {x | Rgf 𝒢 x ≠ ⊤}) hx) (not_le.2 h)

theorem mul_Rgf_le (h : 𝒢.Stars) {x : ℝ≥0∞} (hx : Rgf 𝒢 x ≠ ⊤) : x * Rgf 𝒢 x ≤ 2 := by
  by_cases h0 : Rgf 𝒢 x = 0
  · simp [h0]
  have := Rgf_sq h x
  rw [← mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_left h0 hx).1 this

theorem crit_le_one (h : 𝒢.Stars) : crit 𝒢 < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  -- colours of every size
  have hc : ∀ n : ℕ, ∃ c : Col 𝒢, c.size = 1 + n := fun n =>
    ⟨fan h fun _ : Fin n => Col.single h.single, by rw [fan_size]; simp [Col.size_single]⟩
  choose c hc using hc
  have hinj : Function.Injective c := fun a b hab => by
    have := congrArg Col.size hab
    rw [hc, hc] at this
    omega
  have key : ∑' _n : ℕ, (1 : ℝ≥0∞) ≤ 8 := by
    refine tsum_le_of_scale (fun n => n) (fun _ => 1) fun s hs hs0 => ?_
    -- compare with a point between `1/2` and `1`
    let y := max s (1 / 2)
    have hy : y < 1 := max_lt hs (by rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num))
    have hy0 : y ≠ 0 := (lt_of_lt_of_le (by simp) (le_max_right s (1 / 2))).ne'
    have hyt : y ≠ ⊤ := hy.ne_top
    have h1 := mul_Rgf_le h (Rgf_lt_crit (hy.trans_le hcon))
    have h2 : y⁻¹ ≤ 2 := by
      rw [ENNReal.inv_le_iff_inv_le, ← one_div]; exact le_max_right _ _
    have h3 : Rgf 𝒢 y ≤ 4 := by
      calc Rgf 𝒢 y = y⁻¹ * (y * Rgf 𝒢 y) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hy0 hyt, one_mul]
        _ ≤ 2 * 2 := mul_le_mul' h2 h1
        _ = 4 := by norm_num
    calc ∑' n : ℕ, s ^ n * 1 ≤ ∑' n : ℕ, y⁻¹ * y ^ (c n).size := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [hc, pow_add, pow_one, ← mul_assoc, ENNReal.inv_mul_cancel hy0 hyt, one_mul, mul_one]
          exact pow_le_pow_left' (le_max_left _ _) _
      _ = y⁻¹ * ∑' n : ℕ, y ^ (c n).size := ENNReal.tsum_mul_left
      _ ≤ 2 * 4 := by
          refine mul_le_mul' h2 (le_trans ?_ h3)
          exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun c : Col 𝒢 => y ^ c.size
      _ = 8 := by norm_num
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at key
  exact absurd key (by simp)

theorem crit_Rgf_le (h : 𝒢.Stars) : crit 𝒢 * Rgf 𝒢 (crit 𝒢) ≤ 2 := by
  by_cases h0 : crit 𝒢 = 0
  · simp [h0]
  have hne : crit 𝒢 ≠ ⊤ := (crit_le_one h).ne_top
  have : ∑' c : Col 𝒢, crit 𝒢 * crit 𝒢 ^ c.size ≤ 2 := by
    refine tsum_le_of_scale (fun c : Col 𝒢 => c.size + 1) _ fun s hs hs0 => ?_
    calc _ = s * crit 𝒢 * Rgf 𝒢 (s * crit 𝒢) := by
          rw [Rgf, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun c => by rw [mul_pow]; ring
      _ ≤ 2 := mul_Rgf_le h (Rgf_lt_crit (by
          calc s * crit 𝒢 < 1 * crit 𝒢 := (ENNReal.mul_lt_mul_iff_left h0 hne).2 hs
            _ = _ := one_mul _))
  rwa [ENNReal.tsum_mul_left] at this

theorem crit_Rgf (h : 𝒢.Stars) (h0 : crit 𝒢 ≠ 0) : Rgf 𝒢 (crit 𝒢) ≠ ⊤ := by
  intro ht
  have := crit_Rgf_le h
  rw [ht, ENNReal.mul_top h0] at this
  exact absurd this (by simp)

theorem crit_pos {𝒢 : GClass} (h : ExpCount 𝒢) : crit 𝒢 ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := h
  -- a rooted graph is a graph with a marked vertex
  have hc : ∀ c : Col 𝒢, ∃ (x : GCl 𝒢 (c.out.n + 1)) (φ : c.out.G ≃g x.out.1), True := fun c =>
    let x : GCl 𝒢 (c.out.n + 1) := Quotient.mk _ ⟨c.out.G, c.out.mem⟩
    ⟨x, (Quotient.exact (Quotient.out_eq x)).some.symm, trivial⟩
  choose x φ _ using hc
  let F : Col 𝒢 → Σ y : (Σ n, GCl 𝒢 n), Fin y.1 := fun c => ⟨⟨_, x c⟩, φ c 0⟩
  have hF : Function.Injective F := by
    intro c c' h
    have key : ∀ (y : Σ n, GCl 𝒢 n) (ψ : c'.out.G ≃g y.2.out.1) , F c = ⟨y, ψ 0⟩ → c = c' := by
      rintro y ψ h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
      have h3 : φ c 0 = ψ 0 := eq_of_heq h2
      refine Quotient.out_equiv_out.1 ⟨(φ c).trans ψ.symm, ?_⟩
      change ψ.symm (φ c 0) = 0
      rw [h3]; exact ψ.symm_apply_apply 0
    exact key ⟨_, x c'⟩ (φ c') h
  let K : ℝ≥0∞ := (2 * (L + 1) : ℕ)
  have hK0 : K ≠ 0 := by simp [K]
  have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  let y : ℝ≥0∞ := K⁻¹ * 2⁻¹
  have hy : Rgf 𝒢 y ≤ 2 := by
    calc Rgf 𝒢 y = ∑' c, (fun z : Σ y : (Σ n, GCl 𝒢 n), Fin y.1 => y ^ z.1.1) (F c) :=
          tsum_congr fun c => by rw [← Col.size_out]
      _ ≤ ∑' z : Σ y : (Σ n, GCl 𝒢 n), Fin y.1, y ^ z.1.1 :=
          ENNReal.tsum_comp_le_tsum_of_injective hF fun z : Σ y : (Σ n, GCl 𝒢 n), Fin y.1 =>
            y ^ z.1.1
      _ = ∑' n, ∑' _ : GCl 𝒢 n, (n : ℝ≥0∞) * y ^ n := by
          rw [ENNReal.tsum_sigma' (fun z : Σ y : (Σ n, GCl 𝒢 n), Fin y.1 => y ^ z.1.1),
            ENNReal.tsum_sigma']
          refine tsum_congr fun n => tsum_congr fun c => ?_
          rw [tsum_fintype]
          simp
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          have := (hL n).1
          have := Fintype.ofFinite (GCl 𝒢 n)
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Nat.card_eq_fintype_card, mul_pow, ← mul_assoc, ← mul_assoc]
          have h1 : (Nat.card (GCl 𝒢 n) : ℝ≥0∞) * n ≤ K ^ n := by
            have : Nat.card (GCl 𝒢 n) * n ≤ (2 * (L + 1)) ^ n := by
              calc _ ≤ L ^ n * 2 ^ n := Nat.mul_le_mul (hL n).2 n.lt_two_pow_self.le
                _ ≤ (L + 1) ^ n * 2 ^ n := by gcongr; omega
                _ = _ := by rw [← mul_pow, mul_comm]
            have h := (Nat.cast_le (α := ℝ≥0∞)).2 this
            rwa [Nat.cast_mul, Nat.cast_pow] at h
          calc (Nat.card (GCl 𝒢 n) : ℝ≥0∞) * n * K⁻¹ ^ n * 2⁻¹ ^ n
              ≤ K ^ n * K⁻¹ ^ n * 2⁻¹ ^ n := by gcongr
            _ = _ := by rw [← mul_pow, ENNReal.mul_inv_cancel hK0 hKt, one_pow, one_mul]
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have h1 : y ≤ crit 𝒢 := le_sSup (ne_top_of_le_ne_top (by simp) hy)
  have h2 : y ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 hKt) (by simp)
  exact fun h => h2 (le_antisymm (h ▸ h1) zero_le)

/-! ### All graphs -/

theorem iso_of_components {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G.ConnectedComponent ≃ H.ConnectedComponent)
    (ψ : ∀ c, G.induce c.supp ≃g H.induce (σ c).supp) : Nonempty (G ≃g H) := by
  let e : V ≃ W := (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
    ((Equiv.sigmaCongr σ fun c => (ψ c).toEquiv).trans
      (Equiv.sigmaFiberEquiv H.connectedComponentMk))
  have he : ∀ v c (h : v ∈ c.supp), e v = (ψ c ⟨v, h⟩).1 := by
    rintro v _ rfl
    rfl
  have hc : ∀ v, H.connectedComponentMk (e v) = σ (G.connectedComponentMk v) := fun v => by
    rw [he v _ rfl]; exact (ψ _ ⟨v, rfl⟩).2
  refine ⟨⟨e, fun {v w} => ?_⟩⟩
  by_cases h : G.connectedComponentMk v = G.connectedComponentMk w
  · rw [he v _ h, he w _ rfl]
    exact (ψ (G.connectedComponentMk w)).map_adj_iff (v := ⟨v, h⟩) (w := ⟨w, rfl⟩)
  · constructor
    · intro h'
      have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h'
      rw [hc, hc] at this
      exact (h (σ.injective this)).elim
    · exact fun h' => (h (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h')).elim

theorem exists_components {n : ℕ} {G : SimpleGraph (Fin n)} (hG : 𝒢.mem G) :
    ∃ (m : ℕ) (ε : Fin m ≃ G.ConnectedComponent) (y : Fin m → RG 𝒢),
      (∀ i, Nonempty (G.induce (ε i).supp ≃g (y i).G)) ∧ ∑ i, ((y i).n + 1) = n := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let ε := (Fintype.equivFin G.ConnectedComponent).symm
  have h1 : ∀ c : G.ConnectedComponent, ∃ y : RG 𝒢, Nonempty (G.induce c.supp ≃g y.G) ∧
      y.n + 1 = Nat.card c.supp := by
    intro c
    have hc : (G.induce c.supp).Connected := c.connected_toSimpleGraph
    obtain ⟨b⟩ := hc.nonempty
    obtain ⟨y, hy, Φ, -⟩ := exists_mrg (𝒢 := 𝒢)
      (𝒢.of_embed (Function.Embedding.subtype _) (fun _ _ h => h) hG) hc b b
    exact ⟨y.toRG, ⟨Φ⟩, hy⟩
  choose y hy hn using h1
  refine ⟨_, ε, fun i => y (ε i), fun i => hy _, ?_⟩
  rw [Equiv.sum_comp ε (fun c => (y c).n + 1)]
  simp only [hn]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)).trans (by simp)

theorem total_le (h : 𝒢.Stars) (x : ℝ≥0∞) : x * 𝒢.total x ≤ Rgf 𝒢 x := by
  classical
  choose m ε y hy hn using fun c : (Σ n, GCl 𝒢 n) => exists_components c.2.out.2
  let F : (Σ n, GCl 𝒢 n) → Col 𝒢 := fun c => fan h fun i => Quotient.mk _ (y c i)
  have hs : ∀ c, (F c).size = 1 + c.1 := fun c => by
    refine (fan_size h _).trans ?_
    rw [← hn c]; rfl
  have hF : Function.Injective F := by
    intro c c' hcc
    obtain ⟨e, he⟩ := fan_inj h _ hcc
    have h1 : ∀ i, Nonempty ((y c i).G ≃g (y c' (e i)).G) := fun i => by
      obtain ⟨φ, -⟩ : y c i ≈ y c' (e i) := Quotient.exact (he i)
      exact ⟨φ⟩
    have hiso : Nonempty (c.2.out.1 ≃g c'.2.out.1) := by
      refine iso_of_components ((ε c).symm.trans (e.trans (ε c'))) fun a => ?_
      have h2 : ∀ a i, ε c i = a → Nonempty (c.2.out.1.induce a.supp ≃g
          c'.2.out.1.induce (ε c' (e i)).supp) := by
        rintro _ i rfl
        exact ⟨(hy c i).some.trans ((h1 i).some.trans (hy c' (e i)).some.symm)⟩
      exact (h2 a _ ((ε c).apply_symm_apply a)).some
    obtain ⟨n, c⟩ := c
    obtain ⟨n', c'⟩ := c'
    obtain rfl : n = n' := by
      have := hs ⟨n, c⟩
      rw [hcc, hs] at this
      simpa using this.symm
    rw [Quotient.out_equiv_out.1 (show c.out ≈ c'.out from hiso)]
  calc x * 𝒢.total x = ∑' c, (fun d : Col 𝒢 => x ^ d.size) (F c) := by
        rw [GClass.total, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        change x * x ^ c.1 = x ^ (F c).size
        rw [hs, pow_add, pow_one]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hF fun d : Col 𝒢 => x ^ d.size

theorem total_ne_top (h : 𝒢.Stars) {x : ℝ≥0∞} (h0 : x ≠ 0) (hx : Rgf 𝒢 x ≠ ⊤) :
    𝒢.total x ≠ ⊤ := by
  intro ht
  have := total_le h x
  rw [ht, ENNReal.mul_top h0] at this
  exact hx (top_le_iff.1 this)

end BTW
