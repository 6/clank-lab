import BoundedTreewidth.LabMoment
import BoundedTreewidth.Bootstrap

/-!
# The labelled class is subcritical
-/

namespace BTW

open scoped ENNReal

variable {t : ℕ}

theorem tsum_fun_prod {ι β : Type} [Fintype ι] (g : β → ℝ≥0∞) :
    ∑' f : ι → β, ∏ i, g (f i) = (∑' x, g x) ^ Fintype.card ι := by
  classical
  let e := Fintype.equivFin ι
  rw [← (e.symm.arrowCongr (Equiv.refl β)).tsum_eq fun f : ι → β => ∏ i, g (f i)]
  have h : ∀ f : Fin (Fintype.card ι) → β,
      ∏ i, g ((e.symm.arrowCongr (Equiv.refl β)) f i) = ∏ i, g (f i) := fun f =>
    Fintype.prod_equiv e _ _ fun i => rfl
  rw [tsum_congr h, tsum_pi_prod fun _ : Fin (Fintype.card ι) => g]
  simp

theorem lw_scale (s x : ℝ≥0∞) (n : ℕ) : lw (s * x) n = s ^ (n + 1) * lw x n := by
  rw [lw, lw, mul_pow, mul_assoc]

theorem lab_term (x : ℝ≥0∞) (d : LP t) (y : LY d) :
    lu ⟨d, y⟩ * x ^ (∑ v, ((fam d.2.1.1 y v).n + 1)) =
      ((d.1.1).factorial : ℝ≥0∞)⁻¹ * ((∏ v, lw x (y.1 v).n) * lw x y.2.n) := by
  classical
  have h1 : ∏ v, lw x (fam d.2.1.1 y v).n = (∏ v, lw x (y.1 v).n) * lw x y.2.n := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ d.2.1.1), fam_same]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase d.2.1.1) (p := fun v => v ≠ d.2.1.1) (by simp)
      fun v => lw x (fam d.2.1.1 y v).n]
    exact Finset.prod_congr rfl fun v _ => by rw [fam_ne]
  rw [← h1, lu, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun v _ => mul_comm _ _

/-- Blocks with an ordered pair of vertices and rooted graphs at all vertices but the first. -/
abbrev LQ (t : ℕ) : Type := Σ d : LP t, ({v : Fin d.1.1 // v ≠ d.2.1.1} → RG (widthClass t))

noncomputable def lq (x : ℝ≥0∞) (q : LQ t) : ℝ≥0∞ :=
  ((q.1.1.1).factorial : ℝ≥0∞)⁻¹ * ∏ v, lw x (q.2 v).n

theorem lab_mul (x : ℝ≥0∞) : (∑' q : LQ t, lq x q) * ∑' z : MRG (widthClass t), lw x z.n ≤
    ∑' z : MRG (widthClass t), lw x z.n := by
  refine le_of_eq_of_le ?_ (lab_pairs x)
  have e1 : ∑' q : LQ t, lq x q = ∑' d : LP t, ∑' y, lq x ⟨d, y⟩ := ENNReal.tsum_sigma' _
  have e2 : ∑' d : (Σ d : LP t, LY d), lu d * x ^ (∑ v, ((fam d.1.2.1.1 d.2 v).n + 1)) =
      ∑' d : LP t, ∑' y : LY d, lu ⟨d, y⟩ * x ^ (∑ v, ((fam d.2.1.1 y v).n + 1)) :=
    ENNReal.tsum_sigma' _
  rw [e1, e2, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  rw [tsum_congr (lab_term x d), ENNReal.tsum_prod' (f := fun y : LY d =>
    ((d.1.1).factorial : ℝ≥0∞)⁻¹ * ((∏ v, lw x (y.1 v).n) * lw x y.2.n)), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  calc _ = ∑' m : MRG (widthClass t), lq x ⟨d, y⟩ * lw x m.n := ENNReal.tsum_mul_left.symm
    _ = _ := tsum_congr fun m : MRG (widthClass t) => by rw [lq]; exact mul_assoc _ _ _

theorem marked_sum (x : ℝ≥0∞) : ∑' z : MRG (widthClass t), lw x z.n =
    ∑' y : RG (widthClass t), ((y.n + 1 : ℕ) : ℝ≥0∞) * lw x y.n := by
  let e : MRG (widthClass t) ≃ Σ y : RG (widthClass t), Fin (y.n + 1) :=
    ⟨fun z => ⟨z.toRG, z.u⟩, fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun y => ?_
  change ∑' _u : Fin (y.n + 1), lw x y.n = _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem marked_finite {x s : ℝ≥0∞} (hs : s < 1) (hx : Lgf (widthClass t) x ≠ ⊤) :
    ∑' z : MRG (widthClass t), lw (s * x) z.n ≠ ⊤ := by
  have hsum : ∑' n : ℕ, (n : ℝ≥0∞) * s ^ n ≠ ⊤ := by
    have h1 : s ≠ ⊤ := hs.ne_top
    have h2 : Summable fun n : ℕ => (n : ℝ) ^ 1 * s.toReal ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal h1 ENNReal.one_ne_top).2 hs)
    have h3 := h2.tsum_ofReal_ne_top
    convert h3 using 3 with n
    rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1]
  rw [marked_sum]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hx) ?_
  rw [Lgf, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [lw_scale, ← mul_assoc]
  gcongr
  exact ENNReal.le_tsum (f := fun n : ℕ => (n : ℝ≥0∞) * s ^ n) (y.n + 1)

theorem lw_ne_zero {x : ℝ≥0∞} (h : x ≠ 0) (n : ℕ) : lw x n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))

/-- The one-vertex graph. -/
def RG.single (ht : 1 ≤ t) : RG (widthClass t) :=
  ⟨0, ⊥, ⟨fun a b => by rw [Subsingleton.elim (α := Fin 1) a b]⟩, (stars ht).single⟩

/-- The inequality at a point of finiteness. -/
theorem lab_moment (ht : 1 ≤ t) {x : ℝ≥0∞} (hx : Lgf (widthClass t) x ≠ ⊤) :
    ∑' q : LQ t, lq x q ≤ 1 := by
  have scale : ∀ s (q : LQ t), lq (s * x) q = s ^ (∑ v, ((q.2 v).n + 1)) * lq x q := by
    intro s q
    rw [lq, lq, ← Finset.prod_pow_eq_pow_sum]
    simp only [lw_scale, Finset.prod_mul_distrib]
    ring
  by_cases h0 : x = 0
  · subst h0
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun q => ?_) zero_le
    have hv : q.1.2.1.2 ≠ q.1.2.1.1 := q.1.2.2.symm
    rw [lq, Finset.prod_eq_zero (Finset.mem_univ ⟨_, hv⟩) (by simp [lw]), mul_zero]
  refine tsum_le_of_scale (fun q : LQ t => ∑ v, ((q.2 v).n + 1)) _ fun s hs hs0 => ?_
  rw [← tsum_congr (scale s)]
  have hM := marked_finite hs hx
  have hM0 : ∑' z : MRG (widthClass t), lw (s * x) z.n ≠ 0 := fun h =>
    lw_ne_zero (mul_ne_zero hs0 h0) _ (ENNReal.tsum_eq_zero.1 h ⟨RG.single ht, 0⟩)
  have := lab_mul (t := t) (s * x)
  exact (ENNReal.mul_le_mul_iff_left hM0 hM).1 (this.trans_eq (one_mul _).symm)

theorem lab_moment_eq (x : ℝ≥0∞) : ∑' q : LQ t, lq x q = ∑' k, ((k * (k - 1) : ℕ) : ℝ≥0∞) *
    (Nat.card (LB t k) * (k.factorial : ℝ≥0∞)⁻¹ * Lgf (widthClass t) x ^ (k - 1)) := by
  classical
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  have h1 : ∀ (K : LB t k) (o : {o : Fin k × Fin k // o.1 ≠ o.2}),
      ∑' y : ({v : Fin k // v ≠ o.1.1} → RG (widthClass t)), lq x ⟨⟨⟨k, K⟩, o⟩, y⟩ =
        (k.factorial : ℝ≥0∞)⁻¹ * Lgf (widthClass t) x ^ (k - 1) := by
    intro K o
    change ∑' y : ({v : Fin k // v ≠ o.1.1} → RG (widthClass t)),
      (k.factorial : ℝ≥0∞)⁻¹ * ∏ v, lw x (y v).n = _
    rw [ENNReal.tsum_mul_left, tsum_fun_prod fun y : RG (widthClass t) => lw x y.n]
    congr 2
    rw [Fintype.card_subtype_compl]
    simp
  have : Fintype (LB t k) := Fintype.ofFinite _
  calc _ = ∑' _K : LB t k, ∑' _o : {o : Fin k × Fin k // o.1 ≠ o.2},
        (k.factorial : ℝ≥0∞)⁻¹ * Lgf (widthClass t) x ^ (k - 1) :=
        tsum_congr fun K => tsum_congr fun o => h1 K o
    _ = _ := by
        rw [tsum_fintype, tsum_fintype]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        have h2 : Fintype.card {o : Fin k × Fin k // o.1 ≠ o.2} = k * (k - 1) := by
          have : Fintype.card {o : Fin k × Fin k // o.1 ≠ o.2} =
              (Finset.univ : Finset (Fin k)).offDiag.card := by
            rw [Fintype.card_subtype]
            congr 1
            ext o
            simp [Finset.mem_offDiag]
          rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
        rw [h2, Nat.card_eq_fintype_card]
        ring

/-- The one-edge block. -/
theorem lb_two (ht : 1 ≤ t) : Nonempty (LB t 2) := by
  refine ⟨⟨⊤, ?_, ?_, ?_, ?_⟩⟩
  · refine (star_width 1 ht).of_embed ⟨fun i : Fin 2 => if i = 0 then none else some 0, ?_⟩ ?_
    · intro a b; fin_cases a <;> fin_cases b <;> simp
    · intro a b h
      fin_cases a <;> fin_cases b
      · exact absurd rfl h
      · exact .inl ⟨rfl, Option.some_ne_none _⟩
      · exact .inr ⟨Option.some_ne_none _, rfl⟩
      · exact absurd rfl h
  · exact ⟨0, 1, by decide⟩
  · exact SimpleGraph.connected_top
  · intro w a b
    have : a = b := by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      apply Subtype.ext
      have ha : a ≠ w := ha
      have hb : b ≠ w := hb
      change a = b
      omega
    rw [this]

theorem Lgf_le_one (ht : 1 ≤ t) {x : ℝ≥0∞} (hx : Lgf (widthClass t) x ≠ ⊤) :
    Lgf (widthClass t) x ≤ 1 := by
  have h := lab_moment ht hx
  rw [lab_moment_eq] at h
  refine le_trans ?_ ((ENNReal.le_tsum 2).trans h)
  have h1 : (1 : ℝ≥0∞) ≤ Nat.card (LB t 2) := by
    have := lb_two ht
    exact_mod_cast Nat.card_pos (α := LB t 2)
  have h2 : ((2 * (2 - 1) : ℕ) : ℝ≥0∞) * ((Nat.factorial 2 : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
    simp only [Nat.factorial]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc Lgf (widthClass t) x = 1 * 1 * Lgf (widthClass t) x := by ring
    _ ≤ Nat.card (LB t 2) * (((2 * (2 - 1) : ℕ) : ℝ≥0∞) * ((Nat.factorial 2 : ℕ) : ℝ≥0∞)⁻¹) *
        Lgf (widthClass t) x := by rw [h2]; gcongr
    _ = _ := by rw [show 2 - 1 = 1 from rfl, pow_one]; ring

/-! ### The radius of convergence -/

noncomputable def lcrit (t : ℕ) : ℝ≥0∞ := sSup {x | Lgf (widthClass t) x ≠ ⊤}

theorem lw_mono {x y : ℝ≥0∞} (h : x ≤ y) (n : ℕ) : lw x n ≤ lw y n := by unfold lw; gcongr

theorem Lgf_lcrit (ht : 1 ≤ t) : Lgf (widthClass t) (lcrit t) ≤ 1 := by
  refine tsum_le_of_scale (fun y : RG (widthClass t) => y.n + 1) _ fun s hs hs0 => ?_
  rw [← tsum_congr fun y : RG (widthClass t) => lw_scale s (lcrit t) y.n]
  by_cases h0 : lcrit t = 0
  · rw [h0]; simp [lw]
  have h1 : ∃ x, Lgf (widthClass t) x ≠ ⊤ ∧ s * lcrit t ≤ x := by
    by_cases htop : lcrit t = ⊤
    · -- a finite value at `1` is at most `1`, so at a large point the one-vertex graph is too heavy
      exfalso
      obtain ⟨x, hx, h2⟩ := lt_sSup_iff.1
        (show (2 : ℝ≥0∞) < lcrit t by rw [htop]; exact ENNReal.ofNat_lt_top)
      have h3 := (ENNReal.le_tsum (f := fun y : RG (widthClass t) => lw x y.n)
        (RG.single ht)).trans (Lgf_le_one ht hx)
      simp only [RG.single, lw, Nat.factorial] at h3
      norm_num at h3
      exact absurd (h2.trans_le h3) (by norm_num)
    · obtain ⟨x, hx, h2⟩ := lt_sSup_iff.1 (show s * lcrit t < lcrit t by
        calc s * lcrit t < 1 * lcrit t := (ENNReal.mul_lt_mul_iff_left h0 htop).2 hs
          _ = _ := one_mul _)
      exact ⟨x, hx, h2.le⟩
  obtain ⟨x, hx, h2⟩ := h1
  exact (ENNReal.tsum_le_tsum fun y : RG (widthClass t) => lw_mono h2 y.n).trans (Lgf_le_one ht hx)

theorem lcrit_le_one (ht : 1 ≤ t) : lcrit t ≤ 1 := by
  have h3 := (ENNReal.le_tsum (f := fun y : RG (widthClass t) => lw (lcrit t) y.n)
    (RG.single ht)).trans (Lgf_lcrit ht)
  simpa [RG.single, lw] using h3

/-- Every unlabelled rooted graph has at most `n!` labellings with root `0`. -/
theorem Lgf_le_Rgf (x : ℝ≥0∞) : Lgf (widthClass t) x ≤ Rgf (widthClass t) x := by
  classical
  let g : RG (widthClass t) → Col (widthClass t) := fun y => Quotient.mk _ y
  have h := tsum_fibre_le g (fun y => (y.n.factorial : ℝ≥0∞)⁻¹) (fun c => x ^ c.size) ?_
  · refine le_of_eq_of_le (tsum_congr fun y => ?_) h
    rw [lw, mul_comm]; rfl
  intro y₀
  have hφ : ∀ y : {y // g y = g y₀}, ∃ φ : y₀.G ≃g y.1.G, φ 0 = 0 := fun y =>
    Quotient.exact y.2.symm
  choose φ h0 using hφ
  have hn : ∀ y : {y // g y = g y₀}, y.1.n = y₀.n := fun y => by
    simpa using (Fintype.card_congr (φ y).toEquiv).symm
  refine ⟨RPerm y₀.n, inferInstance, ⟨⟨fun y => ⟨(φ y).toEquiv.trans
    (finCongr (congrArg (· + 1) (hn y))), ?_⟩, fun y y' h => ?_⟩⟩, fun y hy => ?_⟩
  · refine Fin.ext ?_
    change (φ y 0).val = 0
    rw [h0]; rfl
  · have h1 : ∀ i, (φ y i).val = (φ y' i).val := fun i =>
      congrArg Fin.val (DFunLike.congr_fun (congrArg Subtype.val h) i)
    have := MRG.ext_of_iso (u₀ := 0) (y := ⟨y.1, 0⟩) (y' := ⟨y'.1, 0⟩) (φ y) (φ y') h1 (h0 y)
      (h0 y')
    exact Subtype.ext (congrArg MRG.toRG this)
  · rw [card_rperm, ← hn ⟨y, hy⟩]
    exact (ENNReal.inv_mul_cancel (by exact_mod_cast y.n.factorial_ne_zero)
      (ENNReal.natCast_ne_top _)).le

theorem lcrit_ne_zero (ht : 1 ≤ t) : lcrit t ≠ 0 := by
  have h1 : crit (widthClass t) ≤ lcrit t := le_sSup (ne_top_of_le_ne_top
    (crit_Rgf (stars ht) (crit_pos (expCount t))) (Lgf_le_Rgf _))
  exact fun h => crit_pos (expCount t) (le_antisymm (h ▸ h1) zero_le)

theorem Lgf_ne_zero (ht : 1 ≤ t) {x : ℝ≥0∞} (hx : x ≠ 0) : Lgf (widthClass t) x ≠ 0 := fun h =>
  lw_ne_zero hx _ (ENNReal.tsum_eq_zero.1 h (RG.single ht))

theorem lb_small {k : ℕ} (hk : k < 2) : Nat.card (LB t k) = 0 := by
  have : IsEmpty (LB t k) := ⟨fun K => by
    obtain ⟨a, b, h⟩ := K.2.2.1
    exact h (Fin.ext (by omega))⟩
  exact Nat.card_of_isEmpty

theorem Lgf_eq (x : ℝ≥0∞) : ∑' n : ℕ, ((n * Nat.card {G : SimpleGraph (Fin n) // WidthLE G t ∧
    G.Connected} : ℕ) : ℝ≥0∞) * x ^ n / n.factorial = Lgf (widthClass t) x := by
  classical
  let e : RG (widthClass t) ≃ Σ n, {G : SimpleGraph (Fin (n + 1)) // WidthLE G t ∧ G.Connected} :=
    ⟨fun y => ⟨y.n, y.G, y.mem, y.conn⟩, fun y => ⟨y.1, y.2.1, y.2.2.2, y.2.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [tsum_eq_zero_add' ENNReal.summable, Lgf, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  simp only [Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add]
  refine tsum_congr fun n => ?_
  change _ = ∑' _G : {G : SimpleGraph (Fin (n + 1)) // WidthLE G t ∧ G.Connected}, lw x n
  have : Fintype {G : SimpleGraph (Fin (n + 1)) // WidthLE G t ∧ G.Connected} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.factorial_succ, lw]
  push_cast
  have h1 : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
  have h2 : ((n : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl h1) (.inl h2)]
  calc _ = (((n : ℝ≥0∞) + 1)⁻¹ * (n + 1)) * (Nat.card {G : SimpleGraph (Fin (n + 1)) //
        WidthLE G t ∧ G.Connected} * (x ^ (n + 1) * (n.factorial : ℝ≥0∞)⁻¹)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h1 h2, one_mul]

/-- **[Theorem 2]** -/
theorem subcriticalLabelled (ht : 1 ≤ t) : SubcriticalLabelled t := by
  set τ := Lgf (widthClass t) (lcrit t) with hτ
  have h1 : τ ≤ 1 := Lgf_lcrit ht
  have htop : τ ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  have h0 : τ ≠ 0 := Lgf_ne_zero ht (lcrit_ne_zero ht)
  have hmom : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * bLab t τ k ≤ 2 * τ := by
    have h := lab_moment ht htop
    rw [lab_moment_eq, ← hτ] at h
    calc _ ≤ ∑' k : ℕ, 2 * τ * (((k * (k - 1) : ℕ) : ℝ≥0∞) *
          (Nat.card (LB t k) * (k.factorial : ℝ≥0∞)⁻¹ * τ ^ (k - 1))) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rcases lt_or_ge k 2 with hk | hk
          · simp [bLab, lb_small hk]
          have h2 : ((k : ℝ≥0∞)) ^ 2 ≤ 2 * ((k * (k - 1) : ℕ) : ℝ≥0∞) := by
            have : k ^ 2 ≤ 2 * (k * (k - 1)) := by
              obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
              simp only [show m + 2 - 1 = m + 1 from rfl]
              nlinarith
            exact_mod_cast this
          have h3 : τ ^ k = τ * τ ^ (k - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [bLab, h3, ENNReal.div_eq_inv_mul]
          calc _ ≤ 2 * ((k * (k - 1) : ℕ) : ℝ≥0∞) *
                ((k.factorial : ℝ≥0∞)⁻¹ * (Nat.card (LB t k) * (τ * τ ^ (k - 1)))) := by gcongr
            _ = _ := by ring
      _ = 2 * τ * _ := ENNReal.tsum_mul_left
      _ ≤ 2 * τ * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨z, hz, hsum⟩ := bootstrap t _
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) htop) hmom) (labCut h0 htop)
  refine ⟨lcrit t, τ, z, lcrit_ne_zero ht, ne_top_of_le_ne_top (by simp) (lcrit_le_one ht), htop,
    hz, Lgf_eq _, fun x hx => ?_, ne_top_of_le_ne_top hsum ?_⟩
  · refine (Lgf_eq x).trans ?_
    by_contra h
    exact absurd (le_sSup (s := {x | Lgf (widthClass t) x ≠ ⊤}) h) (not_le.2 hx)
  · refine ENNReal.tsum_le_tsum fun k => ?_
    rcases lt_or_ge k 2 with hk | hk
    · have := lb_small (t := t) hk
      change ((Nat.card (LB t k) : ℕ) : ℝ≥0∞) * _ / _ ≤ _
      rw [this]; simp
    · change ((Nat.card (LB t k) : ℕ) : ℝ≥0∞) * (z * τ) ^ k / _ ≤ _
      rw [mul_pow]
      calc _ = 1 * bLab t τ k * z ^ k := by
            simp only [bLab, ENNReal.div_eq_inv_mul]; ring
        _ ≤ _ := by
            gcongr
            exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))

end BTW
