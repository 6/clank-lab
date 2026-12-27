import BoundedTreewidth.Step
import BoundedTreewidth.Many
import BoundedTreewidth.Pieces
import BoundedTreewidth.CutUnl

/-!
# Decorated blocks with few orbits
-/

namespace BTW

open scoped ENNReal
open Filter Topology

/-! ### Two real inequalities -/

theorem rpow_le_linear {α ε : ℝ} (h1 : α < 1) (h0 : 0 < α) (hε : 0 < ε) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ x : ℝ, 0 ≤ x → x ^ α ≤ X + ε * x := by
  have h2 : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  let Z := max Y 1
  have hZ : 1 ≤ Z := le_max_right _ _
  refine ⟨Z ^ α, by positivity, fun x hx => ?_⟩
  rcases le_or_gt x Z with h | h
  · have := Real.rpow_le_rpow hx h h0.le
    have : 0 ≤ ε * x := by positivity
    linarith
  · have hx0 : 0 < x := by linarith
    have h3 := (hY x ((le_max_left _ _).trans h.le)).le
    have h4 : x ^ α = x ^ (-(1 - α)) * x := by
      rw [← Real.rpow_add_one hx0.ne']; ring_nf
    have : x ^ (-(1 - α)) * x ≤ ε * x := by gcongr
    have : 0 ≤ Z ^ α := by positivity
    linarith

/-- The exponent in the induction. -/
noncomputable def Phi (ε Γ D α : ℝ) (K₀ n : ℕ) : ℝ :=
  if K₀ < n then 3 * ε * n - Γ * (n : ℝ) ^ α else D + ε * n

theorem phi_step {α L D ε : ℝ} (h0 : 0 < α) (h1 : α < 1) (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 < ε)
    (l K₁ : ℕ) : ∃ (Γ : ℝ) (K₀ : ℕ), 0 ≤ Γ ∧ K₁ ≤ K₀ ∧ ∀ (N : ℕ) (n : Fin l → ℕ), K₀ < N →
      ∑ i, n i ≤ N → (∀ i, 4 * n i ≤ N) →
      L * (N : ℝ) ^ α + ∑ i, Phi ε Γ D α K₀ (n i) ≤ Phi ε Γ D α K₀ N := by
  have h4 : (1 : ℝ) < 4 ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
  let Γ : ℝ := (L + l * D) / (4 ^ (1 - α) - 1)
  have hΓ : 0 ≤ Γ := div_nonneg (by positivity) (by linarith)
  have hΓ' : Γ * (4 ^ (1 - α) - 1) = L + l * D := by
    simp only [Γ]; field_simp [(by linarith : (4 : ℝ) ^ (1 - α) - 1 ≠ 0)]
  have h2 : Tendsto (fun x : ℝ => Γ * 4 ^ (1 - α) * x ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul (Γ * 4 ^ (1 - α))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (by linarith : 0 < 2 * ε)))
  refine ⟨Γ, max K₁ ⌈Y⌉₊, hΓ, le_max_left _ _, fun N n hN hs hn => ?_⟩
  set K₀ := max K₁ ⌈Y⌉₊
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hYN : Y ≤ N := (Nat.le_ceil Y).trans (by
    exact_mod_cast (le_max_right K₁ ⌈Y⌉₊).trans hN.le)
  have hκ := (hY N hYN).le
  set c := Γ * 4 ^ (1 - α) * (N : ℝ) ^ (-(1 - α)) with hc
  have hterm : ∀ i, Phi ε Γ D α K₀ (n i) ≤ D + (3 * ε - c) * n i := by
    intro i
    have hni : (0 : ℝ) ≤ n i := by positivity
    unfold Phi
    split_ifs with h
    · have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
      have hn4 : (n i : ℝ) ≤ N / 4 := by
        have : (4 * n i : ℝ) ≤ N := by exact_mod_cast hn i
        linarith
      have h5 : (N / 4 : ℝ) ^ (-(1 - α)) ≤ (n i : ℝ) ^ (-(1 - α)) :=
        Real.rpow_le_rpow_of_nonpos hn0 hn4 (by linarith)
      have h6 : (N / 4 : ℝ) ^ (-(1 - α)) = 4 ^ (1 - α) * (N : ℝ) ^ (-(1 - α)) := by
        rw [Real.div_rpow hN0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul,
          mul_comm]
      have h7 : (n i : ℝ) ^ α = (n i : ℝ) ^ (-(1 - α)) * n i := by
        rw [← Real.rpow_add_one hn0.ne']; ring_nf
      have h8 : c * n i ≤ Γ * (n i : ℝ) ^ α := by
        rw [h7, hc, mul_assoc Γ, ← h6, mul_assoc]
        gcongr
      linarith
    · have : ε * n i ≤ (3 * ε - c) * n i := by
        gcongr; linarith
      linarith
  have hsum : ∑ i, Phi ε Γ D α K₀ (n i) ≤ l * D + (3 * ε - c) * N := by
    calc _ ≤ ∑ i, (D + (3 * ε - c) * n i) := Finset.sum_le_sum fun i _ => hterm i
      _ = l * D + (3 * ε - c) * ∑ i, (n i : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by
          have : ∑ i, (n i : ℝ) ≤ N := by exact_mod_cast hs
          have h9 : 0 ≤ 3 * ε - c := by linarith
          gcongr
  have hcN : c * N = Γ * 4 ^ (1 - α) * (N : ℝ) ^ α := by
    rw [hc, mul_assoc, ← Real.rpow_add_one hN0.ne']; ring_nf
  have hNα : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 h0.le
  have hP : Phi ε Γ D α K₀ N = 3 * ε * N - Γ * (N : ℝ) ^ α := ite_eq_left hN
  rw [hP]
  have h10 : l * D ≤ l * D * (N : ℝ) ^ α := le_mul_of_one_le_right (by positivity) hNα
  have h11 : Γ * 4 ^ (1 - α) * (N : ℝ) ^ α - Γ * (N : ℝ) ^ α = (L + l * D) * (N : ℝ) ^ α := by
    rw [← hΓ']; ring
  nlinarith

/-! ### Exponentials in `ℝ≥0∞` -/

noncomputable def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem one_le_ex {x : ℝ} (h : 0 ≤ x) : 1 ≤ ex x := ex_zero ▸ ex_mono h

theorem ex_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, ex (f i) = ex (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ex_add]

theorem ex_ne_top (x : ℝ) : ex x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem exists_ex {C : ℝ≥0∞} (h : C ≠ ⊤) : ∃ x : ℝ, 0 ≤ x ∧ C ≤ ex x := by
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp C.toReal])

theorem poly_le {α : ℝ} (h0 : 0 < α) (a W : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℕ, 1 ≤ N →
    ((N + a + 1 : ℕ) : ℝ≥0∞) ^ W ≤ ex (L * (N : ℝ) ^ α) := by
  refine ⟨W * (Real.log (a + 2) + 1 / α), ?_, fun N hN => ?_⟩
  · have : 0 ≤ Real.log (a + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
    positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (0 : ℝ) ≤ a := by positivity
  have hla : 0 ≤ Real.log (a + 2) := Real.log_nonneg (by linarith)
  have hNα : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 h0.le
  have h1 : Real.log (N + a + 1) ≤ (Real.log (a + 2) + 1 / α) * (N : ℝ) ^ α := by
    calc Real.log (N + a + 1) ≤ Real.log ((a + 2) * N) := by
          apply Real.log_le_log (by positivity); nlinarith
      _ = Real.log (a + 2) + Real.log N := Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (a + 2) * (N : ℝ) ^ α + (N : ℝ) ^ α / α := by
          gcongr
          · exact le_mul_of_one_le_right hla hNα
          · exact Real.log_le_rpow_div (by positivity) h0
      _ = _ := by ring
  rw [ex, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  calc ((N : ℝ) + a + 1) ^ W = Real.exp (W * Real.log (N + a + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-! ### The recursion for the weights -/

variable {𝒢 : GClass}

/-- The bound for the numbers of terminals, including those of the leaves. -/
def bL (t : ℕ) : ℕ := 2 * bT t

def Pleaf (𝒢 : GClass) : ∀ H : Host 𝒢, Set H.V → ℕ → Prop := fun _ _ y => y = 0

def Prec (𝒢 : GClass) (t K₀ : ℕ) : ∀ H : Host 𝒢, Set H.V → ℕ → Prop := fun H U y =>
  (nbr H.K U).ncard ≤ bT t ∧ Rec H.K H.σ t K₀ U y

def Sz₁ : ℕ → (Fin np → ℕ) → Prop := fun N n => ∑ i, n i ≤ N
def Sz₂ : ℕ → (Fin np → ℕ) → Prop := fun N n => ∑ i, n i ≤ N ∧ ∀ i, 4 * n i ≤ N

theorem Itm.ncard {P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop} {q : ℕ} {x : (Σ n, PCl 𝒢 n q) × ℕ}
    (h : Itm P q x) : ∃ (H : Host 𝒢) (U : Set H.V) (τ : Fin q → H.V), Function.Injective τ ∧
    (∀ v, v ∈ Set.range τ ↔ v ∈ nbr H.K U) ∧ P H U x.2 ∧ cls (pieceOn H.K H.col U τ) = x.1 ∧
      U.ncard = x.1.1 := by
  obtain ⟨H, U, τ, h1, h2, h3, h4⟩ := h
  exact ⟨H, U, τ, h1, h2, h3, h4, by rw [← h4]; rfl⟩

theorem Awt_le_add {P P₁ P₂ : ∀ H : Host 𝒢, Set H.V → ℕ → Prop} {q N : ℕ} (r γ : ℝ≥0∞)
    (h : ∀ H U y, U.ncard = N → P H U y → P₁ H U y ∨ P₂ H U y) :
    Awt P r γ q N ≤ Awt P₁ r γ q N + Awt P₂ r γ q N := by
  classical
  have h1 : ∀ P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop, Awt P r γ q N =
      ∑' x : (Σ n, PCl 𝒢 n q) × ℕ, if Itm P q x ∧ x.1.1 = N then x.1.2.wt r * γ ^ x.2 else 0 :=
    fun P => (tsum_ite' (fun x : (Σ n, PCl 𝒢 n q) × ℕ => Itm P q x ∧ x.1.1 = N)
      fun x => x.1.2.wt r * γ ^ x.2).symm
  rw [h1, h1, h1, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : Itm P q x ∧ x.1.1 = N
  · obtain ⟨H, U, τ, a1, a2, a3, a4, a5⟩ := hx.1.ncard
    rw [ite_eq_left hx]
    rcases h H U x.2 (a5.trans hx.2) a3 with h2 | h2
    · rw [ite_eq_left (show Itm P₁ q x ∧ x.1.1 = N from ⟨⟨H, U, τ, a1, a2, h2, a4⟩, hx.2⟩)]
      exact le_self_add
    · rw [ite_eq_left (show Itm P₂ q x ∧ x.1.1 = N from ⟨⟨H, U, τ, a1, a2, h2, a4⟩, hx.2⟩)]
      exact le_add_self
  · rw [ite_eq_right hx]; exact zero_le

theorem Awt_mono {P P₁ : ∀ H : Host 𝒢, Set H.V → ℕ → Prop} {q N : ℕ} (r γ : ℝ≥0∞)
    (h : ∀ H U y, U.ncard = N → P H U y → P₁ H U y) : Awt P r γ q N ≤ Awt P₁ r γ q N := by
  have h1 := Awt_le_add (q := q) (N := N) (P := P) (P₁ := P₁) (P₂ := fun _ _ _ => False) r γ
    fun H U y h2 h3 => .inl (h H U y h2 h3)
  have h2 : Awt (𝒢 := 𝒢) (fun _ _ _ => False) r γ q N = 0 := by
    have : IsEmpty {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm (𝒢 := 𝒢) (fun _ _ _ => False) q x ∧ x.1.1 = N} :=
      ⟨fun ⟨x, ⟨_, _, _, _, _, h, _⟩, _⟩ => h⟩
    simp [Awt]
  rwa [h2, add_zero] at h1

theorem Prec_small {t K₀ N : ℕ} (hN : N ≤ K₀) (H : Host 𝒢) (U : Set H.V) (y : ℕ)
    (hU : U.ncard = N) (h : Prec 𝒢 t K₀ H U y) :
    Pleaf 𝒢 H U y ∨ (StepP t (bL t) Sz₁ (Pleaf 𝒢) H U y ∧ y ≤ N) := by
  obtain ⟨hT, h⟩ := h
  cases h with
  | leaf _ => exact .inl rfl
  | small _ sp hS =>
    have hF : sp.F.ncard ≤ bT t := by
      have : sp.F = nbr H.K U := by simp [Split.F, hS]
      rwa [this]
    have hP : ∀ i, nbr H.K (sp.P i) ⊆ sp.F := by
      rintro i w ⟨hw, u, hu, hadj⟩
      exact (sp.part_nbr hu hadj).resolve_left hw
    refine .inr ⟨⟨sp, fun _ => 0, by simp [hS], ?_, fun i => ?_, ?_, fun _ => rfl, by simp⟩, ?_⟩
    · have := sp.card_D
      unfold bL; omega
    · have h1 := (Set.ncard_le_ncard (sp.child_nbr_sub i) (Set.toFinite _)).trans
        (Set.ncard_union_le _ _)
      have h2 := Set.ncard_le_ncard (hP i) (Set.toFinite _)
      have := sp.card_D
      unfold bL; omega
    · simpa [Sz₁] using sp.sum_child_le Set.univ
    · rw [← hU]
      exact Set.ncard_le_ncard (fun v hv => sp.P_sub _ hv.1) (Set.toFinite _)
  | node h => omega

theorem Prec_large {t K₀ N : ℕ} (hN : K₀ < N) (H : Host 𝒢) (U : Set H.V) (y : ℕ)
    (hU : U.ncard = N) (h : Prec 𝒢 t K₀ H U y) :
    StepP t (bL t) Sz₂ (Prec 𝒢 t K₀) H U y := by
  obtain ⟨hT, h⟩ := h
  cases h with
  | leaf _ => omega
  | small _ sp hS => omega
  | node _ sp y hS hD hP hnb hch =>
    refine ⟨sp, y, hS, hD.trans (by unfold bL; omega), fun i => (hnb i).trans (by unfold bL; omega),
      ⟨by simpa using sp.sum_child_le Set.univ, fun i => ?_⟩, fun i => ⟨hnb i, hch i⟩, rfl⟩
    have h1 := hP i
    have h2 : (sp.child i).ncard ≤ (sp.P i).ncard :=
      Set.ncard_le_ncard (fun v hv => hv.1) (Set.toFinite _)
    change 4 * (sp.child i).ncard ≤ U.ncard
    omega

/-- The class of a piece of a decorated block is real. -/
theorem Itm.real {P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop} {q : ℕ} {x : (Σ n, PCl 𝒢 n q) × ℕ}
    (h : Itm P q x) : x.1.2.Real := by
  obtain ⟨H, U, τ, h1, h2, -, h4⟩ := h
  obtain ⟨i⟩ : Nonempty (Piece.Iso (pieceOn H.K H.col U τ) x.1.2.out) :=
    cls_eq.1 (h4.trans (cls_out _).symm)
  refine ⟨x.1.2.out, Quotient.out_eq _, i.real ?_⟩
  refine ⟨H.V, inferInstance, H.K, ⟨Sum.elim Subtype.val τ, ?_⟩, H.mem, H.block,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun u w hw => ?_⟩
  · refine Function.Injective.sumElim Subtype.val_injective h1 fun a b hab => ?_
    exact ((h2 _).1 ⟨b, rfl⟩).1 (hab ▸ a.2)
  · by_cases hwU : w ∈ U
    · exact ⟨.inl ⟨w, hwU⟩, rfl⟩
    · obtain ⟨z, hz⟩ := (h2 w).2 ⟨hwU, u, u.2, hw⟩
      exact ⟨.inr z, hz⟩

theorem Awt_leaf_le (r γ : ℝ≥0∞) (q n : ℕ) :
    Awt (Pleaf 𝒢) r γ q n ≤ ∑' c : {c : PCl 𝒢 n q // c.Real}, c.1.wt r := by
  have h : ∀ x : {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm (Pleaf 𝒢) q x ∧ x.1.1 = n},
      ∃ d : {c : PCl 𝒢 n q // c.Real}, (⟨n, d.1⟩ : Σ n, PCl 𝒢 n q) = x.1.1 := by
    rintro ⟨⟨⟨n', c⟩, y⟩, h, rfl⟩
    exact ⟨⟨c, h.real⟩, rfl⟩
  choose d hd using h
  have hy : ∀ x : {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm (Pleaf 𝒢) q x ∧ x.1.1 = n}, x.1.2 = 0 := by
    rintro ⟨x, ⟨_, _, _, _, _, h, _⟩, _⟩
    exact h
  have hinj : Function.Injective d := fun x x' h => by
    refine Subtype.ext (Prod.ext ?_ ((hy x).trans (hy x').symm))
    rw [← hd, ← hd, h]
  calc Awt (Pleaf 𝒢) r γ q n
      = ∑' x, (fun c : {c : PCl 𝒢 n q // c.Real} => c.1.wt r) (d x) := by
        refine tsum_congr fun x => ?_
        rw [hy x, pow_zero, mul_one]
        have : ∀ y y' : Σ n, PCl 𝒢 n q, y = y' → y'.2.wt r = y.2.wt r := by rintro y _ rfl; rfl
        exact this _ _ (hd x)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
        fun c : {c : PCl 𝒢 n q // c.Real} => c.1.wt r

instance (q : ℕ) : Subsingleton (PCl 𝒢 0 q) := ⟨fun a b => by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound ⟨⟨Equiv.refl _, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0⟩⟩⟩

theorem zero_classes (r : ℝ≥0∞) (hr : r ≤ 1) (q : ℕ) (p : PCl 𝒢 0 q → Prop) :
    ∑' c : {c : PCl 𝒢 0 q // p c}, c.1.wt r ≤ 1 := by
  rcases isEmpty_or_nonempty {c : PCl 𝒢 0 q // p c} with he | ⟨⟨c₀⟩⟩
  · simp
  · rw [tsum_eq_single c₀ fun c hc => (hc (Subsingleton.elim _ _)).elim, PCl.wt_eq]
    exact pow_le_one' hr _

theorem tsum_box {l N : ℕ} (p : (Fin l → ℕ) → Prop) (F : (Fin l → ℕ) → ℝ≥0∞) (T : ℝ≥0∞)
    (h : ∀ n, (∀ i, n i ≤ N) → p n → F n ≤ T) :
    ∑' n : {n : Fin l → ℕ // (∀ i, n i ≤ N) ∧ p n}, F n.1 ≤ ((N + 0 + 1 : ℕ) : ℝ≥0∞) ^ l * T := by
  classical
  let e : {n : Fin l → ℕ // (∀ i, n i ≤ N) ∧ p n} → (Fin l → Fin (N + 1)) := fun n i =>
    ⟨n.1 i, Nat.lt_succ_of_le (n.2.1 i)⟩
  have he : Function.Injective e := fun n n' h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))
  calc _ ≤ ∑' n : {n : Fin l → ℕ // (∀ i, n i ≤ N) ∧ p n}, (fun _ : Fin l → Fin (N + 1) => T) (e n) :=
        ENNReal.tsum_le_tsum fun n => h n.1 n.2.1 n.2.2
    _ ≤ ∑' _ : Fin l → Fin (N + 1), T := ENNReal.tsum_comp_le_tsum_of_injective he fun _ => T
    _ = _ := by rw [tsum_fintype]; simp

/-- The total over the numbers of terminals. -/
noncomputable def Atot (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (r γ : ℝ≥0∞) (b n : ℕ) : ℝ≥0∞ :=
  ∑ q ∈ Finset.range (b + 1), Awt P r γ q n

/-- **The weight of the recursive descriptions**, with a factor `γ` for every copied vertex. -/
theorem rec_weight (h : ExpCount 𝒢) (t : ℕ) {r γ : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r ≤ 1) (hγ : 1 ≤ γ)
    (hρ : r * γ < 1) (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) (hG : 𝒢.total r ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) (K₁ : ℕ) : ∃ K₀, K₁ ≤ K₀ ∧ ∀ N, K₀ < N →
      Atot (Prec 𝒢 t K₀) r γ (bL t) N ≤ ex (3 * ε * N) := by
  set b := bL t
  obtain ⟨α, L, C, W, h0, h1, hL, hstep⟩ := step_le h t b hγ hρ hR
  obtain ⟨L₁, hL₁, hp₁⟩ := poly_le h0 b W
  obtain ⟨L₂, hL₂, hp₂⟩ := poly_le h0 0 np
  obtain ⟨c, hc, hcC⟩ := exists_ex (C := ((b + 1 : ℕ) : ℝ≥0∞) * C)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
  let L' := c + L₁ + L + L₂
  have hL' : 0 ≤ L' := by positivity
  -- one split
  have split : ∀ (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (Sz : ℕ → (Fin np → ℕ) → Prop) (N : ℕ)
      (T : ℝ≥0∞), 1 ≤ N → (∀ n : Fin np → ℕ, (∀ i, n i ≤ N) → Sz N n →
        ∏ i, Atot P r γ b (n i) ≤ T) →
      Atot (StepP t b Sz P) r γ b N ≤ ex (L' * (N : ℝ) ^ α) * T := by
    intro P Sz N T hN hT
    have hNα : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hN) h0.le
    have h2 := tsum_box (N := N) (Sz N) (fun n => ∏ i, Atot P r γ b (n i)) T hT
    calc Atot (StepP t b Sz P) r γ b N
        ≤ ∑ _q ∈ Finset.range (b + 1), C * ((N + b + 1 : ℕ) : ℝ≥0∞) ^ W * ex (L * (N : ℝ) ^ α) *
            (((N + 0 + 1 : ℕ) : ℝ≥0∞) ^ np * T) := by
          refine Finset.sum_le_sum fun q hq => ?_
          refine (hstep P Sz q N (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).trans ?_
          exact mul_le_mul' le_rfl h2
      _ = (((b + 1 : ℕ) : ℝ≥0∞) * C) * ((N + b + 1 : ℕ) : ℝ≥0∞) ^ W * ex (L * (N : ℝ) ^ α) *
            ((N + 0 + 1 : ℕ) : ℝ≥0∞) ^ np * T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ex (c * (N : ℝ) ^ α) * ex (L₁ * (N : ℝ) ^ α) * ex (L * (N : ℝ) ^ α) *
            ex (L₂ * (N : ℝ) ^ α) * T := by
          gcongr
          · exact hcC.trans (ex_mono (le_mul_of_one_le_right hc hNα))
          · exact hp₁ N hN
          · exact hp₂ N hN
      _ = _ := by
          rw [← ex_add, ← ex_add, ← ex_add]
          congr 2
          simp only [L']; ring
  -- leaves
  obtain ⟨C₁, hC₁, hleaf⟩ := pieces_weight 𝒢 hr0 hr1 hR hG b (half_pos hε)
  obtain ⟨D₁, hD₁, hD₁'⟩ := exists_ex (C := ((b + 1 : ℕ) : ℝ≥0∞) * max 1 C₁)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (max_lt ENNReal.one_lt_top hC₁.lt_top).ne)
  have leaf : ∀ n, Atot (Pleaf 𝒢) r γ b n ≤ ex (D₁ + ε / 2 * n) := by
    intro n
    have h2 : ∀ q ∈ Finset.range (b + 1), Awt (Pleaf 𝒢) r γ q n ≤ max 1 C₁ * ex (ε / 2 * n) := by
      intro q hq
      refine (Awt_leaf_le r γ q n).trans ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine (zero_classes r hr1 q _).trans ?_
        exact le_trans (le_max_left 1 C₁) (le_mul_of_one_le_right zero_le (one_le_ex (by simp)))
      · exact (hleaf n q hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).trans
          (mul_le_mul' (le_max_right _ _) le_rfl)
    calc _ ≤ ∑ _q ∈ Finset.range (b + 1), max 1 C₁ * ex (ε / 2 * n) := Finset.sum_le_sum h2
      _ = (((b + 1 : ℕ) : ℝ≥0∞) * max 1 C₁) * ex (ε / 2 * n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by rw [ex_add]; exact mul_le_mul' hD₁' le_rfl
  -- small pieces
  obtain ⟨X, hX, hXle⟩ := rpow_le_linear h1 h0 (ε := ε / 2 / (L' + 1)) (by positivity)
  have hlin : ∀ N : ℕ, L' * (N : ℝ) ^ α ≤ L' * X + ε / 2 * N := by
    intro N
    have h2 := mul_le_mul_of_nonneg_left (hXle N (by positivity)) hL'
    have h3 : L' * (ε / 2 / (L' + 1) * N) ≤ ε / 2 * N := by
      have : L' * (ε / 2 / (L' + 1) * N) = (L' / (L' + 1)) * (ε / 2 * N) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    linarith
  let D := 1 + L' * X + np * D₁ + D₁
  have hD : 0 ≤ D := by positivity
  have small : ∀ K₀ N, N ≤ K₀ → Atot (Prec 𝒢 t K₀) r γ b N ≤ ex (D + ε * N) := by
    intro K₀ N hN
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · calc _ ≤ Atot (Pleaf 𝒢) r γ b 0 := Finset.sum_le_sum fun q _ => Awt_mono r γ
            fun H U y hU hy => (Prec_small hN H U y hU hy).elim id fun h => Nat.le_zero.1 h.2
        _ ≤ _ := (leaf 0).trans (ex_mono (by
            have : 0 ≤ L' * X := by positivity
            have : 0 ≤ np * D₁ := by positivity
            simp only [D]; push_cast; linarith))
    · have h2 : Atot (StepP t b Sz₁ (Pleaf 𝒢)) r γ b N ≤
          ex (L' * (N : ℝ) ^ α) * ex (np * D₁ + ε / 2 * N) := by
        refine split _ _ N _ hN1 fun n _ hn => ?_
        calc ∏ i, Atot (Pleaf 𝒢) r γ b (n i) ≤ ∏ i, ex (D₁ + ε / 2 * n i) :=
              Finset.prod_le_prod fun i _ => leaf _
          _ = ex (∑ i, (D₁ + ε / 2 * n i)) := ex_sum _ _
          _ ≤ _ := by
              refine ex_mono ?_
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              have h3 : ∑ i, (n i : ℝ) ≤ N := by exact_mod_cast hn
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              gcongr
      calc _ ≤ Atot (Pleaf 𝒢) r γ b N + Atot (StepP t b Sz₁ (Pleaf 𝒢)) r γ b N := by
            rw [Atot, Atot, Atot, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun q _ => Awt_le_add r γ
              fun H U y hU hy => (Prec_small hN H U y hU hy).imp id fun h => h.1
        _ ≤ ex (D - 1 + ε * N) + ex (D - 1 + ε * N) := by
            refine add_le_add ((leaf N).trans (ex_mono ?_)) (h2.trans ?_)
            · have : 0 ≤ L' * X := by positivity
              have : 0 ≤ np * D₁ := by positivity
              have : 0 ≤ ε / 2 * N := by positivity
              simp only [D]; linarith
            · rw [← ex_add]
              refine ex_mono ?_
              have := hlin N
              simp only [D]; linarith
        _ = 2 * ex (D - 1 + ε * N) := (two_mul _).symm
        _ ≤ ex 1 * ex (D - 1 + ε * N) := by
            refine mul_le_mul' ?_ le_rfl
            rw [ex, ← ENNReal.ofReal_ofNat]
            exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 : ℝ)])
        _ = _ := by rw [← ex_add]; congr 1; ring
  -- the induction
  obtain ⟨Γ, K₀, hΓ, hK, hphi⟩ := phi_step h0 h1 hL' hD hε np K₁
  have main : ∀ N, Atot (Prec 𝒢 t K₀) r γ b N ≤ ex (Phi ε Γ D α K₀ N) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : K₀ < N
      · calc _ ≤ Atot (StepP t b Sz₂ (Prec 𝒢 t K₀)) r γ b N :=
              Finset.sum_le_sum fun q _ => Awt_mono r γ fun H U y hU hy => Prec_large hN H U y hU hy
          _ ≤ ex (L' * (N : ℝ) ^ α) * ex (Phi ε Γ D α K₀ N - L' * (N : ℝ) ^ α) := by
              refine split _ _ N _ (by omega) fun n _ hn => ?_
              calc _ ≤ ∏ i, ex (Phi ε Γ D α K₀ (n i)) := Finset.prod_le_prod fun i _ =>
                    ih _ (by have := hn.2 i; omega)
                _ = ex (∑ i, Phi ε Γ D α K₀ (n i)) := ex_sum _ _
                _ ≤ _ := ex_mono (by have := hphi N n hN hn.1 hn.2; linarith)
          _ = _ := by rw [← ex_add]; congr 1; ring
      · refine (small K₀ N (not_lt.1 hN)).trans (le_of_eq ?_)
        rw [Phi, ite_eq_right hN]
  refine ⟨K₀, hK, fun N hN => (main N).trans (ex_mono ?_)⟩
  rw [Phi, ite_eq_left hN]
  have : 0 ≤ Γ * (N : ℝ) ^ α := by positivity
  linarith

/-- **[Proposition 6]** Blocks with few orbits have exponentially small weight. -/
theorem fewOrbits {t : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r < 1)
    (hR : ∑' c : Col (widthClass t), r ^ c.size ≠ ⊤) (hG : (widthClass t).total r ≠ ⊤) :
    FewOrbits (widthClass t) r := by
  classical
  have hrt : r ≠ ⊤ := hr1.ne_top
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hr'1 : r.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hrt ENNReal.one_ne_top).2 hr1
  have hlog : Real.log r.toReal < 0 := Real.log_neg hr' hr'1
  let a : ℝ := -Real.log r.toReal / 2
  have ha : 0 < a := by simp only [a]; linarith
  let γ := ex a
  have hγ : 1 ≤ γ := one_le_ex ha.le
  have hrex : r = ex (Real.log r.toReal) := by
    rw [ex, Real.exp_log hr', ENNReal.ofReal_toReal hrt]
  have hρ : r * γ < 1 := by
    conv_lhs => rw [hrex]
    rw [← ex_add, ex, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    rw [← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [a]; linarith
  have hcL : (0 : ℝ) < cL := by
    have : 0 < cL := by unfold cL; omega
    exact_mod_cast this
  let η : ℝ := a / (2 * cL)
  have hη : 0 < η := by positivity
  obtain ⟨K₀, hK₀, hmain⟩ := rec_weight (expCount t) t hr0 hr1.le hγ hρ hR hG
    (ε := η / 3) (by positivity) (32 * cN t + 1)
  obtain ⟨C₁, hC₁, hbd⟩ := pieces_weight (widthClass t) hr0 hr1.le hR hG 0 one_pos
  let δ : ℝ := 1 / (128 * (t + 1) * K₀ : ℕ)
  have hKpos : 0 < 128 * (t + 1) * K₀ := Nat.mul_pos (by omega) (by omega)
  refine ⟨δ, η, by simp only [δ]; positivity, hη, max 1 C₁ * ex ((1 + η) * K₀), ?_, fun k => ?_⟩
  · exact ENNReal.mul_ne_top (max_lt ENNReal.one_lt_top hC₁.lt_top).ne (ex_ne_top _)
  change _ ≤ _ * ex (-η * k)
  by_cases hk : K₀ < k
  · -- descriptions that copy many vertices
    have hk0 : 0 < k := by omega
    have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
    have hd : ∀ c : {c : Blk (widthClass t) k // (c.orbits : ℝ) ≤ δ * k}, ∃ y : ℕ,
        Itm (Prec (widthClass t) t K₀) 0 (⟨k, c.1.1⟩, y) ∧ k ≤ cL * y := by
      intro c
      have ho : 128 * (t + 1) * K₀ * c.1.1.out.orbits ≤ k := by
        have h2 : (c.1.1.out.orbits : ℝ) ≤ 1 / (128 * (t + 1) * K₀ : ℕ) * k := c.2
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast hKpos)] at h2
        rw [mul_comm]
        exact_mod_cast h2
      obtain ⟨σ, y, hσ, hy, hle⟩ := exists_many (t := t) (K₀ := K₀) (by omega) c.1.1.out
        (Fintype.card_fin k) c.1.out_real.mem ho
      have hempty : nbr c.1.1.out.G Set.univ = ∅ := by
        ext v; exact ⟨fun h => h.1 trivial, fun h => h.elim⟩
      refine ⟨y, ⟨⟨Fin k, inferInstance, c.1.1.out.G, c.1.1.out.col, σ, hσ, c.1.out_real.mem,
        c.1.out_real.block⟩, Set.univ, Fin.elim0, fun x => x.elim0, fun v => ?_, ⟨?_, hy⟩, ?_⟩, hle⟩
      · change _ ↔ v ∈ nbr c.1.1.out.G Set.univ
        rw [hempty]
        exact ⟨fun ⟨x, _⟩ => x.elim0, fun h => h.elim⟩
      · change (nbr c.1.1.out.G Set.univ).ncard ≤ _
        rw [hempty]; simp
      · refine Eq.trans (cls_eq.2 ⟨⟨Equiv.Set.univ _, fun _ _ => Iff.rfl, fun _ x => x.elim0,
          fun _ => rfl⟩⟩) (cls_out c.1.1)
    choose y hy hky using hd
    let F : {c : Blk (widthClass t) k // (c.orbits : ℝ) ≤ δ * k} →
        {x : (Σ n, PCl (widthClass t) n 0) × ℕ // Itm (Prec (widthClass t) t K₀) 0 x ∧ x.1.1 = k} :=
      fun c => ⟨(⟨k, c.1.1⟩, y c), hy c, rfl⟩
    have hF : Function.Injective F := by
      intro c c' h
      have h2 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (Subtype.ext (eq_of_heq (Sigma.mk.inj h2).2))
    have hge : ∀ c, ex (a * k / cL) ≤ γ ^ y c := by
      intro c
      have h2 : γ ^ y c = ex (y c * a) := by
        simp only [γ, ex]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]
      rw [h2]
      refine ex_mono ?_
      rw [div_le_iff₀ hcL]
      have h3 : (k : ℝ) ≤ cL * y c := by exact_mod_cast hky c
      calc a * k ≤ a * (cL * y c) := by gcongr
        _ = _ := by ring
    have h2 : (∑' c : {c : Blk (widthClass t) k // (c.orbits : ℝ) ≤ δ * k}, c.1.1.wt r) *
        ex (a * k / cL) ≤ ex (η * k) := by
      rw [← ENNReal.tsum_mul_right]
      calc _ ≤ ∑' c, (fun x : {x : (Σ n, PCl (widthClass t) n 0) × ℕ //
              Itm (Prec (widthClass t) t K₀) 0 x ∧ x.1.1 = k} => x.1.1.2.wt r * γ ^ x.1.2) (F c) :=
            ENNReal.tsum_le_tsum fun c => mul_le_mul' le_rfl (hge c)
        _ ≤ Awt (Prec (widthClass t) t K₀) r γ 0 k :=
            ENNReal.tsum_comp_le_tsum_of_injective hF
              fun x : {x : (Σ n, PCl (widthClass t) n 0) × ℕ //
                Itm (Prec (widthClass t) t K₀) 0 x ∧ x.1.1 = k} => x.1.1.2.wt r * γ ^ x.1.2
        _ ≤ Atot (Prec (widthClass t) t K₀) r γ (bL t) k :=
            Finset.single_le_sum (f := fun q => Awt (Prec (widthClass t) t K₀) r γ q k)
              (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos _))
        _ ≤ ex (3 * (η / 3) * k) := hmain k hk
        _ = _ := by congr 1; ring
    have h3 : a * k / cL = 2 * (η * k) := by simp only [η]; field_simp
    calc _ = (∑' c : {c : Blk (widthClass t) k // (c.orbits : ℝ) ≤ δ * k}, c.1.1.wt r) *
          ex (a * k / cL) * ex (-(a * k / cL)) := by
          rw [mul_assoc, ← ex_add, add_neg_cancel, ex_zero, mul_one]
      _ ≤ ex (η * k) * ex (-(a * k / cL)) := mul_le_mul' h2 le_rfl
      _ = ex (-η * k) := by rw [← ex_add, h3]; congr 1; ring
      _ ≤ _ := le_mul_of_one_le_left zero_le (one_le_mul (le_max_left _ _)
          (one_le_ex (by positivity)))
  · have hkK : (k : ℝ) ≤ K₀ := by exact_mod_cast not_lt.1 hk
    have h2 : ∑' c : {c : PCl (widthClass t) k 0 // c.Real}, c.1.wt r ≤ max 1 C₁ * ex k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact (zero_classes r hr1.le 0 _).trans ((le_max_left _ _).trans
          (le_mul_of_one_le_right zero_le (one_le_ex (by simp))))
      · refine (hbd k 0 hk0 le_rfl).trans (mul_le_mul' (le_max_right _ _) ?_)
        rw [one_mul]; rfl
    calc _ ≤ ∑' c : {c : PCl (widthClass t) k 0 // c.Real}, c.1.wt r :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            fun c : {c : PCl (widthClass t) k 0 // c.Real} => c.1.wt r
      _ ≤ _ := h2
      _ ≤ max 1 C₁ * (ex ((1 + η) * K₀) * ex (-η * k)) := by
          refine mul_le_mul' le_rfl ?_
          rw [← ex_add]
          refine ex_mono ?_
          nlinarith
      _ = _ := (mul_assoc _ _ _).symm

end BTW
