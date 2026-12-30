/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A parameter for a curve that crosses the guide in straight fibers. Hits get places divisible
by four, crossings with other curves get places that leave remainder two.
-/
import Arcs
import Interp
import Per

open Set Topology

namespace DiskGraphs

variable {S : Type*} [TopologicalSpace S] [T2Space S]

theorem circle_rep (r₀ : ℝ) (θ : UnitAddCircle) :
    ∃ r ∈ Ico r₀ (r₀ + 1), (r : UnitAddCircle) = θ := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have h : θ ∈ (univ : Set UnitAddCircle) := mem_univ θ
  rw [← AddCircle.coe_image_Ico_eq (1 : ℝ) r₀] at h
  exact h

/-- A path on an interval that stays on a simple closed curve has a parameter. -/
theorem lift_loop_on {g : Loop S} (hg : g.Simple) {y : ℝ → S} {a b : ℝ} (ab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hr : ∀ t ∈ Icc a b, y t ∈ range g) {t₀ r₀ : ℝ}
    (ht : t₀ ∈ Icc a b) (h0 : g r₀ = y t₀) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ t₀ = r₀ ∧ ∀ t ∈ Icc a b, g (θ t) = y t := by
  have E : ∀ t ∈ Icc a b, IccExtend ab ((Icc a b).restrict y) t = y t := fun t h =>
    IccExtend_of_mem ab _ h
  obtain ⟨θ, h1, h2, h3⟩ := lift_loop hg (y := IccExtend ab ((Icc a b).restrict y))
    (continuous_IccExtend_iff.2 (continuousOn_iff_continuous_restrict.1 hy))
    (fun t => hr _ (projIcc a b ab t).2) (t₀ := t₀) (r₀ := r₀) (by rw [E _ ht]; exact h0)
  exact ⟨θ, h1, h2, fun t h => (h3 t).trans (E t h)⟩

theorem exists_param {h : Loop S} (hh : h.Simple) {A B : Type*} [Finite A] [Finite B]
    (c : A → ℝ → S) (hc : ∀ a, ContinuousOn (c a) (Icc (-2) 2))
    (ic : ∀ a, InjOn (c a) (Icc (-2) 2)) (rc : ∀ a, ∀ s ∈ Icc (-2 : ℝ) 2, c a s ∈ range h)
    (Pt : B → S) (rP : ∀ b, Pt b ∈ range h) {P₀ : S} (r0 : P₀ ∈ range h)
    (d0 : ∀ a, ∀ s ∈ Icc (-2 : ℝ) 2, c a s ≠ P₀) (d0' : ∀ b, Pt b ≠ P₀)
    (dA : ∀ a a', a ≠ a' → ∀ s ∈ Icc (-2 : ℝ) 2, ∀ s' ∈ Icc (-2 : ℝ) 2, c a s ≠ c a' s')
    (dB : ∀ a b, ∀ s ∈ Icc (-2 : ℝ) 2, c a s ≠ Pt b) (iP : Function.Injective Pt) :
    ∃ (γ : ℝ → S) (L : ℝ) (pl : A → ℕ) (up : A → Prop) (q : B → ℕ), 0 < L ∧ Continuous γ ∧
      (∀ t, γ (t + L) = γ t) ∧ InjOn γ (Ico 0 L) ∧ range γ = range h ∧
      (∀ a, pl a % 4 = 0 ∧ 0 < pl a ∧ (pl a : ℝ) + 2 ≤ L) ∧ Function.Injective pl ∧
      (∀ a, ∀ s ∈ Ioo (-2 : ℝ) 2, γ (pl a + s) = c a (sg (up a) * s)) ∧
      ∀ b, q b % 4 = 2 ∧ (q b : ℝ) < L ∧ γ (q b) = Pt b := by
  classical
  obtain ⟨r₁, hr₁⟩ := r0
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective r₁
  change h (r₀ : UnitAddCircle) = P₀ at hr₁
  have hr₂ : h ((r₀ + 1 : ℝ) : UnitAddCircle) = P₀ := by rw [AddCircle.coe_add_period]; exact hr₁
  -- the parameter of a point
  have par : ∀ Q ∈ range h, Q ≠ P₀ → ∃ r ∈ Ioo r₀ (r₀ + 1), h (r : UnitAddCircle) = Q := by
    rintro Q ⟨θ, rfl⟩ n
    obtain ⟨r, hr, rfl⟩ := circle_rep r₀ θ
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, rfl⟩
    rintro rfl; exact n hr₁
  have z0 : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have ex : ∀ a, ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 ∈ Ioo r₀ (r₀ + 1) ∧
      ∀ s ∈ Icc (-2 : ℝ) 2, h (θ s) = c a s := by
    intro a
    obtain ⟨r, hr, e⟩ := par _ (rc a 0 z0) (d0 a 0 z0)
    obtain ⟨θ, h1, h2, h3⟩ := lift_loop_on hh (by norm_num) (hc a) (rc a) z0 e
    exact ⟨θ, h1, by rw [h2]; exact hr, h3⟩
  choose θ cθ θ0 hθ using ex
  have inside : ∀ a, ∀ s ∈ Icc (-2 : ℝ) 2, θ a s ∈ Ioo r₀ (r₀ + 1) := by
    intro a s hs
    have conn : (θ a '' Icc (-2) 2).OrdConnected :=
      (isPreconnected_Icc.image _ (cθ a).continuousOn).ordConnected
    have m0 : θ a 0 ∈ θ a '' Icc (-2) 2 := ⟨0, z0, rfl⟩
    have ms : θ a s ∈ θ a '' Icc (-2) 2 := ⟨s, hs, rfl⟩
    constructor
    · by_contra w
      obtain ⟨s', hs', e⟩ := conn.out ms m0 ⟨not_lt.1 w, (θ0 a).1.le⟩
      exact d0 a s' hs' (by rw [← hθ a s' hs', e]; exact hr₁)
    · by_contra w
      obtain ⟨s', hs', e⟩ := conn.out m0 ms ⟨(θ0 a).2.le, not_lt.1 w⟩
      exact d0 a s' hs' (by rw [← hθ a s' hs', e]; exact hr₂)
  have iθ : ∀ a, InjOn (θ a) (Icc (-2) 2) := fun a s hs s' hs' e =>
    ic a hs hs' (by rw [← hθ a s hs, ← hθ a s' hs', e])
  let up : A → Prop := fun a => StrictMonoOn (θ a) (Icc (-2) 2)
  have ms : ∀ a, MapsTo (fun s : ℝ => sg (up a) * s) (Icc (-2) 2) (Icc (-2) 2) := by
    intro a s hs
    rcases sg_cases (up a) with ⟨-, r⟩ | ⟨-, r⟩ <;> simp only [r] <;> constructor <;>
      linarith [hs.1, hs.2]
  have mono : ∀ a, StrictMonoOn (fun s => θ a (sg (up a) * s)) (Icc (-2) 2) := by
    intro a
    rcases sg_cases (up a) with ⟨u, r⟩ | ⟨u, r⟩
    · simp only [r, one_mul]; exact u
    · have anti := ((cθ a).continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) (iθ a)
        ).resolve_left u
      intro s hs s' hs' l
      exact anti (ms a hs') (ms a hs) (by simp only [r]; linarith)
  have exB : ∀ b, ∃ r ∈ Ioo r₀ (r₀ + 1), h (r : UnitAddCircle) = Pt b := fun b =>
    par _ (rP b) (d0' b)
  choose tb htb etb using exB
  let τ : A ⊕ B → ℝ → ℝ := Sum.elim (fun a s => θ a (sg (up a) * s)) (fun b _ => tb b)
  let ρ : A ⊕ B → ℝ := Sum.elim (fun _ => 2) (fun _ => 0)
  let o : A ⊕ B → ℕ := Sum.elim (fun _ => 0) (fun _ => 2)
  have pt : ∀ s : ℝ, s ∈ Icc (-0 : ℝ) 0 → s = 0 := fun s hs => by
    rw [neg_zero] at hs; exact le_antisymm hs.2 hs.1
  obtain ⟨n, idx, R, i1, i2, R1, R2, R3, R4, R5⟩ := exists_places τ ρ o
    (by rintro (a | b) <;> simp [ρ]) (by rintro (a | b) <;> simp [ρ])
    (by rintro (a | b) <;> simp [o])
    (by
      rintro (a | b)
      · exact ((cθ a).comp (by fun_prop)).continuousOn
      · exact continuousOn_const)
    (by
      rintro (a | b)
      · exact mono a
      · intro s hs s' hs' l
        exact absurd l (by rw [pt s hs, pt s' hs']; exact lt_irrefl _)) (r₀ := r₀)
    (by
      rintro (a | b) s hs
      · exact inside a _ (ms a hs)
      · exact htb b)
    (by
      have hA : ∀ a, ∀ s ∈ Icc (-2 : ℝ) 2, h (θ a (sg (up a) * s)) = c a (sg (up a) * s) :=
        fun a s hs => hθ a _ (ms a hs)
      rintro (a | b) (a' | b') ne s hs s' hs' e
      · refine dA a a' (fun w => ne (by rw [w])) _ (ms a hs) _ (ms a' hs') ?_
        rw [← hA a s hs, ← hA a' s' hs']; exact congrArg (fun r : ℝ => h r) e
      · refine dB a b' _ (ms a hs) ?_
        rw [← hA a s hs, ← etb]; exact congrArg (fun r : ℝ => h r) e
      · refine dB a' b _ (ms a' hs') ?_
        rw [← hA a' s' hs', ← etb]; exact congrArg (fun r : ℝ => h r) e.symm
      · refine ne (congrArg Sum.inr (iP ?_))
        rw [← etb, ← etb]; exact congrArg (fun r : ℝ => h r) e)
  set L : ℝ := 8 * (n + 1) with hL
  have L0 : 0 < L := by positivity
  let g : ℝ → S := fun t => h ((R t : ℝ) : UnitAddCircle)
  have gc : ContinuousOn g (Icc 0 L) :=
    (h.continuous.comp (AddCircle.continuous_mk' 1)).comp_continuousOn R1
  have ge : g 0 = g L := by
    change h _ = h _
    rw [R3, R4, AddCircle.coe_add_period]
  have Rm : ∀ t ∈ Ico 0 L, R t ∈ Ico r₀ (r₀ + 1) := fun t ht =>
    ⟨by rw [← R3]; exact R2.monotoneOn ⟨le_rfl, L0.le⟩ (Ico_subset_Icc_self ht) ht.1,
      by rw [← R4]; exact R2 (Ico_subset_Icc_self ht) ⟨L0.le, le_rfl⟩ ht.2⟩
  have gi : InjOn g (Ico 0 L) := by
    intro t ht s hs e
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := r₀) (Rm t ht) (Rm s hs)).1
      (hh e)
    exact R2.injOn (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hs) this
  have pe : ∀ t ∈ Icc 0 L, per g L t = g t := fun t ht => per_eq L0 ge ht
  have big : ∀ k, (8 : ℝ) * (idx k + 1) + 8 ≤ L := fun k => by
    have : (idx k : ℝ) + 1 ≤ n := by exact_mod_cast i2 k
    rw [hL]; linarith
  have idx0 : ∀ k, (0 : ℝ) ≤ idx k := fun k => Nat.cast_nonneg _
  refine ⟨per g L, L, fun a => 8 * (idx (.inl a) + 1), up, fun b => 8 * (idx (.inr b) + 1) + 2, L0,
    per_cont L0 gc ge, per_add L0, ?_, ?_, fun a => ⟨by beta_reduce; omega, by beta_reduce; omega, ?_⟩, fun a a' e => ?_,
    fun a s hs => ?_, fun b => ⟨by beta_reduce; omega, ?_, ?_⟩⟩
  · intro t ht s hs e
    rw [pe t (Ico_subset_Icc_self ht), pe s (Ico_subset_Icc_self hs)] at e
    exact gi ht hs e
  · ext P
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨m, s, hs, rfl⟩ := per_base L0 t
      rw [per_int L0, pe s (Ico_subset_Icc_self hs)]
      exact ⟨_, rfl⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨r, hr, rfl⟩ := circle_rep r₀ θ
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc L0.le R1
        (show r ∈ Icc (R 0) (R L) by rw [R3, R4]; exact Ico_subset_Icc_self hr)
      refine ⟨t, (pe t ht).trans ?_⟩
      change h _ = h _
      rw [e]
  · have := big (.inl a); push_cast; linarith
  · have : idx (.inl a) = idx (.inl a') := by simp only at e; omega
    exact Sum.inl_injective (i1 this)
  · have hs' := Ioo_subset_Icc_self hs
    have b1 := big (.inl a)
    have b2 := idx0 (.inl a)
    have := R5 (.inl a) s hs'
    simp only [o, τ, Sum.elim_inl, Nat.cast_zero, add_zero] at this
    push_cast
    rw [pe _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    change h _ = _
    rw [this]; exact hθ a _ (ms a hs')
  · have := big (.inr b); push_cast; linarith
  · have b1 := big (.inr b)
    have b2 := idx0 (.inr b)
    have := R5 (.inr b) 0 ⟨by simp [ρ], by simp [ρ]⟩
    simp only [o, τ, Sum.elim_inr, add_zero, Nat.cast_ofNat] at this
    push_cast
    rw [pe _ ⟨by linarith, by linarith⟩]
    change h _ = _
    rw [this]; exact etb b

end DiskGraphs
