import CdTwo.Pres
import CdTwo.Fibre
import CdTwo.Euler

/-!
The cells of a level form free modules over the group ring of any group acting freely, and an exact
level gives a finite free resolution of length two.
-/

open Finset Module

namespace CdTwo
namespace CubeCx

variable {ι : Type} [LinearOrder ι] {Y : CubeCx ι} {K : Type} [Group K] [MulAction K Y.Cube]

/-- A group acting freely on vertices acts freely on cubes. -/
lemma Acts.free' (hN : Y.Acts K) (n : K) : ∀ c : Y.Cube, n • c = c → n = 1 := by
  suffices ∀ m (c : Y.Cube), (Y.col c).card = m → n • c = c → n = 1 from fun c => this _ c rfl
  intro m
  induction m with
  | zero => intro c hc h; exact hN.free n c (card_eq_zero.mp hc) h
  | succ m ih =>
    intro c hc h
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (Y.col c).card)
    refine ih (Y.d false i c) (by rw [Y.col_d _ _ _ hi, card_erase_of_mem hi]; omega) ?_
    rw [← hN.d n false i c hi, h]

/-- The `(k-1)`-cells of the level, cut from the crossing `k`-cubes. -/
def Sl (hN : Y.Acts K) (t : ℤ) (k : ℕ) : SubMulAction K Y.Cube where
  carrier := {c | c ∈ Y.cross t ∧ (Y.col c).card = k}
  smul_mem' n c h := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hN.ht]; exact h1
    · unfold top at *; rw [hN.ht, hN.col]; exact h2
    · rw [hN.col]; exact h3

section res

variable (hN : Y.Acts K) (t : ℤ)

/-- Chains on cells, as chains on cubes. -/
noncomputable def J (k : ℕ) : (Y.Sl hN t k →₀ ℤ) →ₗ[ℤ] Y.Ch := Finsupp.lmapDomain ℤ ℤ Subtype.val

/-- Keep only the crossing `k`-cubes. -/
noncomputable def Pr (k : ℕ) : Y.Ch →ₗ[ℤ] (Y.Sl hN t k →₀ ℤ) :=
  Finsupp.lsubtypeDomain (Y.Sl hN t k : Set Y.Cube)

lemma J_single (k : ℕ) (s : Y.Sl hN t k) (a : ℤ) :
    Y.J hN t k (Finsupp.single s a) = Finsupp.single s.1 a := by
  simp [J]

lemma Pr_apply (k : ℕ) (x : Y.Ch) (s : Y.Sl hN t k) : Y.Pr hN t k x s = x s.1 := rfl

lemma Pr_J (k : ℕ) (x) : Y.Pr hN t k (Y.J hN t k x) = x := by
  ext s
  rw [Pr_apply]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective x s

lemma Pr_mem {k : ℕ} {c : Y.Cube} (h : c ∈ Y.cross t ∧ (Y.col c).card = k) (a : ℤ) :
    Y.Pr hN t k (Finsupp.single c a) = Finsupp.single ⟨c, h⟩ a := by
  classical
  ext s
  rw [Pr_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

lemma Pr_notMem {k : ℕ} {c : Y.Cube} (h : ¬ (c ∈ Y.cross t ∧ (Y.col c).card = k)) (a : ℤ) :
    Y.Pr hN t k (Finsupp.single c a) = 0 := by
  classical
  ext s
  rw [Pr_apply, Finsupp.single_apply, ite_eq_right]; · rfl
  rintro rfl; exact h s.2

lemma cut_single (c : Y.Cube) (a : ℤ) [Decidable (c ∈ Y.cross t)] : Y.cut t (Finsupp.single c a) =
    if c ∈ Y.cross t then Finsupp.single c a else 0 := by
  unfold cut; by_cases h : c ∈ Y.cross t <;> simp [h]

lemma Pr_cut (k : ℕ) (x : Y.Ch) : Y.Pr hN t k (Y.cut t x) = Y.Pr hN t k x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single c a =>
    rw [cut_single]
    by_cases h : c ∈ Y.cross t
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, map_zero, Pr_notMem]; exact fun h' => h h'.1

/-- Chains of `k`-cubes. -/
abbrev dim (Y : CubeCx ι) (k : ℕ) : Set Y.Cube := {c | (Y.col c).card = k}

lemma J_Pr {k : ℕ} {x : Y.Ch} (h : x ∈ Y.on (Y.dim k)) :
    Y.J hN t k (Y.Pr hN t k x) = Y.cut t x := by
  classical
  replace h : x ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' Y.dim k) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    simp only
    rw [cut_single]
    by_cases h : c ∈ Y.cross t
    · rw [ite_eq_left h, Pr_mem hN t ⟨h, hc⟩, J_single]
    · rw [ite_eq_right h, Pr_notMem hN t (fun h' => h h'.1), map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, map_smul, hx]

lemma J_mem (k : ℕ) (x) : Y.J hN t k x ∈ Y.on (Y.cross t ∩ Y.dim k) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single s a => rw [J_single]; exact Finsupp.single_mem_supported ℤ a s.2

lemma bd_dim {k : ℕ} {c : Y.Cube} (hc : (Y.col c).card = k + 1) (a : ℤ) :
    Y.bd (Finsupp.single c a) ∈ Y.on (Y.dim k) := by
  have : ∀ ε, Y.face ε (Finsupp.single c a) ∈ Y.on (Y.dim k) := fun ε => by
    rw [face_single]
    refine Submodule.smul_mem _ _ (sum_mem fun i hi => Finsupp.single_mem_supported ℤ _ ?_)
    show (Y.col _).card = k
    rw [Y.col_d _ _ _ hi, card_erase_of_mem hi, hc]; rfl
  exact sub_mem (this _) (this _)

lemma bd_J (k : ℕ) (x) : Y.bd (Y.J hN t (k + 1) x) ∈ Y.on (Y.dim k) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | single s a => rw [J_single]; exact bd_dim s.2.2 a

/-- The boundary of the level, on cells. -/
noncomputable def pd (k : ℕ) : (Y.Sl hN t (k + 1) →₀ ℤ) →ₗ[ℤ] (Y.Sl hN t k →₀ ℤ) :=
  Y.Pr hN t k ∘ₗ Y.bd ∘ₗ Y.J hN t (k + 1)

lemma J_pd (k : ℕ) (x) : Y.J hN t k (Y.pd hN t k x) = Y.lbd t (Y.J hN t (k + 1) x) :=
  J_Pr hN t (bd_J hN t k x)

lemma pd_Pr (k : ℕ) {y : Y.Ch} (hy : y ∈ Y.on (Y.cross t)) :
    Y.pd hN t k (Y.Pr hN t (k + 1) y) = Y.Pr hN t k (Y.lbd t y) := by
  replace hy : y ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' Y.cross t) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    simp only
    show _ = Y.Pr hN t k (Y.cut t (Y.bd _))
    rw [Pr_cut]
    by_cases h : (Y.col c).card = k + 1
    · rw [Pr_mem hN t ⟨hc, h⟩]
      show Y.Pr hN t k (Y.bd (Y.J hN t (k + 1) _)) = _
      rw [J_single]
    · rw [Pr_notMem hN t (fun h' => h h'.2), map_zero]
      ext s
      rw [Pr_apply]
      rcases Nat.eq_zero_or_pos (Y.col c).card with h0 | h0
      · rw [Y.bd_vertices (Finsupp.single_mem_supported ℤ _ (card_eq_zero.mp h0))]; rfl
      · have hm := bd_dim (Y := Y) (c := c) (k := (Y.col c).card - 1) (by omega) 1
        by_contra hne
        have : (Y.col s.1).card = (Y.col c).card - 1 :=
          hm (Finsupp.mem_support_iff.mpr fun e => hne e.symm)
        have := s.2.2
        omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

lemma pd_pd (k : ℕ) (x) : Y.pd hN t k (Y.pd hN t (k + 1) x) = 0 := by
  rw [← Pr_J hN t k (Y.pd hN t k _), J_pd, J_pd, lbd_lbd, map_zero]

/-- The sum of the coefficients. -/
noncomputable def tot (S : Type) : (S →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp] lemma tot_single {S : Type} (s : S) (a : ℤ) : tot S (Finsupp.single s a) = a := by simp [tot]

lemma laug_J_one (x) : Y.laug (Y.J hN t 1 x) = tot _ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single s a => rw [J_single, tot_single]; simp [laug, show (Y.col s.1).card = 1 from s.2.2]

lemma laug_J {k : ℕ} (hk : k ≠ 1) (x) : Y.laug (Y.J hN t k x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single s a =>
    rw [J_single]; simp [laug, show (Y.col s.1).card = k from s.2.2, hk]

lemma lbd_J_one (x) : Y.lbd t (Y.J hN t 1 x) = 0 := by
  have h : Y.bd (Y.J hN t 1 x) ∈ Y.on (Y.cross t)ᶜ := Y.on_mono (fun c hc => by
    rintro ⟨h1, h2⟩
    have hc : (Y.col c).card = 0 := hc
    unfold top at h2; rw [hc] at h2; simp at h2; omega) (bd_J hN t 0 x)
  exact Y.cut_of_disj h

/-- The number of crossing edges, with signs, met by the boundary of a square is zero. -/
lemma tot_pd (x) : tot _ (Y.pd hN t 1 x) = 0 := by
  classical
  -- count the vertices above the level
  let w : Y.Ch →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _
    (if t < Y.ht c then 1 else 0)
  have hw : ∀ z ∈ Y.on (Y.dim 1), Y.laug (Y.cut t z) = w (Y.bd z) := by
    intro z hz
    replace hz : z ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' Y.dim 1) := by
      rwa [← Finsupp.supported_eq_span_single]
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      have hc : (Y.col c).card = 1 := hc
      obtain ⟨i, hi⟩ := card_eq_one.mp hc
      have mi : i ∈ Y.col c := by simp [hi]
      simp only
      rw [cut_single]
      show _ = w (Y.face true _ - Y.face false _)
      rw [face_single, face_single, hi]
      have e : ∀ u : Y.Cube, w (Finsupp.single u 1) = if t < Y.ht u then 1 else 0 := fun u => by
        simp [w]
      simp only [sum_singleton, one_smul, sgn, filter_singleton, lt_irrefl, ite_false,
        card_empty, pow_zero, map_sub, e, Y.ht_bot i c mi, Y.ht_top i c mi]
      have hcr : c ∈ Y.cross t ↔ Y.ht c ≤ t ∧ t < Y.ht c + 1 := by
        show _ ∧ t < Y.ht c + _ ↔ _; rw [hc]; rfl
      by_cases h : c ∈ Y.cross t
      · rw [ite_eq_left h]
        have h := hcr.mp h
        rw [ite_eq_left h.2, ite_eq_right (not_lt.mpr h.1)]; simp [laug, hc]
      · rw [ite_eq_right h]
        rw [hcr] at h
        by_cases h1 : t < Y.ht c
        · rw [ite_eq_left h1, ite_eq_left (by omega)]; simp
        · rw [ite_eq_right h1, ite_eq_right (by omega)]; simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  rw [← laug_J_one, J_pd]
  show Y.laug (Y.cut t _) = 0
  rw [hw _ (bd_J hN t 1 x), bd_bd, map_zero]

/-! ### Linearity over the group ring -/

include hN in
lemma bd_smul (n : K) (c : Y.Cube) : Y.bd (Finsupp.single (n • c) 1) =
    Finsupp.mapDomain (n • ·) (Y.bd (Finsupp.single c 1)) := by
  have : ∀ ε, Y.face ε (Finsupp.single (n • c) 1) =
      Finsupp.lmapDomain ℤ ℤ (n • ·) (Y.face ε (Finsupp.single c 1)) := fun ε => by
    rw [face_single, face_single, hN.col, map_smul, map_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hN.d n ε i c hi]
  show Y.face true _ - Y.face false _ = Finsupp.lmapDomain ℤ ℤ (n • ·) (Y.face true _ - Y.face false _)
  rw [this, this, map_sub]

lemma Pr_smul (k : ℕ) (n : K) (x : Y.Ch) : Y.Pr hN t k (Finsupp.mapDomain (n • ·) x) =
    Finsupp.mapDomain (n • ·) (Y.Pr hN t k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]
  | single c a =>
    rw [Finsupp.mapDomain_single]
    by_cases h : c ∈ Y.cross t ∧ (Y.col c).card = k
    · rw [Pr_mem hN t h, Finsupp.mapDomain_single,
        Pr_mem hN t ((Y.Sl hN t k).smul_mem n h)]; rfl
    · rw [Pr_notMem hN t h, Pr_notMem hN t, Finsupp.mapDomain_zero]
      intro h'
      have := (Y.Sl hN t k).smul_mem n⁻¹ h'
      rw [inv_smul_smul] at this; exact h this

/-- The boundary, linear over the group ring. -/
noncomputable def pdl (k : ℕ) : Chn K (Y.Sl hN t (k + 1)) →ₗ[ZG K] Chn K (Y.Sl hN t k) :=
  mkLin (Y.pd hN t k).toAddMonoidHom fun n s => by
    rw [smul_def', one_smul]
    show Y.Pr hN t k (Y.bd (Y.J hN t (k + 1) _)) =
      Finsupp.mapDomain (n • ·) (Y.Pr hN t k (Y.bd (Y.J hN t (k + 1) _)))
    rw [J_single, J_single, ← Pr_smul, ← bd_smul hN]; rfl

/-- The augmentation, linear over the group ring. -/
noncomputable def totl : Chn K (Y.Sl hN t 1) →ₗ[ZG K] Triv K :=
  mkLin (V := Triv K) (tot (Y.Sl hN t 1)) fun n s => by
    rw [triv_smul, CdTwo.aug_single]
    exact (tot_single _ _).trans ((one_mul _).trans (tot_single _ _)).symm

/-- The cells of an exact level form an exact sequence `0 → C₃ → C₂ → C₁ → ℤ → 0`. -/
theorem cell_exact (h3 : ∀ c, (Y.col c).card ≤ 3)
    (hE : ∀ x ∈ Y.on (Y.cross t), Y.lbd t x = 0 → Y.laug x = 0 →
      ∃ y ∈ Y.on (Y.cross t), Y.lbd t y = x)
    (hne : (Y.cross t).Nonempty) :
    (∀ x : Chn K (Y.Sl hN t 2), Y.pdl hN t 1 x = 0 → ∃ y : Chn K (Y.Sl hN t 3), Y.pdl hN t 2 y = x) ∧
    (∀ x : Chn K (Y.Sl hN t 1), Y.totl hN t x = 0 → ∃ y : Chn K (Y.Sl hN t 2), Y.pdl hN t 1 y = x) ∧
    Function.Injective (Y.pdl hN t 2) ∧ ∃ v, Y.totl hN t v = (show Triv K from (1 : ℤ)) := by
  -- exactness on cells
  have ex : ∀ k x, Y.pd hN t k x = 0 → Y.laug (Y.J hN t (k + 1) x) = 0 →
      ∃ y, Y.pd hN t (k + 1) y = x := by
    intro k x h1 h2
    obtain ⟨y, hy, hyx⟩ := hE _ (Y.on_mono Set.inter_subset_left (J_mem hN t _ x))
      (by rw [← J_pd, h1, map_zero]) h2
    exact ⟨_, by rw [pd_Pr hN t _ hy, hyx, Pr_J]⟩
  have ex0 : ∀ x, tot _ x = 0 → ∃ y, Y.pd hN t 1 y = x := by
    intro x h
    obtain ⟨y, hy, hyx⟩ := hE _ (Y.on_mono Set.inter_subset_left (J_mem hN t _ x))
      (lbd_J_one hN t x) (by rw [laug_J_one, h])
    exact ⟨_, by rw [pd_Pr hN t _ hy, hyx, Pr_J]⟩
  -- some edge crosses
  have hedge : ∀ m c, (Y.col c).card = m → c ∈ Y.cross t → ∃ s, s ∈ Y.cross t ∧ (Y.col s).card = 1 := by
    intro m
    induction m with
    | zero =>
      rintro c hc ⟨h1, h2⟩
      unfold top at h2; rw [hc] at h2; simp at h2; omega
    | succ m ih =>
      rintro c hc ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨c, ⟨h1, h2⟩, hc⟩
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (Y.col c).card)
      have hcd : ∀ ε, (Y.col (Y.d ε i c)).card = m := fun ε => by
        rw [Y.col_d _ _ _ hi, card_erase_of_mem hi, hc]; rfl
      by_cases h : t < Y.ht c + m
      · refine ih (Y.d false i c) (hcd _) ⟨by rw [Y.ht_bot i c hi]; exact h1, ?_⟩
        unfold top; rw [Y.ht_bot i c hi, hcd]; exact h
      · refine ih (Y.d true i c) (hcd _) ⟨by rw [Y.ht_top i c hi]; omega, ?_⟩
        rw [Y.top_d_true hi]; exact h2
  obtain ⟨c, hc⟩ := hne
  obtain ⟨s, hs⟩ := hedge _ c rfl hc
  refine ⟨fun x h => ex 1 x h (laug_J hN t (by omega) x), ex0,
    (injective_iff_map_eq_zero _).mpr fun x hx => ?_, cell K (⟨s, hs⟩ : Y.Sl hN t 1) 1, tot_single _ _⟩
  obtain ⟨y, hy⟩ := ex 2 x hx (laug_J hN t (by omega) x)
  have : y = 0 := by
    ext s; have := s.2.2; have := h3 s.1; omega
  rw [this, map_zero] at hy; exact hy.symm

/-- **A finite free resolution.** -/
theorem finRes (h3 : ∀ c, (Y.col c).card ≤ 3)
    (hE : ∀ x ∈ Y.on (Y.cross t), Y.lbd t x = 0 → Y.laug x = 0 →
      ∃ y ∈ Y.on (Y.cross t), Y.lbd t y = x)
    (hne : (Y.cross t).Nonempty) (hf : ∀ k, Finite (Orb K (Y.Sl hN t k))) :
    FinRes K (Nat.card (Orb K (Y.Sl hN t 3))) (Nat.card (Orb K (Y.Sl hN t 2)))
      (Nat.card (Orb K (Y.Sl hN t 1))) := by
  have hfree : ∀ k (n : K) (s : Y.Sl hN t k), n • s = s → n = 1 := fun k n s h =>
    hN.free' n s.1 (congrArg Subtype.val h)
  let b : ∀ k, Chn K (Y.Sl hN t k) ≃ₗ[ZG K] (Fin (Nat.card (Orb K (Y.Sl hN t k))) → ZG K) := fun k =>
    ((cbasis (hfree k)).reindex (Finite.equivFin _)).equivFun
  obtain ⟨ex, ex0, inj, ⟨v, hv⟩⟩ := cell_exact hN t h3 hE hne
  refine ⟨(b 2).toLinearMap ∘ₗ Y.pdl hN t 2 ∘ₗ (b 3).symm.toLinearMap,
    (b 1).toLinearMap ∘ₗ Y.pdl hN t 1 ∘ₗ (b 2).symm.toLinearMap,
    Y.totl hN t ∘ₗ (b 1).symm.toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact (b 2).injective.comp (inj.comp (b 3).symm.injective)
  · intro z
    obtain ⟨z, rfl⟩ := (b 2).surjective z
    show b 1 (Y.pdl hN t 1 ((b 2).symm (b 2 z))) = 0 ↔ _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.map_eq_zero_iff]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := ex z h
      refine ⟨b 3 y, ?_⟩
      show b 2 (Y.pdl hN t 2 ((b 3).symm (b 3 y))) = _
      rw [LinearEquiv.symm_apply_apply]; exact congrArg (b 2) hy
    · rintro ⟨y, hy⟩
      have hy : Y.pdl hN t 2 ((b 3).symm y) = z := (b 2).injective hy
      rw [← hy]; exact pd_pd hN t 1 _
  · intro z
    obtain ⟨z, rfl⟩ := (b 1).surjective z
    show Y.totl hN t ((b 1).symm (b 1 z)) = 0 ↔ _
    rw [LinearEquiv.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := ex0 z h
      refine ⟨b 2 y, ?_⟩
      show b 1 (Y.pdl hN t 1 ((b 2).symm (b 2 y))) = _
      rw [LinearEquiv.symm_apply_apply]; exact congrArg (b 1) hy
    · rintro ⟨y, hy⟩
      have hy : Y.pdl hN t 1 ((b 2).symm y) = z := (b 1).injective hy
      rw [← hy]; exact tot_pd hN t _
  · intro z
    refine ⟨b 1 ((MonoidAlgebra.single 1 (show ℤ from z) : ZG K) • v), ?_⟩
    show Y.totl hN t ((b 1).symm (b 1 _)) = z
    rw [LinearEquiv.symm_apply_apply, map_smul, hv, triv_smul, CdTwo.aug_single]
    exact mul_one (show ℤ from z)

end res
end CubeCx

namespace Based

variable {ι : Type} [LinearOrder ι] {X : Cx ι} (B : Based X)

/-- Orbits of cells of the level are counted by `Cr`. -/
noncomputable def orbEquiv (t : ℤ) (k : ℕ) : Orb B.N (B.U.Sl B.acts t k) ≃ B.Cr t k := by
  let f : B.U.Sl B.acts t k → B.Cr t k := fun s =>
    ⟨(s.1.1, Multiplicative.toAdd (B.φ s.1.2)), s.2.2, ⟨_, rfl⟩, s.2.1.1, by
      have h := s.2.1.2
      have h' : (X.col s.1.1).card = k := s.2.2
      have h : t < Multiplicative.toAdd (B.φ s.1.2) + B.pot (B.lv s.1.1) +
        ((X.col s.1.1).card : ℤ) := h
      rwa [h'] at h⟩
  have hf : ∀ s s', f s = f s' ↔ orb B.N s = orb B.N s' := by
    intro s s'
    have e1 : f s = f s' ↔ s.1.1 = s'.1.1 ∧ B.φ s.1.2 = B.φ s'.1.2 := by
      refine ⟨fun h => ?_, fun h => Subtype.ext (Prod.ext h.1 (congrArg Multiplicative.toAdd h.2))⟩
      have h : (s.1.1, Multiplicative.toAdd (B.φ s.1.2)) =
        (s'.1.1, Multiplicative.toAdd (B.φ s'.1.2)) := congrArg Subtype.val h
      exact ⟨congrArg (Prod.fst : X.Cube × ℤ → _) h,
        Multiplicative.toAdd.injective (congrArg (Prod.snd : X.Cube × ℤ → _) h)⟩
    rw [e1, ← B.orbit_eq, orb_eq]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, Subtype.ext hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n, congrArg Subtype.val hn⟩
  refine Equiv.ofBijective (Quotient.lift f fun s s' h => (hf s s').mpr (Quotient.sound h)) ⟨?_, ?_⟩
  · rintro ⟨s⟩ ⟨s'⟩ h; exact (hf s s').mp h
  · rintro ⟨⟨c, m⟩, h1, ⟨a, ha⟩, h2, h3⟩
    have h1 : (X.col c).card = k := h1
    have ha : Multiplicative.toAdd (B.φ a) = m := ha
    subst ha
    exact ⟨orb B.N ⟨(c, a), ⟨h2, by
      show t < Multiplicative.toAdd (B.φ a) + B.pot (B.lv c) + ((X.col c).card : ℤ)
      rw [h1]; exact h3⟩, h1⟩, rfl⟩

end Based
end CdTwo
