import Hurwitz.Conf

/-! Transitivity of the Hurwitz action, in the setting of `Inv`. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

lemma tup_take_prod {G ι : Type*} [Group G] [DecidableEq ι] (p : List ι → G) (l A : List ι) (k : ℕ) :
    p A * ((tup p A l).take k).prod = p (A ++ l.take k) := by
  induction l generalizing A k with
  | nil => simp [tup]
  | cons j l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [tup, List.take_succ_cons, List.prod_cons]
      rw [← mul_assoc, mul_inv_cancel_left, ih]; simp

lemma tup_length {G ι : Type*} [Group G] [DecidableEq ι] (p : List ι → G) (l A : List ι) :
    (tup p A l).length = l.length := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp [tup, ih]

namespace Inv

/-- `x` lies between the `l`th and the `(l+1)`st root. -/
def Slot {n : ℕ} (e : Fin n → ℂ) (l : ℕ) (x : ℝ) : Prop :=
  (∀ i : Fin n, i.val < l → (e i).re < x) ∧ ∀ i : Fin n, l ≤ i.val → x < (e i).re

lemma exists_slot {n : ℕ} {e : Fin n → ℂ} (he : ∀ i j, i < j → (e i).re < (e j).re) (l : ℕ) :
    ∃ x, Slot e l x := by
  classical
  obtain ⟨x, h1, h2⟩ := Order.exists_between_finsets
    (lo := (Finset.univ.filter fun i : Fin n => i.val < l).image fun i => (e i).re)
    (hi := (Finset.univ.filter fun i : Fin n => l ≤ i.val).image fun i => (e i).re) (by
      intro y hy z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact he i j (Fin.lt_def.2 (lt_of_lt_of_le (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2)))
  exact ⟨x, fun i hi => h1 _ (Finset.mem_image_of_mem _ (by simp [hi])),
    fun i hi => h2 _ (Finset.mem_image_of_mem _ (by simp [hi]))⟩

/-- `t` is the tuple of labels of the line `a`. -/
structure IsLab (S : Inv V) (a : Fin S.n → ℂ) (t : List (V ≃ₗᵢ[ℂ] V)) : Prop where
  len : t.length = S.n
  mem : ∀ g ∈ t, g ∈ S.W
  ex : ∃ e : Fin S.n → ℂ, (∀ i j, i < j → (e i).re < (e j).re) ∧
    (∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = e i) ∧
    ∀ l ≤ S.n, ∀ x, Slot e l x → ∃ Y₀, ∀ Y, Y₀ < Y → S.Lab a Y x (t.take l).prod

lemma pr_mem {W : Subgroup (V ≃ₗᵢ[ℂ] V)} {n : ℕ} {t : Fin n → V ≃ₗᵢ[ℂ] V} (ht : ∀ i, t i ∈ W)
    (c A : List (Fin n)) : pr t c A ∈ W := by
  refine W.list_prod_mem fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ht i

/-- In a configuration, the labels of a generic line are partial products along a permutation. -/
lemma cfg_perm (K : Cfg S) {a : Fin S.n → ℂ} (ha : a ∈ K.N) {e : Fin S.n → ℂ}
    (he : ∀ i j, i < j → (e i).re < (e j).re) (hroot : ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = e i) :
    ∃ l : List (Fin S.n), l.Perm (List.finRange S.n) ∧ ∀ k ≤ S.n, ∀ x, Slot e k x →
      (∀ y y', S.Clear a (Rect x x y y')) ∧
        ∀ Y, K.Y ≤ Y → S.Lab a Y x (pr K.t (List.finRange S.n) (l.take k)) := by
  classical
  have h1 : ∀ k, ∃ i, e k = K.r a i := fun k => K.roots a ha _ ((hroot _).2 ⟨k, rfl⟩)
  choose σ hσ using h1
  have hinj : Function.Injective σ := by
    intro k k' h
    have h2 : e k = e k' := by rw [hσ, hσ, h]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have := he _ _ h3; rw [h2] at this; exact lt_irrefl _ this
    · have := he _ _ h3; rw [h2] at this; exact lt_irrefl _ this
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 hinj
  refine ⟨(List.finRange S.n).map σ, ?_, fun k hk x hx => ?_⟩
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hinj)
      (List.nodup_finRange _)).2 fun i => ?_
    obtain ⟨j, rfl⟩ := hsurj i
    simp
  have hgen : ∀ i, (K.r a i).re ≠ x := by
    intro i
    obtain ⟨j, rfl⟩ := hsurj i
    rw [← hσ]
    rcases lt_or_ge j.val k with h | h
    · exact (hx.1 j h).ne
    · exact (hx.2 j h).ne'
  have hclear : ∀ y y', S.Clear a (Rect x x y y') := fun y y' => K.clear_of ha fun i hi =>
    hgen i (le_antisymm hi.1.2 hi.1.1)
  refine ⟨hclear, fun Y hY => ?_⟩
  have h2 := K.lab_all ha _ x hgen rfl
  have h3 : (pp K.t fun i => (K.r a i).re < x) =
      pr K.t (List.finRange S.n) (((List.finRange S.n).map σ).take k) := by
    unfold pp pr
    congr 2
    refine List.filter_congr fun i _ => ?_
    obtain ⟨j, rfl⟩ := hsurj i
    rw [decide_eq_decide]
    change (K.r a (σ j)).re < x ↔ _
    rw [← hσ]
    have h4 : σ j ∈ ((List.finRange S.n).map σ).take k ↔ j.val < k := by
      rw [← List.map_take, List.mem_map_of_injective hinj, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨i, hi, h5⟩
        rw [List.getElem_finRange] at h5
        have := congrArg Fin.val h5
        simp at this
        omega
      · intro h5
        exact ⟨j.val, by simp [h5], by simp⟩
    rw [h4]
    constructor
    · intro h5
      by_contra h6
      exact lt_asymm h5 (hx.2 j (not_lt.1 h6))
    · exact hx.1 j
  rw [h3] at h2
  exact Lab.up K.valid (K.hN a ha) K.hY hY (hclear _ _) (pr_mem K.t_mem _ _) h2

lemma pr_nil {n : ℕ} (t : Fin n → V ≃ₗᵢ[ℂ] V) (c : List (Fin n)) : pr t c [] = 1 := by simp [pr]

/-- Labels of lines near `a₀` are Hurwitz equivalent to the tuple of the configuration. -/
theorem lab_equiv (K : Cfg S) {a : Fin S.n → ℂ} (ha : a ∈ K.N) {t : List (V ≃ₗᵢ[ℂ] V)}
    (ht : S.IsLab a t) : HurwitzEquiv t ((List.finRange S.n).map K.t) := by
  obtain ⟨e, he, hroot, hlab⟩ := ht.ex
  obtain ⟨l, hl, h⟩ := cfg_perm K ha he hroot
  have hlen : l.length = S.n := by rw [hl.length_eq]; simp
  have key : t = tup (pr K.t (List.finRange S.n)) [] l := by
    refine eq_tup l [] t (by rw [ht.len, hlen]) fun k hk => ?_
    rw [pr_nil, one_mul, List.nil_append]
    rw [hlen] at hk
    obtain ⟨x, hx⟩ := exists_slot he k
    obtain ⟨hc, h1⟩ := h k hk x hx
    obtain ⟨Y₀, h2⟩ := hlab k hk x hx
    have hY : K.Y ≤ max K.Y Y₀ + 1 := by linarith [le_max_left K.Y Y₀]
    have hY' : Y₀ < max K.Y Y₀ + 1 := by linarith [le_max_right K.Y Y₀]
    exact Lab.unique K.valid (K.hN a ha) (K.hY.trans_le hY) (hc _ _)
      (S.W.list_prod_mem fun g hg => ht.mem g (List.mem_of_mem_take hg)) (pr_mem K.t_mem _ _)
      (h2 _ hY') (h1 _ hY)
  rw [key]
  exact bubble K.t _ l (List.nodup_finRange _) hl

/-- Generic lines have labels. -/
theorem exists_isLab {a : Fin S.n → ℂ} (ha : a ∈ S.U) {e : Fin S.n → ℂ}
    (he : ∀ i j, i < j → (e i).re < (e j).re) (hroot : ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = e i) :
    ∃ t, S.IsLab a t := by
  obtain ⟨K, hK, hN⟩ := S.exists_cfg ha
  obtain ⟨l, hl, h⟩ := cfg_perm K (mem_of_mem_nhds hN) he hroot
  have hp : ∀ k, ((tup (pr K.t (List.finRange S.n)) [] l).take k).prod =
      pr K.t (List.finRange S.n) (l.take k) := by
    intro k
    have := tup_take_prod (pr K.t (List.finRange S.n)) l [] k
    rwa [pr_nil, one_mul, List.nil_append] at this
  refine ⟨tup (pr K.t (List.finRange S.n)) [] l, ?_, ?_, e, he, hroot, fun k hk x hx => ?_⟩
  · rw [tup_length, hl.length_eq]; simp
  · have : ∀ (l A : List (Fin S.n)), ∀ g ∈ tup (pr K.t (List.finRange S.n)) A l, g ∈ S.W := by
      intro l
      induction l with
      | nil => intro A g hg; simp [tup] at hg
      | cons j l ih =>
        intro A g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact S.W.mul_mem (S.W.inv_mem (pr_mem K.t_mem _ _)) (pr_mem K.t_mem _ _)
        · exact ih _ g hg
    exact this l []
  · exact ⟨K.Y, fun Y hY => by rw [hp]; exact (h k hk x hx).2 Y hY.le⟩

/-- `s` represents the labels of the lines near `a₀`. -/
def Near (S : Inv V) (a₀ : Fin S.n → ℂ) (s : List (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ O ∈ 𝓝 a₀, ∀ a ∈ O, ∀ t, S.IsLab a t → HurwitzEquiv t s

lemma exists_near {a₀ : Fin S.n → ℂ} (ha : a₀ ∈ S.U) : ∃ s, S.Near a₀ s := by
  obtain ⟨K, -, hN⟩ := S.exists_cfg ha
  exact ⟨_, K.N, hN, fun a ha t ht => lab_equiv K ha ht⟩

/-- Any two lines in `U` have the same class of labels. -/
theorem near_equiv {a a' : Fin S.n → ℂ} (ha : a ∈ S.U) (ha' : a' ∈ S.U)
    {s s' : List (V ≃ₗᵢ[ℂ] V)} (hs : S.Near a s) (hs' : S.Near a' s') : HurwitzEquiv s s' := by
  have key : ∀ a₀ ∈ S.U, ∀ᶠ a₁ in 𝓝 a₀, a₁ ∈ S.U →
      ∀ s₀ s₁, S.Near a₀ s₀ → S.Near a₁ s₁ → HurwitzEquiv s₀ s₁ := by
    intro a₀ ha₀
    obtain ⟨s, O, hO, hOs⟩ := exists_near ha₀
    have hrep : ∀ a₁ ∈ S.U, O ∈ 𝓝 a₁ → ∀ s₁, S.Near a₁ s₁ → HurwitzEquiv s s₁ := by
      rintro a₁ ha₁ hO₁ s₁ ⟨O', hO', h'⟩
      obtain ⟨a, ⟨h1, h2⟩, q, hq, hroot, haU⟩ := S.exists_generic ha₁ (Filter.inter_mem hO₁ hO')
      obtain ⟨t, ht⟩ := exists_isLab haU hq hroot
      exact (hOs a h1 t ht).symm.trans (h' a h2 t ht)
    filter_upwards [eventually_mem_nhds_iff.2 hO] with a₁ h1 ha₁ s₀ s₁ h2 h3
    exact (hrep a₀ ha₀ hO s₀ h2).symm.trans (hrep a₁ ha₁ h1 s₁ h3)
  have := S.preconn_U.induction₂' (fun x y => ∀ s₀ s₁, S.Near x s₀ → S.Near y s₁ →
    HurwitzEquiv s₀ s₁) (fun x hx => ?_) (fun x y z _ hy _ h1 h2 s₀ s₁ h3 h4 => ?_) ha ha'
  · exact this s s' hs hs'
  · filter_upwards [(key x hx).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2
    exact ⟨h1 h2, fun s₀ s₁ h3 h4 => (h1 h2 s₁ s₀ h4 h3).symm⟩
  · obtain ⟨s₂, h5⟩ := exists_near hy
    exact (h1 _ _ h3 h5).trans (h2 _ _ h5 h4)

/-- The line of a factorization has the factorization as its labels. -/
theorem fact_isLab {Q : Partial V} (hQ : S.Fact Q) {t : List (V ≃ₗᵢ[ℂ] V)} (hlen : t.length = S.n)
    (ht : ∀ g ∈ t, g ∈ S.W) (hG : ∀ l, Q.G l = (t.take l).prod) : ∃ a ∈ S.U, S.IsLab a t ∧
      ∀ i : Fin S.n, ¬ S.Reg (S.pt a ((i.val : ℕ) : ℂ)) := by
  obtain ⟨a, F, hc, hf, hlim⟩ := realize hQ
  have hinj : Function.Injective fun i : Fin S.n => ((i.val : ℕ) : ℂ) := by
    intro i j h
    have h' : ((i.val : ℕ) : ℂ) = ((j.val : ℕ) : ℂ) := h
    exact Fin.ext (by exact_mod_cast h')
  have hroots : ∀ i : Fin S.n, ¬ S.Reg (S.pt a ((i.val : ℕ) : ℂ)) := fun i =>
    realize_roots hQ hc hf (by rw [hQ.hn]; exact i.2)
  obtain ⟨hU, hall⟩ := S.mem_U_of_roots hinj hroots
  have hP : ∀ z : ℂ, (∀ p ∈ Q.jd.P, z ≠ (p : ℂ)) → S.Reg (S.pt a z) := by
    intro z hz
    by_contra hcon
    obtain ⟨i, hi⟩ := hall z hcon
    exact hz (i.val : ℝ) (Partial.mem_P.2 ⟨i.val, by rw [hQ.hn]; exact i.2, rfl⟩) (by rw [hi]; simp)
  obtain ⟨Y₀, -, hY₀⟩ := realize_label hQ hc hf hlim hP
  refine ⟨a, hU, ⟨hlen, ht, fun i => ((i.val : ℕ) : ℂ), ?_, ?_, fun l hl x hx => ⟨Y₀, fun Y hY => ?_⟩⟩,
    hroots⟩
  · intro i j hij
    simp only [natCast_re]; exact_mod_cast hij
  · exact fun z => ⟨hall z, by rintro ⟨i, rfl⟩; exact hroots i⟩
  · have hx1 : ∀ i : ℕ, i < l → (i : ℝ) < x := fun i hi => by
      have := hx.1 ⟨i, by omega⟩ hi; simpa using this
    have hx2 : ∀ i : ℕ, l ≤ i → i < S.n → x < i := fun i hi hi' => by
      have := hx.2 ⟨i, hi'⟩ hi; simpa using this
    have hxP : x ∉ Q.jd.P := by
      intro h
      obtain ⟨k, hk, rfl⟩ := Partial.mem_P.1 h
      rcases lt_or_ge k l with h1 | h1
      · exact lt_irrefl _ (hx1 k h1)
      · exact lt_irrefl _ (hx2 k h1 (by rw [← hQ.hn]; exact hk))
    have hJ : Q.jd.J x = (t.take l).prod := by
      rw [← hG, Partial.J_eq]
      have h1 : l ≤ ⌈x⌉₊ := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · omega
        · have := Nat.lt_ceil.2 (hx1 (l - 1) (by omega)); omega
      rcases hl.lt_or_eq with h2 | h2
      · have h3 : ⌈x⌉₊ ≤ l := Nat.ceil_le.2 (hx2 l le_rfl h2).le
        rw [le_antisymm h3 h1]
      · rw [Q.const _ (by rw [hQ.hn]; omega), h2, hQ.hn]
    rw [← hJ]; exact hY₀ Y hY x hxP

/-- `c` has no nonzero fixed vector. -/
lemma c_fixed {x : V} (hx : S.c x = x) : x = 0 := by
  set ζ := exp (2 * Real.pi * I / S.h) with hζ
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  set A := fderiv ℂ S.f S.v with hA
  have hd : ∀ y, HasFDerivAt S.f (fderiv ℂ S.f y) y := fun y =>
    (S.smooth.differentiable (by simp) y).hasFDerivAt
  refine (S.bij S.v S.reg).1 ?_
  rw [map_zero]
  funext i
  -- `f (c y) = f y`
  have h1 : fderiv ℂ S.f (ζ • S.v) (S.c x) = A x := by
    have e1 : HasFDerivAt (fun y => S.f (S.c y))
        ((fderiv ℂ S.f (S.c S.v)).comp S.c.toContinuousLinearEquiv.toContinuousLinearMap) S.v :=
      (hd _).comp S.v S.c.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have e2 : (fun y => S.f (S.c y)) = S.f := funext fun y => S.inv _ S.hc y
    rw [e2] at e1
    have e3 := (hd S.v).unique e1
    rw [S.hcv] at e3
    rw [hA, e3]; rfl
  -- homogeneity
  have h2 : ζ * fderiv ℂ S.f (ζ • S.v) x i = ζ ^ S.d i * A x i := by
    have e1 : HasFDerivAt (fun y => S.f (ζ • y))
        ((fderiv ℂ S.f (ζ • S.v)).comp (ζ • ContinuousLinearMap.id ℂ V)) S.v :=
      (hd _).comp S.v ((hasFDerivAt_id S.v).const_smul ζ)
    have e2 := hasFDerivAt_pi'.1 e1 i
    have e3 : HasFDerivAt (fun y => S.f (ζ • y) i)
        (ζ ^ S.d i • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).comp A) S.v := by
      have e4 := (hasFDerivAt_pi'.1 (hd S.v) i).const_mul (ζ ^ S.d i)
      have e5 : (fun y => S.f (ζ • y) i) = fun y => ζ ^ S.d i * S.f y i :=
        funext fun y => S.hom ζ y i
      rw [e5]; exact e4
    have e6 := congrArg (fun L : V →L[ℂ] ℂ => L x) (e2.unique e3)
    simpa using e6
  rw [hx] at h1
  rw [h1] at h2
  have h3 : ζ ^ S.d i = ζ * ζ ^ (S.d i - 1) := by
    rw [← pow_succ']; congr 1; have := S.two_le i; omega
  rw [h3, mul_assoc] at h2
  have h4 := mul_left_cancel₀ hζ0 h2
  have h5 : ζ ^ (S.d i - 1) ≠ 1 := S.pow_zeta_ne (by have := S.two_le i; omega) (by
    have := S.d_le i; have := S.two_le i; omega)
  have h6 : (ζ ^ (S.d i - 1) - 1) * A x i = 0 := by rw [sub_mul, ← h4]; ring
  exact (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 h5)

/-- Every factorization is the list of labels of a line with roots `0, …, n - 1`. -/
theorem fact_line {u : List (V ≃ₗᵢ[ℂ] V)} (hlen : u.length = S.n) (hg : ∀ g ∈ u, g ∈ S.W ∧ g ≠ 1 ∧
      ∃ e : V, ∀ x, g x - x ∈ Submodule.span ℂ {e}) (hprod : u.prod = S.c) :
    ∃ a ∈ S.U, S.IsLab a u ∧ ∀ i : Fin S.n, ¬ S.Reg (S.pt a ((i.val : ℕ) : ℂ)) := by
  -- a gap for `c`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x, ‖x‖ ≤ κ * ‖S.c x - x‖ := by
    let T : V →ₗ[ℂ] V := S.c.toLinearEquiv.toLinearMap - LinearMap.id
    have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
      c_fixed (S := S) (sub_eq_zero.1 hx)
    obtain ⟨κ, -, h1⟩ := T.exists_antilipschitzWith hT
    refine ⟨κ, κ.2, fun x => ?_⟩
    have := h1.le_mul_dist x 0
    simpa [T] using this
  let Q : Partial V :=
    { n := S.n, G := fun l => (u.take l).prod, zero := by simp,
      const := fun l hl => by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      K := κ, hK := hκ.1,
      gap := fun x => by rw [List.take_of_length_le (by omega), hprod]; exact hκ.2 x }
  have hstep : ∀ l < S.n, ∃ g ∈ u, (u.take (l + 1)).prod = (u.take l).prod * g := by
    intro l hl
    refine ⟨u[l]'(by omega), List.getElem_mem _, ?_⟩
    rw [List.prod_take_succ]
  refine fact_isLab (Q := Q) ?_ hlen (fun g hgu => (hg g hgu).1) fun l => rfl
  refine ⟨rfl, fun l => S.W.list_prod_mem fun g hgu => (hg g (List.mem_of_mem_take hgu)).1, ?_,
    fun l hl heq => ?_, fun l hl => ?_⟩
  · change (u.take S.n).prod = S.c
    rw [List.take_of_length_le (by omega), hprod]
  · obtain ⟨g, hgu, hs⟩ := hstep l hl
    change (u.take l).prod = (u.take (l + 1)).prod at heq
    rw [hs, left_eq_mul] at heq
    exact (hg g hgu).2.1 heq
  · obtain ⟨g, hgu, hs⟩ := hstep l hl
    obtain ⟨e, he⟩ := (hg g hgu).2.2
    refine ⟨(u.take l).prod e, fun x => ?_⟩
    change (u.take (l + 1)).prod x - (u.take l).prod x ∈ _
    rw [hs]
    change (u.take l).prod (g x) - (u.take l).prod x ∈ _
    rw [← map_sub]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (he x)
    rw [← hr, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Transitivity**, for the unitary group with its invariants. -/
theorem transitive {t t' : List (V ≃ₗᵢ[ℂ] V)}
    (h : ∀ u ∈ ({t, t'} : Set (List (V ≃ₗᵢ[ℂ] V))), u.length = S.n ∧ (∀ g ∈ u, g ∈ S.W ∧ g ≠ 1 ∧
      ∃ e : V, ∀ x, g x - x ∈ Submodule.span ℂ {e}) ∧ u.prod = S.c) : HurwitzEquiv t t' := by
  have hfact : ∀ u ∈ ({t, t'} : Set (List (V ≃ₗᵢ[ℂ] V))), ∃ a ∈ S.U, S.IsLab a u := by
    intro u hu
    obtain ⟨hlen, hg, hprod⟩ := h u hu
    obtain ⟨a, ha, hl, -⟩ := fact_line hlen hg hprod
    exact ⟨a, ha, hl⟩
  obtain ⟨a, ha, hl⟩ := hfact t (by simp)
  obtain ⟨a', ha', hl'⟩ := hfact t' (by simp)
  obtain ⟨s, hs⟩ := exists_near ha
  obtain ⟨s', hs'⟩ := exists_near ha'
  have h1 : HurwitzEquiv t s := by
    obtain ⟨O, hO, h⟩ := hs; exact h a (mem_of_mem_nhds hO) t hl
  have h2 : HurwitzEquiv t' s' := by
    obtain ⟨O, hO, h⟩ := hs'; exact h a' (mem_of_mem_nhds hO) t' hl'
  exact (h1.trans (near_equiv ha ha' hs hs')).trans h2.symm

end Inv

end CaseFree
