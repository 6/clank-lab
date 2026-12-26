import Hurwitz.Refl

/-! A line with no roots on its right has the Coxeter element as its label. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- `S.near` for the principal logarithm. -/
noncomputable def nearp (a : Fin S.n → ℂ) (z : ℂ) : Fin S.n → ℂ := fun i =>
  S.b i + exp (-(1 / S.h : ℂ) * log z) ^ S.d i * a i

/-- The asymptotic lift for the principal logarithm. -/
noncomputable def Lamp (a : Fin S.n → ℂ) (z : ℂ) : V :=
  exp ((1 / S.h : ℂ) * log z) • S.loc.symm (S.nearp a z)

lemma exp_b (w : ℂ) (i : Fin S.n) : exp ((1 / S.h : ℂ) * w) ^ S.d i * S.b i = exp w * S.b i := by
  have hh : (S.h : ℂ) ≠ 0 := by exact_mod_cast S.hpos.ne'
  by_cases hd : S.d i = S.h
  · rw [hd, ← exp_nat_mul]; congr 2; field_simp
  · rw [S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]; simp

lemma f_Lamp {a : Fin S.n → ℂ} {z : ℂ} (hz : z ≠ 0) (h : S.nearp a z ∈ S.loc.target) :
    S.f (S.Lamp a z) = S.pt a z := by
  funext i
  have h1 : S.f (S.loc.symm (S.nearp a z)) = S.nearp a z := by
    rw [← S.loc_coe]; exact S.loc.right_inv h
  rw [Lamp, S.hom, h1]
  simp only [nearp, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, exp_b, exp_log hz, ← mul_assoc, ← mul_pow, ← exp_add]
  rw [show (1 / S.h : ℂ) * log z + -(1 / S.h : ℂ) * log z = 0 by ring, exp_zero, one_pow, one_mul,
    add_comm]

lemma zeta_b (i : Fin S.n) : exp (2 * Real.pi * I / S.h) ^ S.d i * S.b i = S.b i := by
  have := S.exp_b (2 * Real.pi * I) i
  rw [exp_two_pi_mul_I, one_mul] at this
  rwa [show (1 / S.h : ℂ) * (2 * Real.pi * I) = 2 * Real.pi * I / S.h by ring] at this

/-- Comparison of the two lifts on the two sides of the positive axis. -/
lemma Lam_Lamp (a : Fin S.n → ℂ) : ∃ K, 0 < K ∧ ∀ z : ℂ, K < ‖z‖ →
    S.nearp a z ∈ S.loc.target ∧ (0 < z.re → 0 < z.im → S.Lam (a, z) = S.Lamp a z) ∧
      (0 < z.re → z.im < 0 → S.Lam (a, z) = S.c (S.Lamp a z)) := by
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hs : (0 : ℝ) < 1 / S.h := by positivity
  set ζ := exp (2 * Real.pi * I / S.h) with hζ
  -- a neighbourhood of `b` moved into the domain of the local homeomorphism
  have h1 : ContinuousAt (fun p => S.c.symm (ζ • S.loc.symm p)) S.b :=
    S.c.symm.continuous.continuousAt.comp
      ((S.loc.continuousAt_symm S.b_mem).const_smul ζ)
  have h2 : S.c.symm (ζ • S.loc.symm S.b) = S.v := by
    rw [S.loc_symm_b, ← S.hcv, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (S.loc.open_target.mem_nhds S.b_mem)
    (h1.preimage_mem_nhds (S.loc.open_source.mem_nhds (by rw [h2]; exact S.loc_mem))))
  have hlim : Tendsto (fun t : ℝ => t ^ (-(1 / S.h : ℝ)) * (‖a‖ + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hs).mul_const (‖a‖ + 1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨max T 1, by positivity, fun z hz => ?_⟩
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hsz : ‖z‖ ^ (-(1 / S.h : ℝ)) * (‖a‖ + 1) < ε := hT ‖z‖ ((le_max_left _ _).trans hz.le)
  have h3 : ‖z‖ ^ (-(1 / S.h : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith)
  -- any point with coordinates of this size is close to `b`
  have hnear : ∀ r : ℂ, ‖r‖ = ‖z‖ ^ (-(1 / S.h : ℝ)) →
      (fun i => S.b i + r ^ S.d i * a i) ∈ ball S.b ε := by
    intro r hr
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) hsz
    have h4 : ((fun i => S.b i + r ^ S.d i * a i) - S.b) i = r ^ S.d i * a i := by simp
    rw [h4, norm_mul, norm_pow, hr]
    have h5 : (‖z‖ ^ (-(1 / S.h : ℝ))) ^ S.d i ≤ ‖z‖ ^ (-(1 / S.h : ℝ)) :=
      pow_le_of_le_one (by positivity) h3 (by have := S.two_le i; omega)
    have h6 : ‖a i‖ ≤ ‖a‖ + 1 := (norm_le_pi_norm a i).trans (by linarith)
    gcongr
  have hnp : S.nearp a z ∈ ball S.b ε := by
    refine hnear (exp (-(1 / S.h : ℂ) * log z)) ?_
    rw [norm_exp, Real.rpow_def_of_pos (by linarith)]
    congr 1
    have : (-(1 / S.h : ℂ) * log z) = ((-(1 / S.h : ℝ) : ℝ) : ℂ) * log z := by push_cast; ring
    rw [this, re_ofReal_mul, log_re]; ring
  have hn : S.near (a, z) ∈ ball S.b ε := hnear _ (norm_powb _ hz0)
  refine ⟨(hball hnp).1, fun hr hi => ?_, fun hr hi => ?_⟩
  · have e1 : ∀ s : ℂ, powb s z = exp (s * log z) := fun s => by rw [powb, logb_up hr hi.le]
    have e2 : S.near (a, z) = S.nearp a z := by
      funext i; simp only [near, nearp, e1]; push_cast; rfl
    rw [Lam, Lamp, e2]; simp only [e1]; push_cast; rfl
  · have e1 : ∀ s : ℂ, powb s z = exp (s * log z) * exp (s * (2 * Real.pi * I)) := fun s => by
      rw [powb, logb_down hr hi, mul_add, exp_add]
    -- the two local lifts have the same image
    have e3 : S.f (S.c.symm (ζ • S.loc.symm (S.near (a, z)))) = S.nearp a z := by
      have hci : S.c⁻¹ ∈ S.W := S.W.inv_mem S.hc
      have h4 : S.f (S.c.symm (ζ • S.loc.symm (S.near (a, z)))) =
          S.f (ζ • S.loc.symm (S.near (a, z))) := S.inv _ hci _
      have h5 : S.f (S.loc.symm (S.near (a, z))) = S.near (a, z) := by
        rw [← S.loc_coe]; exact S.loc.right_inv (hball hn).1
      rw [h4]
      funext i
      rw [S.hom, h5]
      simp only [near, nearp]
      rw [mul_add, S.zeta_b, ← mul_assoc, ← mul_pow, e1]
      congr 3
      rw [hζ, mul_comm, mul_assoc, ← exp_add]
      push_cast
      rw [show -(1 / S.h : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I / S.h = 0 by ring, exp_zero, mul_one]
    have e4 : S.c.symm (ζ • S.loc.symm (S.near (a, z))) = S.loc.symm (S.nearp a z) := by
      have h6 := S.loc.left_inv (show S.c.symm (ζ • S.loc.symm (S.near (a, z))) ∈ S.loc.source from
        (hball hn).2)
      rw [S.loc_coe, e3] at h6; exact h6.symm
    have e5 : ζ • S.loc.symm (S.near (a, z)) = S.c (S.loc.symm (S.nearp a z)) := by
      rw [← e4, LinearIsometryEquiv.apply_symm_apply]
    rw [Lam, Lamp, map_smul, ← e5, smul_smul]
    simp only [e1]
    push_cast
    rw [show (1 / S.h : ℂ) * (2 * Real.pi * I) = 2 * Real.pi * I / S.h by ring]

variable {S}

/-- **The label far to the right is `c`.** -/
theorem lab_right (a : Fin S.n → ℂ) : ∃ K, ∀ x : ℝ, K < x → ∀ Y, 0 < Y → S.Lab a Y x S.c := by
  obtain ⟨R, hv⟩ : ∃ R, S.Valid ‖a‖ R := S.exists_radius _
  obtain ⟨K, hK, h⟩ := S.Lam_Lamp a
  refine ⟨max K R, fun x hx Y hY => ?_⟩
  have hR := hv.1
  have hx0 : 0 < x := hK.trans ((le_max_left _ _).trans_lt hx)
  have hge : ∀ z ∈ {z : ℂ | z.re = x}, max K R < ‖z‖ := fun z hz =>
    hx.trans_le (by rw [← show z.re = x from hz]; exact (le_abs_self _).trans (abs_re_le_norm z))
  have hcv : Convex ℝ {w : ℂ | w.re = x} := convex_hyperplane (f := Complex.re)
    (IsLinearMap.mk (fun _ _ => by simp) fun _ _ => by simp) x
  have hcont : Continuous fun w : ℂ => S.pt a w := by unfold pt; fun_prop
  have hlog : ∀ z ∈ {z : ℂ | z.re = x}, ContinuousAt log z := fun z hz =>
    continuousAt_clog (mem_slitPlane_iff.2 (Or.inl (by rw [show z.re = x from hz]; exact hx0)))
  have key := S.tr_lift hcv (φ := fun w : ℂ => S.pt a w) (e := S.Lamp a)
    (fun u w s t h1 h2 hst => by
      have := pt_affine (S := S) (a, u) (a, w) s t h1 h2 hst
      simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hst, one_smul] at this
      exact this) hcont.continuousOn
    (fun z hz => hv.reg le_rfl ((le_max_right _ _).trans_lt (hge z hz)))
    (fun z hz => by
      have hl := hlog z hz
      refine ContinuousAt.continuousWithinAt (ContinuousAt.smul ?_ ?_)
      · exact (continuousAt_const.mul hl).cexp
      · refine ContinuousAt.comp (g := S.loc.symm)
          (S.loc.continuousAt_symm (h z ((le_max_left _ _).trans_lt (hge z hz))).1) ?_
        exact continuousAt_pi.2 fun i => continuousAt_const.add
          ((((continuousAt_const.mul hl).cexp).pow _).mul continuousAt_const))
    (fun z hz => S.f_Lamp (norm_pos_iff.1 (hR.trans ((le_max_right _ _).trans_lt (hge z hz))))
      (h z ((le_max_left _ _).trans_lt (hge z hz))).1)
    (u := P x Y) (v := P x (-Y)) rfl rfl
  have h1 := (h (P x Y) ((le_max_left _ _).trans_lt (hge _ rfl))).2.1 hx0 hY
  have h2 := (h (P x (-Y)) ((le_max_left _ _).trans_lt (hge _ rfl))).2.2 hx0
    (by change -Y < 0; linarith)
  rw [lab_iff, E, h1, key, h2]

/-- The labels of a line multiply to the Coxeter element. -/
theorem IsLab.prod_eq {a : Fin S.n → ℂ} {t : List (V ≃ₗᵢ[ℂ] V)} (ht : S.IsLab a t) :
    t.prod = S.c := by
  obtain ⟨R, hv⟩ : ∃ R, S.Valid ‖a‖ R := S.exists_radius _
  obtain ⟨K, hK⟩ := lab_right (S := S) a
  obtain ⟨e, he, hr, hl⟩ := ht.ex
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => (e i).re).bddAbove
  set x := max K B + 1 with hx
  have hxe : ∀ i, (e i).re < x := fun i => by
    have := hB ⟨i, rfl⟩; have := le_max_right K B; simp only at *; linarith
  obtain ⟨Y₀, h1⟩ := hl S.n le_rfl x ⟨fun i _ => hxe i, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  have hR := hv.1
  set Y := max Y₀ R + 1 with hY
  have hYR : R < Y := by linarith [le_max_right Y₀ R]
  have h2 := h1 Y (by linarith [le_max_left Y₀ R])
  rw [List.take_of_length_le ht.len.le] at h2
  refine Lab.unique hv le_rfl hYR (fun z hz => ?_) (S.W.list_prod_mem ht.mem) S.hc h2
    (hK x (by linarith [le_max_left K B]) Y (hR.trans hYR))
  by_contra hcon
  obtain ⟨i, rfl⟩ := (hr z).1 hcon
  linarith [hxe i, hz.1.1]

/-- Two increasing lists of the same roots are equal. -/
lemma sorted_eq {n : ℕ} {e e' : Fin n → ℂ} (he : ∀ i j, i < j → (e i).re < (e j).re)
    (he' : ∀ i j, i < j → (e' i).re < (e' j).re) (h : ∀ z, (∃ i, z = e i) ↔ ∃ i, z = e' i) :
    e = e' := by
  have m : StrictMono fun i => (e i).re := fun i j hij => he i j hij
  have m' : StrictMono fun i => (e' i).re := fun i j hij => he' i j hij
  have h1 : (fun i => (e i).re) = fun i => (e' i).re := by
    refine (m.range_inj m').1 (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (h (e i)).1 ⟨i, rfl⟩
      exact ⟨j, by simp only [hj]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (h (e' i)).2 ⟨i, rfl⟩
      exact ⟨j, by simp only [hj]⟩
  funext i
  obtain ⟨j, hj⟩ := (h (e i)).1 ⟨i, rfl⟩
  have h2 : (e' j).re = (e' i).re := by rw [← hj]; exact congrFun h1 i
  rw [hj, m'.injective h2]

/-- Every other vertical line lies between two consecutive roots. -/
lemma exists_slot_of {n : ℕ} {e : Fin n → ℂ} (he : ∀ i j, i < j → (e i).re < (e j).re) {x : ℝ}
    (hx : ∀ i, (e i).re ≠ x) : ∃ l ≤ n, Slot e l x := by
  classical
  have h : ∃ l, ∀ i : Fin n, l ≤ i.val → x < (e i).re := ⟨n, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  refine ⟨Nat.find h, Nat.find_min' h fun i hi => absurd i.2 (not_lt.2 hi), ?_, Nat.find_spec h⟩
  intro i hi
  have h1 := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  push Not at h1
  obtain ⟨j, hj, hj'⟩ := h1
  have h2 : j.val < Nat.find h := by
    by_contra hcon
    exact absurd (Nat.find_spec h j (not_lt.1 hcon)) (not_lt.2 hj')
  have h3 : (e j).re < x := lt_of_le_of_ne hj' (hx j)
  rcases (show i ≤ j by exact Fin.le_def.2 (by omega)).eq_or_lt with h4 | h4
  · rw [h4]; exact h3
  · exact (he i j h4).trans h3

/-- The entries are determined by the partial products. -/
lemma list_eq {G : Type*} [Group G] {t t' : List G} (hlen : t.length = t'.length)
    (h : ∀ l ≤ t.length, (t.take l).prod = (t'.take l).prod) : t = t' := by
  refine List.ext_getElem hlen fun l h1 h2 => ?_
  have h3 := h (l + 1) h1
  rw [List.prod_take_succ _ _ h1, List.prod_take_succ _ _ h2, h l h1.le] at h3
  exact mul_left_cancel h3

lemma IsLab.take_mem {a : Fin S.n → ℂ} {t : List (V ≃ₗᵢ[ℂ] V)} (ht : S.IsLab a t) (l : ℕ) :
    (t.take l).prod ∈ S.W :=
  S.W.list_prod_mem fun g hg => ht.mem g (List.mem_of_mem_take hg)

/-- Labels of a line are unique. -/
theorem IsLab.unique {a : Fin S.n → ℂ} {t t' : List (V ≃ₗᵢ[ℂ] V)} (ht : S.IsLab a t)
    (ht' : S.IsLab a t') : t = t' := by
  obtain ⟨R, hv⟩ : ∃ R, S.Valid ‖a‖ R := S.exists_radius _
  obtain ⟨e, he, hr, hl⟩ := ht.ex
  obtain ⟨e', he', hr', hl'⟩ := ht'.ex
  obtain rfl := sorted_eq he he' fun z => (hr z).symm.trans (hr' z)
  refine list_eq (ht.len.trans ht'.len.symm) fun l hl0 => ?_
  rw [ht.len] at hl0
  obtain ⟨x, hx⟩ := exists_slot he l
  obtain ⟨Y₀, h1⟩ := hl l hl0 x hx
  obtain ⟨Y₁, h2⟩ := hl' l hl0 x hx
  set Y := max (max Y₀ Y₁) R + 1 with hY
  have k1 := le_max_left (max Y₀ Y₁) R
  have k2 := le_max_right (max Y₀ Y₁) R
  have k3 := le_max_left Y₀ Y₁
  have k4 := le_max_right Y₀ Y₁
  refine Lab.unique hv le_rfl (by linarith : R < Y) (fun z hz => ?_) (ht.take_mem l) (ht'.take_mem l)
    (h1 Y (by linarith)) (h2 Y (by linarith))
  by_contra hcon
  obtain ⟨i, rfl⟩ := (hr z).1 hcon
  rcases lt_or_ge i.val l with h | h
  · linarith [hx.1 i h, hz.1.1]
  · linarith [hx.2 i h, hz.1.2]

/-- **Lines with the same roots and the same labels are equal.** -/
theorem IsLab.inj {a a' : Fin S.n → ℂ} {t : List (V ≃ₗᵢ[ℂ] V)} (ht : S.IsLab a t)
    (ht' : S.IsLab a' t) (h : ∀ z, S.Reg (S.pt a z) ↔ S.Reg (S.pt a' z)) : a = a' := by
  obtain ⟨e, he, hr, hl⟩ := ht.ex
  obtain ⟨e', he', hr', hl'⟩ := ht'.ex
  obtain rfl := sorted_eq he he' fun z => (hr z).symm.trans ((not_congr (h z)).trans (hr' z))
  refine uniq (e := e) (StrictMono.injective fun i j hij => he i j hij) hr hr' fun x hx => ?_
  obtain ⟨l, hl0, hs⟩ := exists_slot_of he hx
  obtain ⟨Y₀, h1⟩ := hl l hl0 x hs
  obtain ⟨Y₁, h2⟩ := hl' l hl0 x hs
  exact ⟨_, ht.take_mem l, max Y₀ Y₁, fun Y hY =>
    ⟨h1 Y ((le_max_left _ _).trans_lt hY), h2 Y ((le_max_right _ _).trans_lt hY)⟩⟩

end Inv

end CaseFree
