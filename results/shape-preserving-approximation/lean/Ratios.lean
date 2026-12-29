import Density

/- Division in OP9 and failure of the estimate in OP7 on the closed interval. -/
noncomputable section
open Set Polynomial Metric
namespace KLPS

lemma free_closed {m : ℕ} (hm : 0 < m) :
    IsClosed (competitors m (fun _ => True)) := by
  let A : degreeLT ℝ m →ₗ[ℝ] CI := {
    toFun := fun p => restriction p
    map_add' := by
      intro p q
      ext x
      simp [restriction,val]
    map_smul' := by
      intro a p
      ext x
      simp [restriction,val] }
  have := (degreeLTEquiv ℝ m).symm.finiteDimensional
  suffices competitors m (fun _ => True) = (A.range : Set CI) by
    rw [this]
    exact A.range.closed_of_finiteDimensional
  ext u
  constructor
  · rintro ⟨p,hp,_,rfl⟩
    refine ⟨⟨p,mem_degreeLT.mpr ?_⟩,rfl⟩
    by_cases h : p = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mp hp
  rintro ⟨⟨p,hp⟩,rfl⟩
  refine ⟨p,?_,trivial,rfl⟩
  by_cases h : p = 0
  · simpa [h] using hm
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp)

lemma poly_of_jet {f : Fn} (hf : Smooth f) (r : ℕ) (p : Poly)
    (hp : EqOn (D r f) (val p) I) : ∃ P : Poly, EqOn f (val P) I := by
  induction r generalizing p with
  | zero => exact ⟨p,by simpa [D] using hp⟩
  | succ r ih =>
    obtain ⟨P,_,hP⟩ := poly_prim p 1
    apply ih (C (D r f (-1)) + P)
    intro x hx
    have hsub : Icc (-1) x ⊆ I := Icc_subset_Icc_right hx.2
    have he : J (val p) x = D r f x - D r f (-1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        ((hf.cont r).mono hsub) ?_ ((global_val p).continuous.intervalIntegrable _ _)
      intro y hy
      have hy' : y ∈ Ioo (-1 : ℝ) 1 := ⟨hy.1,hy.2.trans_le hx.2⟩
      have hm : y ∈ I := Ioo_subset_Icc_self hy'
      rw [← hp hm]
      exact (hf.step r y hm).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)
    change D r f x = (C (D r f (-1)) + P).eval x
    rw [eval_add,eval_C]
    change D r f x = D r f (-1) + val P x
    rw [hP,prim_succ,prim_zero,he]
    ring

lemma free_pos {f : Fn} (hf : Smooth f) (hnp : ∀ p : Poly, ¬ EqOn f (val p) I)
    {r n : ℕ} (hn : r < n) : 0 < free r n f := by
  let u : CI := ⟨_, continuousOn_iff_continuous_domRestrict.mp (hf.cont r)⟩
  have hu : ∀ x : ↥I, D r f x = u x := fun _ => rfl
  have hm := Nat.sub_pos_of_lt hn
  have hne : (competitors (n-r) (fun _ => True)).Nonempty :=
    ⟨_, 0, by simpa using hm, trivial,rfl⟩
  rw [free, error_distance (test := fun _ => True) hu hm trivial,
    ← infDist_pos_iff_notMem_closure hne, (free_closed hm).closure_eq]
  rintro ⟨p,_,_,he⟩
  obtain ⟨P,hP⟩ := poly_of_jet hf r p (by
    intro x hx
    rw [hu ⟨x,hx⟩,← he]
    rfl)
  exact hnp P hP

/-- Each fixed q has a single witness for all the prescribed derivative orders.
    The ratio for each order exceeds any real bound arbitrarily far out. -/
theorem problem9_ratio (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Shape q f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, q ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * con q n f / free r n f := by
  obtain ⟨f,hf,hs,h⟩ := problem9 q hq
  have np : ∀ p : Poly, ¬ EqOn f (val p) I := by
    intro p he
    obtain ⟨n,hn,hh⟩ := h q le_rfl 0 p.natDegree
    have hz : con q n f ≤ 0 := by
      have hs' : Shape q (val p) := by
        intro x hx
        rw [D, ← iteratedDerivWithin_congr he hx]
        exact hs x hx
      apply csInf_le
      · refine ⟨0,?_⟩
        rintro b ⟨P,_,_,hb⟩
        exact (abs_nonneg _).trans (hb 0 (by norm_num [I]))
      refine ⟨p,(le_max_right _ _).trans_lt hn,hs',fun x hx => ?_⟩
      simp [he hx]
    simp only [Nat.cast_zero,zero_mul] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).not_gt hh
  refine ⟨f,hf,hs,fun _ _ hn => free_pos hf np hn,?_⟩
  intro r hr c N
  obtain ⟨M,hM⟩ := exists_nat_gt c
  obtain ⟨n,hn,he⟩ := h r hr M N
  have hd := free_pos hf np ((le_max_left _ _).trans_lt hn)
  exact ⟨n,hn,hM.trans ((lt_div_iff₀ hd).mpr he)⟩

/-- Failure of the proposed uniform bound, already on the smooth subclass of C^r. -/
theorem problem7 {q r : ℕ} (hq : 0 < q) (hr : q+1 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Shape q f → ∀ n : ℕ, r < n →
      con q n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f := by
  rintro ⟨c,hc⟩
  obtain ⟨f,hf,hs,hd,hu⟩ := problem9_ratio q hq
  obtain ⟨n,hn,he⟩ := hu r (by omega) c r
  have hn' : r < n := (le_max_left _ _).trans_lt hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := mul_le_mul_of_nonneg_left (hc f (hf r) hs n hn') (pow_nonneg hn₀.le r)
  rw [← mul_assoc, ← mul_assoc, mul_comm ((n : ℝ)^r) c, mul_assoc c,
    mul_inv_cancel₀ (by positivity),mul_one] at h
  exact ((lt_div_iff₀ (hd r n hn')).mp he).not_ge h

end KLPS

#print axioms KLPS.problem9_ratio
#print axioms KLPS.problem7
