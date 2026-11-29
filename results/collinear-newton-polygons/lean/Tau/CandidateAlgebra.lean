import Tau.CandidateBase

namespace TauNewton

open AddMonoidAlgebra

variable {K : Type*} [Field K]

theorem mem_support_mul_split {h k : Laurent K} {p : Point}
    (hp : p ∈ (h * k).coeff.support) :
    ∃ q ∈ h.coeff.support, ∃ r ∈ k.coeff.support, p = q + r := by
  classical
  by_contra he
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro q hq
  have hr : -q + p ∉ k.coeff.support := by
    intro hr
    exact he ⟨q, hq, -q + p, hr, by abel⟩
  rw [Finsupp.notMem_support_iff.mp hr, mul_zero]

theorem mem_support_add_either {h k : Laurent K} {p : Point}
    (hp : p ∈ (h + k).coeff.support) : p ∈ h.coeff.support ∨ p ∈ k.coeff.support := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff_add, Finsupp.add_apply, Finsupp.notMem_support_iff.mp hn.1,
    Finsupp.notMem_support_iff.mp hn.2, add_zero]

theorem mem_support_sub_either {h k : Laurent K} {p : Point}
    (hp : p ∈ (h - k).coeff.support) : p ∈ h.coeff.support ∨ p ∈ k.coeff.support := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff_sub, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp hn.1,
    Finsupp.notMem_support_iff.mp hn.2, sub_zero]

theorem Initial.single_mul {w : Point} {h : Laurent K} {p a : Point}
    (hp : Initial w h p) {c : K} (hc : c ≠ 0) :
    Initial w (single a c * h) (a + p) := by
  refine ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩
  · rw [coeff_single_mul_apply, show -a + (a + p) = p by abel]
    exact mul_ne_zero hc (Finsupp.mem_support_iff.mp hp.mem)
  · intro q hq hne
    have hq' : -a + q ∈ h.coeff.support := Finsupp.mem_support_iff.mpr (by
      intro hz
      exact Finsupp.mem_support_iff.mp hq (by simp [coeff_single_mul_apply, hz]))
    have hne' : -a + q ≠ p := by
      intro he
      apply hne
      rw [← he]
      abel
    have hlt := hp.exposes (-a + q) hq' hne'
    rw [wt_add_point, wt_neg_point] at hlt
    rw [wt_add_point]
    omega

/-- A polynomial with constant coefficient one and strictly positive other weights. -/
structure UnitInitial (w : Point) (h : Laurent K) : Prop where
  constant : h.coeff 0 = 1
  positive : ∀ p ∈ h.coeff.support, p ≠ 0 → 0 < wt w p

theorem UnitInitial.initial {w : Point} {h : Laurent K} (hh : UnitInitial w h) :
    Initial w h 0 := by
  refine ⟨Finsupp.mem_support_iff.mpr (by rw [hh.constant]; exact one_ne_zero), ?_⟩
  simpa [Exposes, wt_zero_point] using hh.positive

theorem UnitInitial.nonneg {w : Point} {h : Laurent K} (hh : UnitInitial w h)
    {p : Point} (hp : p ∈ h.coeff.support) : 0 ≤ wt w p := by
  by_cases hz : p = 0
  · simp [hz, wt_zero_point]
  · exact (hh.positive p hp hz).le

theorem coeff_mul_unitInitial {w p : Point} {h k : Laurent K} {n : ℤ}
    (hh : UnitInitial w h) (hk : ∀ q ∈ k.coeff.support, n ≤ wt w q)
    (hp : wt w p ≤ n) : (h * k).coeff p = k.coeff p := by
  classical
  rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single_of_mem 0 hh.initial.mem]
  · simp [hh.constant]
  · intro a ha hne
    have hnot : -a + p ∉ k.coeff.support := by
      intro hq
      have hle := hk _ hq
      rw [wt_add_point, wt_neg_point] at hle
      linarith [hh.positive a ha hne]
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]

theorem unitInitial_one (w : Point) : UnitInitial w (1 : Laurent K) := by
  refine ⟨coeff_one_zero, ?_⟩
  intro p hp hn
  simp [one_def] at hp
  exact (hn hp).elim

theorem UnitInitial.mul {w : Point} {h k : Laurent K}
    (hh : UnitInitial w h) (hk : UnitInitial w k) : UnitInitial w (h * k) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_mul_unitInitial hh (fun _ hq => hk.nonneg hq) (by simp [wt_zero_point]),
      hk.constant]
  · intro p hp hn
    obtain ⟨q, hq, r, hr, rfl⟩ := mem_support_mul_split hp
    rw [wt_add_point]
    by_cases hq0 : q = 0
    · subst q
      simp only [wt_zero_point, zero_add]
      exact hk.positive r hr (by simpa using hn)
    · exact add_pos_of_pos_of_nonneg (hh.positive q hq hq0) (hk.nonneg hr)

theorem unitInitial_prod {ι : Type*} (s : Finset ι) (w : Point) (h : ι → Laurent K)
    (hh : ∀ i ∈ s, UnitInitial w (h i)) : UnitInitial w (∏ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (unitInitial_one w : UnitInitial w (1 : Laurent K))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hh i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem support_parallel_prod {ι : Type*} (s : Finset ι) (d : Point) (h : ι → Laurent K)
    (hh : ∀ i ∈ s, ∀ p ∈ (h i).coeff.support, Parallel d p) :
    ∀ p ∈ (∏ i ∈ s, h i).coeff.support, Parallel d p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    by_cases h : p = 0
    · simpa [h] using parallel_zero d
    · simp [one_def] at hp
      exact (h hp).elim
  | @insert i s hi ih =>
    intro p hp
    rw [Finset.prod_insert hi] at hp
    obtain ⟨q, hq, r, hr, rfl⟩ := mem_support_mul_split hp
    exact parallel_add (hh i (Finset.mem_insert_self i s) q hq)
      (ih (fun j hj => hh j (Finset.mem_insert_of_mem hj)) r hr)

theorem coeff_prod_sub_prod_low {ι : Type*} (s : Finset ι) (w : Point)
    (L R : ι → Laurent K) (n : ℤ)
    (hL : ∀ i ∈ s, UnitInitial w (L i)) (hR : ∀ i ∈ s, UnitInitial w (R i))
    (hbound : ∀ i ∈ s, ∀ q ∈ (L i - R i).coeff.support, n ≤ wt w q)
    {p : Point} (hp : wt w p ≤ n) :
    ((∏ i ∈ s, L i) - ∏ i ∈ s, R i).coeff p = ∑ i ∈ s, (L i - R i).coeff p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have hl := unitInitial_prod s w L fun j hj => hL j (Finset.mem_insert_of_mem hj)
    have hr := hR i (Finset.mem_insert_self i s)
    have htail (x : Point) (hx : wt w x ≤ n) :=
      ih (fun j hj => hL j (Finset.mem_insert_of_mem hj))
        (fun j hj => hR j (Finset.mem_insert_of_mem hj))
        (fun j hj => hbound j (Finset.mem_insert_of_mem hj)) hx
    have htailbound (x : Point) (hx : x ∈ ((∏ j ∈ s, L j) - ∏ j ∈ s, R j).coeff.support) :
        n ≤ wt w x := by
      by_contra! hlt
      have hcoeff (j : ι) (hj : j ∈ s) : (L j - R j).coeff x = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hpos
        exact hlt.not_ge (hbound j (Finset.mem_insert_of_mem hj) x hpos)
      exact Finsupp.mem_support_iff.mp hx ((htail x hlt.le).trans (Finset.sum_eq_zero hcoeff))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have he :
        L i * (∏ j ∈ s, L j) - R i * (∏ j ∈ s, R j) =
        (∏ j ∈ s, L j) * (L i - R i) + R i * ((∏ j ∈ s, L j) - ∏ j ∈ s, R j) := by ring
    rw [he, coeff_add, Finsupp.add_apply,
      coeff_mul_unitInitial hl (hbound i (Finset.mem_insert_self i s)) hp,
      coeff_mul_unitInitial hr htailbound hp, htail p hp]

end TauNewton
