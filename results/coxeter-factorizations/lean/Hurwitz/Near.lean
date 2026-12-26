import Hurwitz.Right

/-! Near a line whose roots have different real parts, a line is determined by its roots. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

namespace Inv

lemma q_sep (K : Cfg S) {i j : Fin S.n} (h : ‖K.q i - K.q j‖ < 8 * K.δ) : i = j := by
  by_contra hij
  have h1 := (abs_re_le_norm _).trans_lt h
  have h2 := (abs_im_le_norm _).trans_lt h
  rw [sub_re, abs_lt] at h1
  rw [sub_im, abs_lt] at h2
  rcases K.sep' hij with h3 | h3 | ⟨-, h3 | h3⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem pol_inj {a₀ : Fin S.n → ℂ} {e : Fin S.n → ℂ} (he : Function.Injective fun i => (e i).re)
    (hr : ∀ i, ¬ S.Reg (S.pt a₀ (e i))) :
    ∃ N ∈ 𝓝 a₀, ∀ a ∈ N, ∀ a' ∈ N, S.pol a = S.pol a' → a = a' := by
  have hei : Function.Injective e := fun i j h => he (by simp only [h])
  obtain ⟨hU, -⟩ := S.mem_U_of_roots hei hr
  obtain ⟨K, hK, hN⟩ := S.exists_cfg hU
  have hδ := K.hδ
  -- the size of the neighbourhoods of the roots
  obtain ⟨η, hη, hηδ, hη'⟩ : ∃ η, 0 < η ∧ η ≤ K.δ ∧ ∀ i j, i ≠ j → 2 * η ≤ |(e i).re - (e j).re| := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ (η < K.δ ∧ ∀ i j, i ≠ j → 2 * η ≤ |(e i).re - (e j).re|) := by
      have h0 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < K.δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
      refine eventually_mem_nhdsWithin.and (h0.and (Filter.eventually_all.2 fun i =>
        Filter.eventually_all.2 fun j => ?_))
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have h1 : (e i).re ≠ (e j).re := fun h => hij (he h)
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 h1))))] with η h2 _
        have : η < |(e i).re - (e j).re| / 2 := h2
        linarith
    obtain ⟨η, h1, h2, h3⟩ := this.exists
    exact ⟨η, h1, h2.le, h3⟩
  have ha₀ : a₀ ∈ K.N := mem_of_mem_nhds hN
  choose σ hσ using fun i => K.roots a₀ ha₀ (e i) (hr i)
  have hσi : Function.Injective σ := fun i j h => hei (by rw [hσ i, hσ j, h])
  have hσs : Function.Surjective σ := Finite.injective_iff_surjective.1 hσi
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ i, ∃ z, ¬ S.Reg (S.pt a z) ∧ ‖z - e i‖ < η :=
    Filter.eventually_all.2 fun i => S.near_root (hr i) hη
  -- the `σ i`th root of a nearby line lies near `e i`
  have key : ∀ a ∈ K.N, (∀ i, ∃ z, ¬ S.Reg (S.pt a z) ∧ ‖z - e i‖ < η) →
      ∀ i, ¬ S.Reg (S.pt a (K.r a (σ i))) ∧ ‖K.r a (σ i) - e i‖ < η := by
    intro a ha h i
    obtain ⟨z, h1, h2⟩ := h i
    obtain ⟨j, hj⟩ := K.roots a ha z h1
    have h3 := K.hr a ha j
    have h4 := K.hr a₀ ha₀ (σ i)
    rw [← hj] at h3; rw [← hσ i] at h4
    have h5 : j = σ i := by
      refine q_sep K ?_
      have : K.q j - K.q (σ i) = -(z - K.q j) + (z - e i) + (e i - K.q (σ i)) := by ring
      rw [this]
      have := norm_add₃_le (a := -(z - K.q j)) (b := z - e i) (c := e i - K.q (σ i))
      rw [norm_neg] at this; linarith
    subst h5
    rw [← hj]; exact ⟨h1, h2⟩
  refine ⟨_, Filter.inter_mem hN hev, fun a ha a' ha' hp => ?_⟩
  have k := key a ha.1 ha.2
  have k' := key a' ha'.1 ha'.2
  have hreg : ∀ z, ¬ S.Reg (S.pt a z) ↔ ¬ S.Reg (S.pt a' z) := fun z => by
    rw [← isRoot_pol, ← isRoot_pol, hp]
  have hrr : K.r a = K.r a' := by
    funext j
    obtain ⟨i, rfl⟩ := hσs j
    obtain ⟨j', hj'⟩ := K.roots a' ha'.1 _ ((hreg _).1 (k i).1)
    have h1 := K.hr a ha.1 (σ i)
    have h2 := K.hr a' ha'.1 j'
    rw [← hj'] at h2
    have h5 : j' = σ i := by
      refine q_sep K ?_
      have : K.q j' - K.q (σ i) = -(K.r a (σ i) - K.q j') + (K.r a (σ i) - K.q (σ i)) := by ring
      rw [this]
      have := norm_add_le (-(K.r a (σ i) - K.q j')) (K.r a (σ i) - K.q (σ i))
      rw [norm_neg] at this; linarith
    rw [hj', h5]
  have hroot : ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ j, z = K.r a j := fun z =>
    ⟨K.roots a ha.1 z, by
      rintro ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := hσs j; exact (k i).1⟩
  refine uniq (e := K.r a) ?_ hroot (fun z => (hreg z).symm.trans (hroot z)) fun x hx => ?_
  · intro j j' hjj
    obtain ⟨i, rfl⟩ := hσs j
    obtain ⟨i', rfl⟩ := hσs j'
    by_contra hne
    have h1 := hη' i i' fun h => hne (by rw [h])
    have h2 := (abs_re_le_norm _).trans_lt (k i).2
    have h3 := (abs_re_le_norm _).trans_lt (k i').2
    have h4 : (K.r a (σ i)).re = (K.r a (σ i')).re := hjj
    rw [sub_re, abs_lt] at h2 h3
    have : |(e i).re - (e i').re| < 2 * η := abs_lt.2 ⟨by linarith [h2.1, h2.2, h3.1, h3.2],
      by linarith [h2.1, h2.2, h3.1, h3.2]⟩
    linarith
  · have hm : pp K.t (fun i => (K.r a i).re < x) ∈ S.W := pp_mem _ K.t_mem _
    refine ⟨_, hm, K.Y, fun Y hY => ⟨?_, ?_⟩⟩
    · exact (K.lab_all ha.1 _ x hx rfl).up K.valid (K.hN a ha.1) K.hY hY.le
        (K.clear_of ha.1 fun i hi => hx i (le_antisymm hi.1.2 hi.1.1)) hm
    · have h1 := K.lab_all ha'.1 _ x (by rw [← hrr]; exact hx) rfl
      rw [← hrr] at h1
      exact h1.up K.valid (K.hN a' ha'.1) K.hY hY.le
        (K.clear_of ha'.1 fun i hi => hx i (by rw [hrr]; exact le_antisymm hi.1.2 hi.1.1)) hm

end Inv

end CaseFree
