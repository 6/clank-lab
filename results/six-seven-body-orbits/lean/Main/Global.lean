import Common.Ending
import NBody.BothDirections

/-! Full velocity-space statement and reduction. No input about canonical
momenta is silently substituted for a statement about velocities. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter

set_option synthInstance.maxSize 1024

abbrev Positions (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

/-- Inverse-distance potential, for each fixed mass vector. -/
def Global {n : ℕ} (d : ℕ) (m : Fin n → ℝ) : Prop :=
  ∀ᵐ z : Positions n d × Positions n d,
    ∃ q u : ℝ → Positions n d, (q 0, u 0) = z ∧
      ∀ t : ℝ, Function.Injective (q t) ∧
        ∀ i, HasDerivAt (fun r => q r i) (u t i) t ∧
          HasDerivAt (fun r => u r i)
            (∑ j ∈ Finset.univ.erase i,
              (m j / ‖q t j - q t i‖^3) • (q t j - q t i)) t

def Claim : Prop :=
  ∀ (n d : ℕ), ((n = 6 ∧ 4 ≤ d) ∨ (n = 7 ∧ d = 7)) →
    ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → Global d m

section
variable [Setting] {n : ℕ} {m : Fin n → ℝ}

lemma force_newton (hα : α = 1) (q : Config (Fin n)) (i : Fin n) :
    force m q i = ∑ j ∈ Finset.univ.erase i,
      (m j / ‖q j - q i‖^3) • (q j - q i) := by
  rw [force, field, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [sub_self, grav_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grav, hα, one_mul, smul_smul, Real.rpow_neg (norm_nonneg _),
    show (1:ℝ) + 2 = ↑(3:ℕ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]

lemma global_of_forward (hα : α = 1) (hf : ∀ᵐ z, Forward m z) :
    Global Setting.d m := by
  have hrev : MeasurePreserving
      (Prod.map (id : Config (Fin n) → Config (Fin n)) (Neg.neg : Config (Fin n) → _))
      volume volume := (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  filter_upwards [hf, hrev.quasiMeasurePreserving.ae hf] with z hz hr
  obtain ⟨q,u,hqu,h⟩ := hz
  obtain ⟨x,y,hxy,h'⟩ := hr
  change (x 0,y 0) = (z.1,-z.2) at hxy
  obtain ⟨hx,hy⟩ := Prod.mk.inj hxy
  have he : (x (-0),-y (-0)) = z := by simp [hx,hy]
  have hw := h'.reverse.join_zero h (he.trans hqu.symm)
  refine ⟨splice 0 (fun r => x (-r)) q, splice 0 (fun r => -y (-r)) u, ?_, fun t => ⟨hw.free t (mem_univ t), fun i => ⟨?_, ?_⟩⟩⟩
  · simpa only [splice, ite_true, le_refl] using he
  · exact hasDerivAt_pi.mp (hw.position t (mem_univ t)) i
  · exact (hasDerivAt_pi.mp (hw.velocity t (mem_univ t)) i).congr_deriv
      (force_newton hα _ i)

def LocalNull (m : Fin n → ℝ) : Prop :=
  ∀ M T : ℝ, 0 < M → 0 < T → volume (Ending m M T) = 0

lemma forward_of_local (hm : ∀ i, 0 < m i) (hn : LocalNull m) :
    ∀ᵐ z, Forward m z := by
  have he : ∀ᵐ z, ∀ k l : ℕ, 0 < k → 0 < l → z ∉ Ending m k l := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    by_cases hk : 0 < k
    · by_cases hl : 0 < l
      · have h := ae_iff.mpr (show volume {z | ¬ z ∉ Ending m k l} = 0 by
          simpa using hn k l (by positivity) (by positivity))
        exact h.mono fun _ hz _ _ => hz
      · exact Eventually.of_forall fun _ _ h => (hl h).elim
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [initial_injective, he] with z hz hall
  obtain ⟨k,hk,hz'⟩ := initial_exhaust hz
  apply forward_of_reaches hm
  intro T hT
  obtain ⟨l,hl⟩ := exists_nat_gt T
  have hp : 0 < l := by exact_mod_cast (hT.trans_lt hl)
  have hl' : Reaches m z l := by
    by_contra h
    exact hall k l hk hp ⟨hz',h⟩
  obtain ⟨q,u,hi,hr⟩ := hl'
  exact ⟨q,u,hi,hr.mono (Icc_subset_Icc_right hl.le)⟩

lemma six_top (hα : α = 1) (hd : 10 ≤ Setting.d) :
    top (Fintype.card (Fin 6) - 3) < 0 := by
  have e : sumMin Setting.d 3 = 6 := by
    simp only [sumMin, Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  have ht : (10 : ℝ) ≤ Setting.d := by exact_mod_cast hd
  rw [Fintype.card_fin, show 6 - 3 = (3 : ℕ) by decide]
  norm_num [top, e₁, e₂, e₃, hα, e, min_eq_left (show 4 ≤ Setting.d by omega),
    max_lt_iff]
  constructor <;> first | linarith | constructor <;> linarith

end

theorem six_high {d : ℕ} (hd : 10 ≤ d) (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) :
    Global d m := by
  let _ : Setting := ⟨d,1,by omega,by norm_num,by norm_num⟩
  exact global_of_forward rfl (forward_ae hm (by simp) (six_top rfl hd))

/-- Interim reduction. The two local null estimates still require proofs. -/
structure Inputs : Prop where
  low : ∀ [Setting] {n : ℕ}, α = 1 → Low n Setting.d →
    ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → LocalNull m
  middle : ∀ [Setting], α = 1 → 6 ≤ Setting.d → Setting.d ≤ 9 →
    ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → LocalNull m

theorem main_of_inputs (H : Inputs) : Claim := by
  intro n d h m hm
  have hd : 2 ≤ d := by omega
  let _ : Setting := ⟨d,1,hd,by norm_num,by norm_num⟩
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · by_cases hh : 10 ≤ d
    · exact six_high hh m hm
    by_cases h' : 6 ≤ d
    · exact global_of_forward rfl (forward_of_local hm (H.middle rfl h' (by change d ≤ 9; omega) m hm))
    · exact global_of_forward rfl (forward_of_local hm
        (H.low rfl (Or.inl ⟨rfl, by change d = 4 ∨ d = 5; omega⟩) m hm))
  · exact global_of_forward rfl (forward_of_local hm (H.low rfl (Or.inr ⟨rfl,h⟩) m hm))

end SixSeven
