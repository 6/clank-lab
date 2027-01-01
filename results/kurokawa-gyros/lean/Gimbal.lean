import GyroFibres
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-! # Gimbal settings and motions

The theorems of `GyroFibres` use determinants and momentum vectors. Here they
are restated for torques that fail to span space and for gimbal angles. -/

set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace Gyro

variable {I : Type} [Fintype I]

/-- A singular setting with momenta `h` on the axes `g` and total momentum `H`.
Each `h i` is a unit vector perpendicular to `g i`, and the torque directions
`g i × h i` do not span space. -/
structure SingularSetting (g : I → V ℝ) (H : V ℝ) (h : I → V ℝ) : Prop where
  normal (i : I) : g i ⬝ᵥ h i = 0
  unit (i : I) : h i ⬝ᵥ h i = 1
  total : ∑ i, h i = H
  singular : Submodule.span ℝ (Set.range fun i => g i ⨯₃ h i) ≠ ⊤

omit [Fintype I] in
private lemma span_of_triple {c : I → V ℝ} (i j k : I)
    (hne : c i ⬝ᵥ (c j ⨯₃ c k) ≠ 0) : Submodule.span ℝ (Set.range c) = ⊤ := by
  rw [triple_product_eq_det] at hne
  have hli : LinearIndependent ℝ ![c i, c j, c k] :=
    Matrix.linearIndependent_rows_of_det_ne_zero hne
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨m, rfl⟩
  fin_cases m
  exacts [⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩]

theorem SingularSetting.equations {g h : I → V ℝ} {H : V ℝ}
    (hs : SingularSetting g H h) : Equations g H h 1 where
  normal := hs.normal
  length i := by rw [hs.unit, one_pow]
  total d := by rw [one_mul, ← hs.total, Finset.sum_apply]
  minor i j k := by
    by_contra hne
    exact hs.singular (span_of_triple (c := fun i => g i ⨯₃ h i) i j k hne)

/-- For unit axes with no two parallel there are finitely many singular
settings at each total momentum. -/
theorem finite_singular_settings (g : I → V ℝ) (H : V ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (nonparallel : ∀ i j, i ≠ j → LinearIndependent ℝ ![g i, g j]) :
    {h : I → V ℝ | SingularSetting g H h}.Finite :=
  (finite_singular_fibre g H unit fun i j hij =>
    crossProduct_ne_zero_iff_linearIndependent.mpr (nonparallel i j hij)).subset
      fun _ hh => hh.equations

/-- The momentum of a gyro with axis `g` at gimbal angle `θ`, measured from the
reference momentum `e`. -/
def momentum (g e : V ℝ) (θ : ℝ) : V ℝ :=
  Real.cos θ • e + Real.sin θ • (g ⨯₃ e)

/-- Turning the gimbal produces torque along `g × h`. -/
theorem hasDerivAt_momentum {g e : V ℝ} (unit : g ⬝ᵥ g = 1) (perp : g ⬝ᵥ e = 0) (θ : ℝ) :
    HasDerivAt (momentum g e) (g ⨯₃ momentum g e θ) θ := by
  have hc : g ⨯₃ (g ⨯₃ e) = -e := by
    rw [cross_cross_eq_smul_sub_smul', perp, unit]; simp
  have hd : HasDerivAt (momentum g e)
      (-Real.sin θ • e + Real.cos θ • (g ⨯₃ e)) θ :=
    ((Real.hasDerivAt_cos θ).smul_const e).add
      ((Real.hasDerivAt_sin θ).smul_const (g ⨯₃ e))
  refine hd.congr_deriv ?_
  simp only [momentum, map_add, map_smul, hc]
  module

omit [Fintype I] in
private lemma frame {g e : I → V ℝ} (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0) (i : I) :
    e i ⬝ᵥ (g i ⨯₃ e i) = 0 ∧ (g i ⨯₃ e i) ⬝ᵥ (g i ⨯₃ e i) = 1 := by
  constructor
  · exact dot_cross_self _ _
  · rw [cross_dot_cross, unit, (reference i).1, (reference i).2]; ring

/-- Gimbal angles with total momentum `H` and torques that do not span space
give a singular setting. -/
theorem singular_momentum {g e : I → V ℝ} {H : V ℝ} (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0) (θ : I → ℝ)
    (total : ∑ i, momentum (g i) (e i) (θ i) = H)
    (singular : Submodule.span ℝ
      (Set.range fun i => g i ⨯₃ momentum (g i) (e i) (θ i)) ≠ ⊤) :
    SingularSetting g H fun i => momentum (g i) (e i) (θ i) where
  normal i := by simp [momentum, dotProduct_add, dotProduct_smul, (reference i).2]
  unit i := by
    obtain ⟨h₁, h₂⟩ := frame unit reference i
    simp only [momentum, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_comm (g i ⨯₃ e i) (e i), h₁, h₂, (reference i).1, smul_eq_mul]
    linear_combination Real.sin_sq_add_cos_sq (θ i)
  total := total
  singular := singular

private lemma angle_constant {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {θ : T → ℝ} (hθ : Continuous θ)
    (hc : ∀ s t, Real.cos (θ s) = Real.cos (θ t))
    (hs : ∀ s t, Real.sin (θ s) = Real.sin (θ t)) (s t : T) : θ s = θ t := by
  have hcount : (Set.range θ).Countable := by
    refine (Set.countable_range fun n : ℤ => θ s + n * (2 * Real.pi)).mono ?_
    rintro _ ⟨r, rfl⟩
    have hone : Real.cos (θ r - θ s) = 1 := by
      rw [Real.cos_sub, hc r s, hs r s]
      nlinarith [Real.sin_sq_add_cos_sq (θ s)]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hone
    exact ⟨n, by simp only; linarith⟩
  exact hcount.isTotallyDisconnected _ subset_rfl (isPreconnected_range hθ) ⟨s, rfl⟩ ⟨t, rfl⟩

/-- If no two axes are parallel, gimbal angles moving continuously through
singular settings at a constant total momentum do not move at all. -/
theorem angles_constant {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (g e : I → V ℝ) (H : V ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (nonparallel : ∀ i j, i ≠ j → LinearIndependent ℝ ![g i, g j])
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0)
    (θ : T → I → ℝ) (hθ : Continuous θ)
    (singular : ∀ t, SingularSetting g H fun i => momentum (g i) (e i) (θ t i))
    (s t : T) : θ s = θ t := by
  have hcont : Continuous fun t i => momentum (g i) (e i) (θ t i) := by
    unfold momentum
    fun_prop
  have hfin : (Set.range fun t i => momentum (g i) (e i) (θ t i)).Finite :=
    (finite_singular_settings g H unit nonparallel).subset (Set.range_subset_iff.mpr singular)
  have hconst (s t : T) : (fun i => momentum (g i) (e i) (θ s i)) =
      fun i => momentum (g i) (e i) (θ t i) := by
    by_contra h
    exact (isPreconnected_range hcont).infinite_of_nontrivial
      ⟨_, Set.mem_range_self s, _, Set.mem_range_self t, h⟩ hfin
  have hee := fun i => (frame unit reference i).1
  have hgg := fun i => (frame unit reference i).2
  funext i
  refine angle_constant (θ := fun t => θ t i) (by fun_prop) (fun s t => ?_) (fun s t => ?_) s t
  · have := congrArg (fun w : I → V ℝ => e i ⬝ᵥ w i) (hconst s t)
    simpa [momentum, dotProduct_add, dotProduct_smul, (reference i).1, hee] using this
  · have := congrArg (fun w : I → V ℝ => (g i ⨯₃ e i) ⬝ᵥ w i) (hconst s t)
    simpa [momentum, dotProduct_add, dotProduct_smul, hgg,
      dotProduct_comm (g i ⨯₃ e i) (e i), hee] using this

/-- Kurokawa's Conjecture 1, the case of more than three gyros with every three
axes linearly independent. -/
theorem kurokawa_conjecture {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (hn : 3 < Fintype.card I) (g e : I → V ℝ) (H : V ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (independent : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      LinearIndependent ℝ ![g i, g j, g k])
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0)
    (θ : T → I → ℝ) (hθ : Continuous θ)
    (singular : ∀ t, SingularSetting g H fun i => momentum (g i) (e i) (θ t i))
    (s t : T) : θ s = θ t := by
  classical
  refine angles_constant g e H unit (fun i j hij => ?_) reference θ hθ singular s t
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset I) := by
    by_contra! h
    have hle := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset I) ⊆ {i, j})
    rw [Finset.card_univ, Finset.card_pair hij] at hle
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hli := independent i j k hij (Ne.symm hk.1) (Ne.symm hk.2)
  have := hli.comp ![0, 1] (by decide)
  convert this using 1
  funext m
  fin_cases m <;> rfl

/-- Two gyros on the same axis with opposite momenta turn together, so the
condition on parallel axes is needed. -/
theorem parallel_axes_infinite :
    {h : Fin 2 → V ℝ | SingularSetting (fun _ => ![0, 0, 1]) 0 h}.Infinite := by
  let f : ℝ → Fin 2 → V ℝ := fun a => ![![Real.cos a, Real.sin a, 0], ![-Real.cos a, -Real.sin a, 0]]
  refine Set.infinite_of_injOn_mapsTo (f := f) (s := Set.Icc 0 Real.pi) ?_ ?_
    (Set.Icc_infinite Real.pi_pos)
  · intro a ha b hb hab
    exact Real.injOn_cos ha hb (by simpa [f] using congrFun (congrFun hab 0) 0)
  · intro a _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [f]
    · intro i
      fin_cases i <;> simp [f] <;>
        nlinarith [Real.sin_sq_add_cos_sq a]
    · funext d; fin_cases d <;> simp [f, Fin.sum_univ_two]
    · intro htop
      have hle : Submodule.span ℝ (Set.range fun i => ![0, 0, 1] ⨯₃ f a i) ≤
          LinearMap.ker (LinearMap.proj 2 : V ℝ →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [f, cross_apply]
      rw [htop] at hle
      have := hle (Submodule.mem_top (x := ![0, 0, 1]))
      simp at this

/-- The axes of the standard pyramid, with `(c, s)` the cosine and sine of the
skew angle, satisfy the hypothesis of the conjecture. -/
theorem pyramid_independent {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let g : Fin 4 → V ℝ := ![![s, 0, c], ![0, s, c], ![-s, 0, c], ![0, -s, c]]
    LinearIndependent ℝ ![g i, g j, g k] := by
  intro g
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := ![g i, g j, g k])
  have hp : c * s ≠ 0 := mul_ne_zero hc hs
  rw [← triple_product_eq_det]
  intro h
  apply hp
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp [g, cross_apply, hs] at h
       first | linarith | (apply mul_left_cancel₀ hs; linarith))

end Gyro
