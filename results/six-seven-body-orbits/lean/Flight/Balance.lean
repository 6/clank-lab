import Flight.Network

/-! # Uniform edge estimates from the provisional inverse-square bounds -/

noncomputable section
namespace SixSeven.Flight.Network
open NBody Set
open scoped Classical
variable {ι : Type} [Setting] [Fintype ι] {p : Network ι}
  {b K O F H D W Z A R T P : ℝ} {i j : ι ⊕ Bool}

/-- All smallness assumptions are scalar. The time and budget constants
are fixed before increasing the departure scale. -/
structure Margin (K O F H D W Z A R T P : ℝ) : Prop where
  pos : 0 ≤ K
  ordinary : 0 < O
  target : 0 < F
  slow : 1 ≤ H
  size : H ≤ D
  speed : 1 ≤ W
  product : 0 < Z
  large : 1 ≤ R
  turn : 2 ≤ turnFactor
  rate : 8*K ≤ H
  fast : 8*K ≤ O*W
  broad : H ≤ F
  near : 20*A ≤ F^2
  drift : 4*T*W ≤ D
  impulse : 8*A*R ≤ Z
  shear : 20*R ≤ Z
  shift : 2*turnFactor*R ≤ Z
  torque : 2*Setting.d*(4*R*A + 4*R) ≤ Z
  turnK : 2*(turnFactor^2+4)*Real.pi ≤ P
  shortK : T*turnFactor^2 ≤ P
  farK : 4*T ≤ P
  nearK : 4*Real.pi ≤ P

structure Control (p : Network ι) (b K O F H D W Z A R : ℝ) : Prop where
  motion : p.Motion b
  safe : p.start.Safe O F H D W Z
  center : ∀ i, ¬exterior i → ‖p.start.x i - p.center‖ ≤ 1
  count : (Fintype.card (ι ⊕ Bool):ℝ)*K+1 = A
  costs : ∀ t ∈ Icc 0 b, p.Bounds t K
  tail : ∀ t ∈ Icc 0 b, ∀ i j, link i j →
    Cost t (diff p.tail i j) (2*(p.start.J i j/Z))
  fixed : ∀ t ∈ Icc 0 b, ∀ i, exterior i → p.tail t i = 0
  errors : ∀ t ∈ Icc 0 b, ∀ i j, link i j →
    Cost t (fun r => p.err r i) (p.start.J i j/Z)
  targets : ∀ t ∈ Icc 0 b, ∀ i, Cost t (fun r => p.err r i) (1/F)
  cap : ∀ t ∈ Icc 0 b, ∀ i j, link i j →
    ‖diff p.x i j t‖ ≤ R ∧ ‖diff p.u i j t‖ ≤ R

lemma Motion.dx (m : p.Motion b) (i j : ι ⊕ Bool) :
    ContinuousOn (diff p.x i j) (Icc 0 b) := fun t ht =>
  ((m.position t ht i).fun_sub (m.position t ht j)).continuousAt.continuousWithinAt

lemma Motion.dz (m : p.Motion b) (i j : ι ⊕ Bool) (t) (ht : t ∈ Icc 0 b) :
    HasDerivAt (diff p.z i j) (diff p.u i j t) t :=
  (m.corrected t ht i).fun_sub (m.corrected t ht j)

lemma Motion.line (m : p.Motion b) (hb : 0 ≤ b)
    (hs : ∀ t ∈ Icc 0 b, ‖diff p.u i j t - p.start.V i j‖ ≤ R) :
    ‖p.start.L i j + b • p.start.V i j - diff p.z i j b‖ ≤ b*R := by
  have h := change_le_const hb (f := fun t => diff p.z i j t - t • p.start.V i j)
    (C := R) fun t ht => ⟨_, (m.dz i j t ht).sub
      ((hasDerivAt_id' t).smul_const (p.start.V i j)), by simpa using hs t ht⟩
  simp only [zero_smul,sub_zero,diff,m.initial] at h
  rw [norm_sub_rev,show diff p.z i j b - (p.start.L i j + b • p.start.V i j) =
    p.z b i - p.z b j - b • p.start.V i j - (p.x 0 i - p.x 0 j) by
      unfold diff start Snapshot.L; dsimp; abel]
  exact h

lemma Motion.speed (m : p.Motion b) (hb : 0 ≤ b) (hl : link i j)
    (hp : p.Bounds b K) (hr : Cost b (p.rest i j) A) :
    ‖p.u b i - p.u 0 i‖ ≤ K / p.start.J i j + A := by
  have hh := hp.pull i j hl
  simp only [Flight.pull,hl,↓reduceIte] at hh
  exact (hh.add hr hb).change (g := fun r => p.u r i) hb fun t ht => (m.velocity t ht i).congr_deriv (p.split i j hl t)

lemma sub_change {x y a c : Space} {B : ℝ} (hx : ‖x-a‖ ≤ B) (hy : ‖y-c‖ ≤ B) :
    ‖x-y-(a-c)‖ ≤ 2*B := by
  rw [show x-y-(a-c) = (x-a)-(y-c) by abel]
  linarith [norm_sub_le (x-a) (y-c)]

namespace Control

variable (c : p.Control b K O F H D W Z A R) (m : Margin K O F H D W Z A R T P)
  (hl : link i j) (hb : b ∈ Icc 0 T)
include c m

lemma nonneg : 0 ≤ A := by rw [←c.count]; have := m.pos; positivity

include hl in
lemma positive : 0 < p.start.J i j := by
  by_cases he : ordinaryEdge i j
  · exact m.ordinary.trans (c.safe.ordinary i j hl he)
  exact m.target.trans (c.safe.target i j hl he)

lemma all_change {t} (ht : t ∈ Icc 0 b) (h : ∀ k, link i k → F < p.start.J i k) :
    ‖p.u t i - p.u 0 i‖ ≤ A*(1/F) := by
  rw [← c.count]
  exact ((c.costs t ht).all ht.1 m.pos (by have := m.target; positivity)
    (fun k hk => one_div_le_one_div_of_le m.target (h k hk).le) (c.targets t ht i)).change (g := fun r => p.u r i) ht.1
      fun r hr => (c.motion.restrict ht.2).velocity r hr i

include hl in
lemma rest_cost {t} (ht : t ∈ Icc 0 b) (hs : p.start.Separated Z i j) :
    Cost t (p.rest i j) (A*(p.start.J i j/Z)) := by
  have hj := c.positive m hl
  have hz := m.product
  rw [←c.count]
  apply (c.costs t ht).neighbors ht.1 m.pos (by positivity) _ (c.errors t ht i j hl)
  intro k hk hn
  have hp := c.positive m hk
  exact (div_le_div_iff₀ hp hz).mpr (by simpa using (hs k hk hn).le)

end Control
end SixSeven.Flight.Network
