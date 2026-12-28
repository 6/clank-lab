import ScheduleScore
import Ticks
import Retained
import DyadLaw
import Tails

/-! Use the dyadic block sizes, slope mesh, speeds and offset law
together. The final sort has zero weight. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Finset Real DyadLaw

structure Data where
  T : Ticks
  N : ℕ
  R : ℕ
  M : ℕ
  clip : ℕ
  δ : ℝ
  κ : ℝ
  η : ℝ
  hR : 0 < R
  hd : 0 < δ
  hs : δ ≤ 1/100
  hκ : 0 < κ
  hη : 0 ≤ η
  fine : T.τ ≤ δ^2
  screen : Screen (Fin (T.D + n N)) ℕ
  χ : ℕ → ℝ
  weight : ∀ a, χ a ∈ Set.Icc (0 : ℝ) 1
  core : ∀ a, Offsets.point (ν N R δ) clip a ∈ Set.Icc (-δ/4 + 2*δ^3) (δ/8) → χ a = 1

namespace Data
variable (d : Data)

def g := d.T.grid (n d.N)
def C : Schedule.Config d.g ℕ :=
  d.T.config (n d.N) d.M d.δ (ν d.N d.R d.δ) (Offsets.point (ν d.N d.R d.δ) d.clip) d.screen d.χ

theorem sizes : Schedule.Sizes d.C := by
  refine ⟨d.T.regular _ _ _ _ _ _ _ d.weight, d.hd, d.hs,
    ν_pos _ d.hR d.hd, ?_, d.fine, ?_, fun a ha => d.core a (not_not.mp ha)⟩
  · change ν d.N d.R d.δ ≤ d.δ^2
    have hn : (1:ℝ) ≤ n d.N := by exact_mod_cast n_pos d.N
    have hr : (1:ℝ) ≤ d.R := by exact_mod_cast d.hR
    exact div_le_self (sq_nonneg d.δ) (one_le_mul_of_one_le_of_one_le (by linarith) hr)
  · change 1 ≤ (d.T.L:ℝ)*d.T.τ
    rw [d.T.cap]
    exact_mod_cast d.T.unit

def P := Offsets.law d.clip d.hd d.hκ (ν_pos d.N d.hR d.hd)
def Q := law d.N d.hR d.T.prefix_pos
def q (i : ℕ) := ⌈d.η * k d.N i⌉₊
def B (j : DyadLaw.Sample) : Schedule.Stage :=
  Schedule.mesh d.C (z d.T.Z j.2.2) (k d.N j.1) (L d.R j.1 + j.2.1) (d.q j.1)

theorem prefix_mem (j : DyadLaw.Sample) (hj : j ∈ d.Q.S) : (d.B j).z ∈ d.g.S :=
  d.T.prefix_grid _ (mem.mp hj).2.2.1 (mem.mp hj).2.2.2.le

def draw := Schedule.draw d.C d.sizes.toRegular d.B d.Q d.P d.prefix_mem
def sample := d.draw.mix.sample

theorem valid : ∀ e ∈ d.sample.W, Event.Valid d.sample.g e :=
  d.draw.mix.valid

theorem coverage {ρ u t : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (hd : (d.T.D : ℝ) ≤ ρ*d.g.m) (hw : 2*(d.M:ℝ)+2 ≤ u*(2:ℝ)^d.N) :
    d.sample.Covers
      (ρ + u + d.η + (6*d.δ + d.T.τ) + ((d.T.L:ℝ)*d.T.τ*d.P.chance (Schedule.left d.C) +
        d.P.chance (Schedule.bad d.C) + d.P.chance (Schedule.bad d.C) +
        d.screen.bound d.P t)) := by
  refine Schedule.covers d.C d.sizes d.B d.Q d.P d.prefix_mem ?_ ht hd hu d.hη ?_
  · intro j hj
    exact (ranges d.hd hj).2.2.le.trans (by norm_num)
  · intro j hj
    have he := (DyadLaw.sizes hj)
    refine ⟨k_pos _ _, ⟨2 ^ j.1, ?_⟩, hw.trans (mul_le_mul_of_nonneg_left ?_ hu), rfl⟩
    · exact congrArg (d.T.D + ·) he.1.symm
    · change (2:ℝ)^d.N ≤ ↑(k d.N j.1)
      exact_mod_cast he.2

def leak := (1 / d.δ^2) / (1 / d.δ^2 + d.κ) + 1 / d.δ^2 * d.C.ν
def outside := d.leak + 2*d.δ + exp (-3 / (8*d.δ))

theorem tail : d.P.chance (Schedule.left d.C) ≤ d.leak :=
  Offsets.chance_left d.hd d.hκ (ν_pos d.N d.hR d.hd)

theorem off_center : d.P.chance (Schedule.bad d.C) ≤ d.outside := by
  refine le_trans (d.P.sub ?_) (Offsets.chance_noncentral d.hd d.hκ
    (ν_pos d.N d.hR d.hd) d.hs)
  intro a _ ha
  by_contra! hn
  exact ha hn

def error (ρ u t : ℝ) := ρ + u + d.η + (6*d.δ + d.T.τ) +
  (d.T.U * d.leak + d.outside + d.outside + d.screen.bound d.P t)

theorem covers {ρ u t ε : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (hd : (d.T.D : ℝ) ≤ ρ*d.g.m) (hw : 2*(d.M:ℝ)+2 ≤ u*(2:ℝ)^d.N)
    (he : d.error ρ u t ≤ ε) : d.sample.Covers ε := by
  intro h hh
  refine (d.coverage ht hu hd hw h hh).trans (add_le_add_left (le_trans ?_ he) _)
  rw [d.T.cap]
  exact add_le_add_right (add_le_add_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left d.tail (Nat.cast_nonneg _)) d.off_center) d.off_center) _) _

end Data
end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Data.sizes
#print axioms Traffic.V2.Dyadic.Data.valid
#print axioms Traffic.V2.Dyadic.Data.coverage
#print axioms Traffic.V2.Dyadic.Data.tail
#print axioms Traffic.V2.Dyadic.Data.off_center
#print axioms Traffic.V2.Dyadic.Data.covers
