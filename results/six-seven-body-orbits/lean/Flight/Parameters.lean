import Flight.Plan
import Flight.Powers

/-! # Choice of the continuation constants, independent of the speed bin -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Network
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}

def delta (n : ℕ) : ℝ := if n = 6 then 0.35 else 0.20
def beta (n : ℕ) (z : ℝ) : ℝ :=
  if n = 6 then max 0.30 (0.90-z) else max 0.24 (0.93-z)

omit [Setting] in
lemma exponents (n : ℕ) {z : ℝ} (hz : 0.40 ≤ z) :
    delta n ≤ 0.35 ∧ 0 < delta n ∧ 0.24 ≤ beta n z ∧ beta n z ≤ 0.53 ∧
    a n ≤ 0.79 ∧ 1.05 ≤ 2 * beta n z + 2*z - a n := by
  unfold delta beta a
  split <;> simp only [max_def] <;> split <;> constructor <;> norm_num
  all_goals repeat' first | constructor | linarith

structure Fixed (d : Triple n) (hm : ∀ i, 0 < m i) where
  T : ℝ
  C : ℝ
  E : ℝ
  K : ℝ
  M : ℝ
  P : ℝ
  time : 0 ≤ T
  speed : 0 < C
  binding : 0 < E
  total : ∀ i, nodeMass d hm i ≤ M
  mass : M ≤ K
  pull : M*(2*P) ≤ K
  turnK : 2*(turnFactor^2+4)*Real.pi ≤ P
  shortK : T*turnFactor^2 ≤ P
  farK : 4*T ≤ P
  nearK : 4*Real.pi ≤ P

namespace Fixed

lemma exists_fixed (d : Triple n) (hm : ∀ i, 0 < m i) {T C E : ℝ}
    (ht : 0 ≤ T) (hc : 0 < C) (he : 0 < E) :
    ∃ f : Fixed d hm, f.T = T ∧ f.C = C ∧ f.E = E := by
  let M := ∑ i, nodeMass d hm i
  have hM (i) : nodeMass d hm i ≤ M :=
    Finset.single_le_sum (f := nodeMass d hm) (fun i _ => (nodeMass_pos d hm i).le)
      (Finset.mem_univ i)
  let P := max (max (2*(turnFactor^2+4)*Real.pi) (T*turnFactor^2)) (max (4*T) (4*Real.pi))
  exact ⟨⟨T,C,E,max M (M*(2*P)),M,P,ht,hc,he,hM,le_max_left _ _,le_max_right _ _,
    le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
    le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩,rfl,rfl,rfl⟩

variable (f : Fixed d hm)
def A := (Fintype.card (Node d):ℝ)*f.K+1
def R := 2*(f.C + f.T*(f.C+1) + 2)

lemma mp : 0 < f.M := (nodeMass_pos d hm (.inr true)).trans_le (f.total _)
lemma kp : 0 < f.K := f.mp.trans_le f.mass
lemma pp : 0 < f.P := by linarith only [f.nearK,Real.pi_pos]
lemma ap : 0 < f.A := by unfold A; have := f.kp; positivity
lemma rp : 1 ≤ f.R := by
  have := f.speed
  have := f.time
  unfold R
  linarith [show 0 ≤ f.T*(f.C+1) by positivity]

def plan (v z : ℝ) : Plan where
  O := v^(-delta n)
  F := v^(beta n z)
  H := v^(0.04:ℝ)
  D := v^(0.42:ℝ)
  W := speedCut v
  Z := v^(1.02:ℝ)
  P := f.P
  K := f.K
  A := f.A
  R := f.R*v
  T := f.T
  G := v
  N := v^(0.40:ℝ)
  X := v^(-1.99:ℝ)
  E := f.E*v^2
  B := v^(0.001-beta n z)
  L := v^(0.50:ℝ)
  C := f.C*v
  M := f.M
  sep := v^(-1.40:ℝ)

lemma turn : 2 ≤ turnFactor := by
  unfold turnFactor
  have : (2:ℝ) ≤ Setting.d := by exact_mod_cast Setting.two_le
  linarith

lemma margin : ∀ᶠ v in atTop, ∀ z, 0.40 ≤ z →
    Margin f.K (v^(-delta n)) (v^(beta n z)) (v^(0.04:ℝ)) (v^(0.42:ℝ))
      (speedCut v) (v^(1.02:ℝ)) f.A (f.R*v) f.T f.P := by
  have hR := (zero_lt_one.trans_le f.rp)
  have hA := f.ap
  have ht := f.time
  have hk := f.kp
  have ht' := turn_pos
  filter_upwards [eventual_base,up_const (8*f.K) (by positivity),
    up_const (20*f.A) (by positivity),up_const (4*f.T) (by positivity),
    up_const (8*f.A*f.R) (by positivity),up_const (20*f.R) (by positivity),
    up_const (2*turnFactor*f.R) (by positivity),
    up_const (2*Setting.d*(4*f.R*f.A + 4*f.R)) (by positivity)]
    with v h k e t i r s l z hz
  obtain ⟨hd,_,hb,_,_,_⟩ := exponents n hz
  have hv := h.pos
  refine ⟨hk.le,by positivity,by positivity,h.le h.u1 (h.down _) (by norm_num),
    h.le (h.up _) (h.down _) (by norm_num),h.le h.u1 (h.down 0.40) (by norm_num),
    by positivity,one_le_mul_of_one_le_of_one_le f.rp h.large.le,turn,
    h.le k (h.down _) (by norm_num),h.le k (h.dm (h.down _) (h.down 0.40)) (by linarith),
    h.le (h.up _) (h.down _) (by linarith),h.le e (h.ds (h.down _)) (by linarith),
    h.le (h.um t (h.up 0.40)) (h.down _) (by norm_num),?_,?_,?_,?_,
    f.turnK,f.shortK,f.farK,f.nearK⟩
  · rw [← mul_assoc]; exact h.le (h.um i h.high) (h.down _) (by norm_num)
  · rw [← mul_assoc]; exact h.le (h.um r h.high) (h.down _) (by norm_num)
  · rw [← mul_assoc]; exact h.le (h.um s h.high) (h.down _) (by norm_num)
  · convert h.le (h.um l h.high) (h.down 1.02) (by norm_num) using 1
    ring

end Fixed
end SixSeven.Flight
