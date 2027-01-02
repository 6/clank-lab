import Flight.Turn
import Flight.Acceleration
import Common.Transfer

/-! # Collapse of the bound binary

An exterior vertex and the third particle are singletons. The remaining
vertex is the binary center. The residual uses the exact mass dipole
cancellation of NBody.PairMass in both directions of each interaction. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
abbrev Node := d.Exterior ⊕ Bool

def nodeMass : Node d → ℝ
  | .inl i => m i
  | .inr true => m d.k
  | .inr false => (d.mx hm).total
variable [Setting]

lemma nodeMass_pos (i : Node d) : 0 < nodeMass d hm i := by
  rcases i with i|(_|_)
  · exact hm i
  · exact (d.mx hm).total_pos
  · exact hm d.k

/-- Coefficient in the decomposition cm + offset times y. -/
def arm : Node d → ℝ
  | .inl _ => 0
  | .inr true => -(d.my hm).r
  | .inr false => -(d.my hm).l

lemma arm_le (i : Node d) : |arm d hm i| ≤ 1 := by
  have hl (p : PairMass) : p.a/p.total ≤ 1 ∧ p.b/p.total ≤ 1 :=
    ⟨(div_le_one p.total_pos).mpr (le_add_of_nonneg_right p.hb.le),
      (div_le_one p.total_pos).mpr (le_add_of_nonneg_left p.ha.le)⟩
  rcases i with i|(_|_)
  · simp [arm]
  · rw [arm,abs_neg,PairMass.l,abs_of_pos (div_pos (d.my hm).hb (d.my hm).total_pos)]
    exact (hl _).2
  · rw [arm,PairMass.r,neg_neg,abs_of_pos (div_pos (d.my hm).ha (d.my hm).total_pos)]
    exact (hl _).1

def node (q : Config (Fin n)) : Node d → Space
  | .inl i => q i
  | .inr true => q d.k
  | .inr false => d.g hm q

lemma node_deriv {q : ℝ → Config (Fin n)} {u : Config (Fin n)} {t : ℝ}
    (hq : HasDerivAt q u t) (i : Node d) :
    HasDerivAt (fun r => node d hm (q r) i) (node d hm u i) t := by
  have hp := hasDerivAt_pi.mp hq
  rcases i with i|(_|_)
  · exact hp i
  · exact (d.mx hm).center_deriv (hp d.i) (hp d.j)
  · exact hp d.k

lemma node_eq (q : Config (Fin n)) (i : Node d) (hi : ¬exterior i) :
    node d hm q i = d.cm hm q + arm d hm i • d.y hm q := by
  rcases i with i|(_|_)
  · exact False.elim (hi trivial)
  · simp [node,Triple.cm,PairMass.center,arm,Triple.y]
  · rw [node,Triple.cm,PairMass.right_center,arm,Triple.y,neg_smul,add_neg_cancel_right]

def defect (q : Config (Fin n)) (i j : Node d) : Space :=
  if i = j then 0
  else if i = .inr false then (nodeMass d hm j/(d.mx hm).total) •
    (d.mx hm).residual (d.x q) (node d hm q j - d.g hm q)
  else if j = .inr false then -(d.mx hm).residual (d.x q) (node d hm q i - d.g hm q)
  else 0

lemma received (p : PairMass) (x y z : Space) :
    p.total • grav (p.center x y-z) - p.residual (y-x) (z-p.center x y) =
    p.a • grav (x-z) + p.b • grav (y-z) := by
  rw [PairMass.residual,p.particle_one,p.particle_two,← neg_sub z (p.center x y),
    ← neg_sub z x,← neg_sub z y,grav_neg,grav_neg,grav_neg,PairMass.total]
  module

lemma averaged (p : PairMass) (x y z : Space) (w : ℝ) :
    w • grav (z-p.center x y) + (w/p.total) • p.residual (y-x) (z-p.center x y) =
    p.center (w • grav (z-x)) (w • grav (z-y)) := by
  apply smul_right_injective Space p.total_pos.ne'
  dsimp only
  rw [p.momentum,smul_add,smul_smul p.total (w/_),mul_div_cancel₀ _ p.total_pos.ne',
    PairMass.residual,p.particle_one,p.particle_two,PairMass.total]
  module

lemma force_g (q : Config (Fin n)) :
    d.g hm (force m q) = (d.mx hm).center
      (m d.k • grav (q d.k-q d.i) + ∑ l : d.Exterior, m l • grav (q l-q d.i))
      (m d.k • grav (q d.k-q d.j) + ∑ l : d.Exterior, m l • grav (q l-q d.j)) := by
  rw [binary_accel,Triple.g,force,force,field,field,d.split_sum,d.split_sum]
  simp [minusPair,d.hik.symm,d.hjk.symm,show ∀ l : d.Exterior, (l:Fin n) ≠ d.i from fun l => l.2.1,
    show ∀ l : d.Exterior, (l:Fin n) ≠ d.j from fun l => l.2.2.1]

lemma node_accel (q : Config (Fin n)) (i : Node d) :
    node d hm (force m q) i =
      force (nodeMass d hm) (node d hm q) i + ∑ j, defect d hm q i j := by
  simp only [force,field,← Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  rcases i with i|(_|_)
  · rw [node,force,field,d.split_sum]
    simp only [defect,Sum.inl_ne_inr,Sum.inr.injEq,Bool.true_eq_false,↓reduceIte,ite_self,add_zero,nodeMass,node,
      Triple.g,Triple.x,←sub_eq_add_neg,received,Triple.mx,massesAt]
    abel
  · change d.g hm (force m q) = _
    rw [force_g]
    simp only [defect,Sum.inr_ne_inl,Sum.inr.injEq,Bool.false_eq_true,↓reduceIte,
      nodeMass,node,sub_self,grav_zero,smul_zero,add_zero,Triple.g,Triple.x,averaged]
    simp only [PairMass.center,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum]
    module
  · rw [node,force,field,d.split_sum]
    simp only [defect,Sum.inr_ne_inl,Sum.inr.injEq,Bool.true_eq_false,↓reduceIte,nodeMass,node,sub_self,
      grav_zero,smul_zero,add_zero,zero_add,Triple.g,Triple.x,←sub_eq_add_neg,received,Triple.mx,massesAt]
    abel

end SixSeven.Flight
