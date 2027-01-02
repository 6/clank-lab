import Flight.Nodes

/-! # Separate the Kepler term from all O and F interactions -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped Classical

variable {ι : Type} [Setting]

def pull (M : ι ⊕ Bool → ℝ) (x : ι ⊕ Bool → Space) (i j : ι ⊕ Bool) : Space :=
  if link i j then M j • grav (x j - x i) else 0

def drag [Fintype ι] (M : ι ⊕ Bool → ℝ) (x : ι ⊕ Bool → Space) (i : ι ⊕ Bool) :=
  ∑ j, pull M x i j

variable {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma remove_mutual (q : Config (Fin n)) (i : Node d) :
    force (nodeMass d hm) (node d hm q) i =
      drag (nodeMass d hm) (node d hm q) i +
      arm d hm i • (-(d.my hm).total • grav (d.y hm q)) := by
  unfold drag force field
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool]
  have he (j : d.Exterior) : pull (nodeMass d hm) (node d hm q) i (.inl j) =
      nodeMass d hm (.inl j) • grav (node d hm q (.inl j)-node d hm q i) := by
    by_cases h : i = .inl j
    · subst i; simp [pull,link,grav_zero]
    simp [pull,link,h,exterior]
  simp_rw [he]
  rw [add_assoc]
  congr 1
  have hl (p : PairMass) : p.l*p.total = p.b := div_mul_cancel₀ _ p.total_pos.ne'
  have hr (p : PairMass) : p.r*p.total = -p.a := by
    rw [PairMass.r,neg_mul,div_mul_cancel₀ _ p.total_pos.ne']
  rcases i with i|(_|_)
  · simp [arm,pull,link,exterior]
  · simp only [pull,link,exterior,or_self,and_false, ↓reduceIte,
      nodeMass,node,arm,sub_self,grav_zero,smul_zero,add_zero,zero_add,smul_smul,
      neg_mul_neg,hl,Triple.y]
    rfl
  · simp only [pull,link,exterior,or_self,and_false,↓reduceIte,
      nodeMass,node,arm,sub_self,grav_zero,smul_zero,add_zero,zero_add,smul_smul,
      neg_mul_neg,hr,Triple.y]
    rw [← neg_sub (q d.k),grav_neg,smul_neg,neg_smul]
    rfl

def remainderF (q : Config (Fin n)) (Y : Space) (i : Node d) :=
  (∑ j, defect d hm q i j) + arm d hm i • (-(d.my hm).total •
    (grav (d.y hm q) - grav Y))

def corrected (u : Config (Fin n)) (D : Space) (i : Node d) :=
  node d hm u i + arm d hm i • D

lemma corrected_deriv {q u : ℝ → Config (Fin n)} {Y U : ℝ → Space}
    {I : Set ℝ} {t : ℝ} (hr : Regular m q u I) (ht : t ∈ I)
    (hU : HasDerivAt U (-(d.my hm).total • grav (Y t)) t) (V : Space) (i : Node d) :
    HasDerivAt (fun r => corrected d hm (u r) (V - U r) i)
      (drag (nodeMass d hm) (node d hm (q t)) i + remainderF d hm (q t) (Y t) i) t := by
  refine ((node_deriv d hm (hr.velocity t ht) i).add
    (((hasDerivAt_const t V).sub hU).const_smul (arm d hm i))).congr_deriv ?_
  rw [node_accel,remove_mutual,remainderF]
  module

lemma corrected_position {q : ℝ → Config (Fin n)} {u : Config (Fin n)}
    {Y : ℝ → Space} {U : Space} {t : ℝ}
    (hr : HasDerivAt q u t) (hY : HasDerivAt Y U t) (V : Space) (i : Node d) :
    HasDerivAt (fun r => corrected d hm (q r) (Y 0 + r • V - Y r) i)
      (corrected d hm u (V - U) i) t := by
  have hd : HasDerivAt (fun r : ℝ => r • V) V t := by
    simpa using (hasDerivAt_id' t).smul_const V
  exact (node_deriv d hm hr i).add (((hd.const_add (Y 0)).sub hY).const_smul (arm d hm i))

end SixSeven.Flight
