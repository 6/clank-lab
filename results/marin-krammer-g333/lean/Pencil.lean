import Covariance
import Mathlib.Tactic.Abel

/- Holonomy relations in the original nine columns. -/
namespace Marin.Paths
open Explicit (Ix Mat)
open Rigidity
noncomputable section
set_option maxHeartbeats 1600000

lemma third_swap : ∀ p q : Mirror, conj p q = conj q p := by decide
lemma third_back : ∀ p q : Mirror, conj p (conj p q) = q := by decide
lemma third_self : ∀ p : Mirror, conj p p = p := by decide

lemma third_cycle (p q : Mirror) : conj q (conj p q) = p := by
  rw [third_swap p q, third_back]

lemma third_dist {p q : Mirror} (h : p ≠ q) : conj p q ≠ p ∧ conj p q ≠ q := by
  constructor
  · intro e
    exact h (by simpa only [third_back, third_self] using (congrArg (conj p) e).symm)
  · intro e
    exact h (by simpa only [third_cycle, third_self] using congrArg (conj q) e)

private def basisM (p : Mirror) : Vec ℂ := e (Labels.lookup p)
private def opM (m : ℂ) (p : Mirror) := Matrix.toLin' (residues m p)

private lemma own (m : ℂ) (p : Mirror) :
    opM m p (basisM p) = m • basisM p := by
  unfold opM basisM
  rw [residue_col,show mirror (Labels.lookup p) = p from Labels.labels.right_inv p,if_pos rfl]

private lemma awayColumn (m : ℂ) {p x : Mirror} (h : x ≠ p) :
    opM m p (basisM x) = basisM (conj p x) - basisM p := by
  unfold opM basisM
  rw [residue_col,show mirror (Labels.lookup x) = x from Labels.labels.right_inv x,if_neg h]

/-- On the line the sum acts by m. Off it, reflection at p exchanges
the q and t contributions, where t is the third point. -/
private lemma column (m : ℂ) {p q t : Mirror} (hpq : p ≠ q) (ht : conj p q = t)
    (x : Mirror) :
    opM m p ((opM m q + opM m t) (basisM x)) =
      (opM m q + opM m t) (opM m p (basisM x)) := by
  have hd := third_dist hpq
  rw [ht] at hd
  obtain ⟨htp,htq⟩ := hd
  have pt : conj p t = q := by rw [← ht, third_back]
  have qt : conj q t = p := by rw [← ht, third_cycle]
  have qp := (third_swap q p).trans ht
  have tp := (third_swap t p).trans pt
  have tq := (third_swap t q).trans qt
  have atP : (opM m q + opM m t) (basisM p) = 0 := by
    rw [LinearMap.add_apply,awayColumn m hpq,awayColumn m htp.symm,qp,tp]
    abel
  by_cases xp : x = p
  · rw [xp,atP,own,map_smul,atP,smul_zero,map_zero]
  rw [awayColumn m xp,map_sub,atP,sub_zero,LinearMap.add_apply,LinearMap.add_apply]
  by_cases xq : x = q
  · rw [xq,ht,own,awayColumn m htq.symm,tq,map_add,map_smul,map_sub,awayColumn m hpq.symm,
      own,awayColumn m htp,awayColumn m htq,own,ht,pt,qt,smul_sub]
    abel
  by_cases xt : x = t
  · rw [xt,pt,awayColumn m htq,own,qt,map_add,map_smul,map_sub,own,awayColumn m hpq.symm,
      awayColumn m htp,own,awayColumn m htq.symm,ht,pt,tq,smul_sub]
    abel
  have avoid (a b : Mirror) (h : conj a b ≠ x) : conj a x ≠ b := by
    intro e
    exact h (by rw [← e,third_back])
  have c₁ := avoid q p (qp.symm ▸ Ne.symm xt)
  have c₂ := avoid t p (tp.symm ▸ Ne.symm xq)
  have c₃ := avoid p q (ht.symm ▸ Ne.symm xt)
  have c₄ := avoid p t (pt.symm ▸ Ne.symm xq)
  have flip : ∀ a b x : Mirror, conj a (conj b x) = conj (conj a b) (conj a x) :=
    by decide +kernel
  rw [awayColumn m xq,awayColumn m xt,map_add,map_sub,map_sub,awayColumn m c₁,awayColumn m c₂,
    awayColumn m hpq.symm,awayColumn m htp,awayColumn m c₃,awayColumn m c₄,flip p q,flip p t,ht,pt]
  abel

/-- The affine line through distinct p,q consists of p,q and 2p−q.
The identity with multiplicity also holds on the diagonal. -/
theorem pencil_commute (m : ℂ) (p q : Mirror) :
    Commute (residues m p) (residues m p + residues m q + residues m (conj p q)) := by
  rw [add_assoc]
  refine (Commute.refl _).add_right ?_
  by_cases h : p = q
  · rw [h,third_self]
    exact (Commute.refl _).add_right (Commute.refl _)
  unfold Commute SemiconjBy
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,map_add]
  apply (Pi.basisFun ℂ Ix).ext
  intro j
  have hj : Pi.basisFun ℂ Ix j = basisM (mirror (slot j)) := by
    rw [basisM,show Labels.lookup (mirror (slot j)) = slot j from Labels.labels.left_inv _,
      Pi.basisFun_apply,e,show idx (slot j) = j from numbering.left_inv j]
  rw [hj]
  exact column m h rfl _

#print axioms pencil_commute
end
end Marin.Paths
