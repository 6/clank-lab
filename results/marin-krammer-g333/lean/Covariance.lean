import ArcFlow
import Marking

/- Reflection of the form, residue and flow. -/
namespace Marin.Paths
open Explicit (Ix Mat)
open Rigidity
noncomputable section
set_option maxHeartbeats 2000000

variable (r : Root) (m : ℂ)

lemma form_scale (i : Fin 4) (a : Mirror) :
    ∃ c : ℂ, ∀ x, form r (conj (gen i) a) (reflect r i x) = c * form r a x := by
  have neg (j) : phase r (-j) = (phase r j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← phases,neg_add_cancel]; rfl
  have g : ∀ k, gen (Fin.succ k) = (1,k) := by decide
  have two : ∀ j : Fin 3, 2*j = -j := by decide
  obtain ⟨k,j⟩ := a
  induction i using Fin.cases <;> fin_cases k
  refine ⟨-phase r (-j),fun x => ?_⟩
  rotate_left
  refine ⟨1,fun x => ?_⟩
  rotate_left
  refine ⟨1,fun x => ?_⟩
  rotate_left
  refine ⟨1,fun x => ?_⟩
  rotate_left
  rename_i b
  refine ⟨-phase r (b-j),fun x => ?_⟩
  rotate_left
  refine ⟨1,fun x => ?_⟩
  all_goals
    simp +decide [g,show gen 0 = (0,0) by rfl,conj,form,reflect,actV,two,
      sub_eq_add_neg,phases,neg,phase_ne]
  all_goals field_simp [phase_ne]; ring_nf
  simp [phase_cube]

def flipM (i : Fin 4) : Mirror ≃ Mirror :=
  Function.Involutive.toPerm (conj (gen i))
    ((show ∀ i a, conj (gen i) (conj (gen i) a) = a by decide) i)

lemma arc_reflect {x y : X} {p : Path x y} {L} (h : Arc r p L) (i : Fin 4) :
    Arc r (p.map (reflect r i).continuous) (L ∘ flipM i) := by
  intro a
  obtain ⟨c,hc⟩ := form_scale r i (flipM i a)
  have e : conj (gen i) (flipM i a) = a := (flipM i).left_inv a
  rw [e] at hc
  obtain ⟨l,f,hf,d⟩ := h (flipM i a)
  refine ⟨l,fun t => c*f t,fun t => ?_,fun t ht => ?_⟩
  · dsimp only; rw [hf]; exact (hc _).symm
  · rw [Function.comp_apply,mul_left_comm]
    exact (d t ht).const_mul _

lemma residue_col (p : Mirror) (a : Rigidity.Slot) :
    Matrix.toLin' (residues m p) (e a) =
      if mirror a = p then m • e (Labels.lookup p)
      else e (Labels.lookup (conj p (mirror a))) - e (Labels.lookup p) := by
  have one : ∀ x p : Mirror, (Finset.univ.filter (fun y => conj y x = p)).card = 1 := by
    decide +kernel
  rw [e,Matrix.toLin'_apply,Matrix.mulVec_single,show MulOpposite.op (1 : ℂ) = 1 from rfl,one_smul]
  ext j
  simp only [residues,Matrix.transpose_apply,Matrix.of_apply,show slot (idx a) = a from numbering.right_inv a,one,
    Nat.cast_one,one_mul]
  split_ifs <;> rfl

lemma residue_equiv (i : Fin 4) (p : Mirror) :
    residues m p * permutation ℂ i = permutation ℂ i * residues m (flipM i p) := by
  have lu : ∀ i p, Labels.permute i (Labels.lookup (flipM i p)) = Labels.lookup p := by decide
  have test : ∀ i a p, conj (gen i) a = p ↔ a = flipM i p := by decide
  have key : ∀ i a p, Labels.permute i (Labels.lookup (conj (flipM i p) a)) =
      Labels.lookup (conj p (conj (gen i) a)) := by decide +kernel
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply (Pi.basisFun ℂ Ix).ext
  intro j
  have h : Pi.basisFun ℂ Ix j = e (slot j) := by
    rw [Pi.basisFun_apply, e, show idx (slot j) = j from numbering.left_inv j]
  simp only [h,LinearMap.comp_apply,perm_col,residue_col,Labels.action,test]
  split_ifs <;> simp only [map_smul,map_sub,perm_col,lu,key]

lemma rate_sum (L t) : rate (residues m) L t = ∑ a, (L a t / unitH) • residues m a := by
  ext
  simp [rate,Matrix.sum_apply]

lemma flow_equiv {x y : X} {p : Path x y} {L} (h : Arc r p L) (i : Fin 4) :
    flow (rate (residues m) L) 1 * permutation _ i =
      permutation _ i * flow (rate (residues m) (L ∘ flipM i)) 1 := by
  have e : (PowerSeries.C ℂ).mapMatrix (permutation ℂ i) = permutation _ i := by
    apply Matrix.ext; intro a b
    simp only [permutation,e,Pi.single_apply,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    split <;> simp
  rw [← e]
  apply intertwine_flow (continuous_rate r _ h) (continuous_rate r _ (arc_reflect r h i))
  intro t _
  rw [rate_sum,rate_sum,Finset.sum_mul,Finset.mul_sum,← Equiv.sum_comp (flipM i)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Function.comp_apply,Matrix.smul_mul,Matrix.mul_smul,residue_equiv,
    show flipM i (flipM i a) = a from (flipM i).left_inv a]

#print axioms flow_equiv
end
end Marin.Paths
