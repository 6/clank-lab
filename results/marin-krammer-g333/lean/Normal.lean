import Orientation
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.NormedSpace.Connected

/- Move normal S discs without crossing another mirror. -/
namespace Marin.Paths
open Set Complex Rigidity
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1300000
variable (r : Root)

def normal (d : V) (z : ℂ) : V := (d.1,d.2.1-d.2.2*z,d.2.1+d.2.2*z)
def std : V := (0,2,1)
def offS (x : V) := ∀ p, p ≠ gen 0 → hyperplane r p x ≠ 0
def clean : Set V := {d | d.2.2 ≠ 0 ∧ offS r (normal d 0)}
def good : Set V := {d | d.2.2 ≠ 0 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → offS r (normal d z)}

lemma safe_normal {d} (h : d ∈ good r) {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : z ≠ 0) :
    Regular (normal d z) := by
  rw [complement r]
  intro p
  by_cases e : p = gen 0
  · subst p
    change d.2.1 + d.2.2*z - phase r 0 * (d.2.1-d.2.2*z) ≠ 0
    rw [show phase r 0 = 1 by simp [phase],one_mul,show
      d.2.1+d.2.2*z-(d.2.1-d.2.2*z) = 2*(d.2.2*z) by ring]
    exact mul_ne_zero two_ne_zero (mul_ne_zero h.1 hn)
  exact h.2 z hz p e

lemma standard : std ∈ good r := by
  refine ⟨one_ne_zero,fun z hz p hp => ?_⟩
  rw [show normal std z = disc r 0 z by simp [normal,std,disc]]
  by_cases e : z = 0
  · subst z; exact mt (at_center r 0 p).mp hp
  exact (complement r _).mp (punctured r 0 z hz e) p

lemma clean_of_good {d} (h : d ∈ good r) : d ∈ clean r := ⟨h.1,h.2 0 (by simp)⟩

def mix (a b : V) (z : ℂ) : V := a + z • (b-a)

lemma affine_bad {a b : V} (ha : a ∈ clean r) :
    {z | mix a b z ∉ clean r}.Finite := by
  let L (p : Mirror) (d : V) :=
    if p = gen 0 then d.2.2 else hyperplane r p (normal d 0)
  have ok (p) : L p a ≠ 0 := by
    unfold L; split_ifs with h
    · exact ha.1
    exact ha.2 p h
  have lin (p z) : L p (mix a b z) = L p a + z * (L p b - L p a) := by
    simp only [L,hyperplane,normal,mix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    split_ifs <;> ring
  have fin : (⋃ p, {z | L p (mix a b z) = 0}).Finite := by
    apply finite_iUnion
    intro p
    apply Set.Subsingleton.finite
    intro x hx y hy
    change L p (mix a b x) = 0 at hx
    change L p (mix a b y) = 0 at hy
    rw [lin] at hx hy
    have nz : L p b - L p a ≠ 0 := by
      intro e; rw [e,mul_zero,add_zero] at hx; exact ok p hx
    exact mul_right_cancel₀ nz (add_left_cancel (hx.trans hy.symm))
  apply fin.subset
  intro z hz
  by_contra he
  have h (p) : L p (mix a b z) ≠ 0 := fun e => he (mem_iUnion.mpr ⟨p,e⟩)
  exact hz ⟨by simpa [L] using h (gen 0),fun p hp => by simpa [L,hp] using h p⟩

lemma connect {a b} (ha : a ∈ clean r) (hb : b ∈ clean r) : JoinedIn (clean r) a b := by
  have path := (affine_bad r (b := b) ha).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨p,hp⟩ := path.joinedIn 0 (by simp [mix,ha]) 1 (by simp [mix,hb])
  refine ⟨⟨⟨fun t => mix a b (p t),by unfold mix; fun_prop⟩,by simp [mix],by simp [mix]⟩,?_⟩
  exact fun t => not_not.mp (hp t)

def shrink (d : V) (s : ℝ) : V := (d.1,d.2.1,d.2.2 * s)

lemma shrink_eq (d s z) : normal (shrink d s) z = normal d (s*z) := by
  simp [normal,shrink,mul_assoc]

lemma radial {d} (h : d ∈ good r) {s : ℝ} (hs : 0 < s) (le : s ≤ 1) :
    JoinedIn (good r) d (shrink d s) := by
  let l (t : I) := 1 - (1-s)*t.val
  refine ⟨⟨⟨fun t => shrink d (l t),by unfold shrink l; fun_prop⟩,by simp [l,shrink],
    by simp [l]⟩,fun t => ?_⟩
  have h₁ : 0 < l t := by unfold l; nlinarith [t.property.2]
  have h₂ : l t ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr le) t.property.1)
  change shrink d (l t) ∈ good r
  refine ⟨mul_ne_zero h.1 (ofReal_ne_zero.mpr h₁.ne'),fun z hz => ?_⟩
  rw [shrink_eq]
  apply h.2
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos h₁]
  exact mul_le_one₀ h₂ (norm_nonneg _) hz

lemma open_offS : IsOpen {x | offS r x} := by
  simp only [offS,setOf_forall]
  refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_ne_fun (by unfold hyperplane; split_ifs <;> fun_prop) continuous_const

theorem normal_join {d} (h : d ∈ good r) : JoinedIn (good r) d std := by
  obtain ⟨p,hp⟩ := connect r (clean_of_good r h) (clean_of_good r (standard r))
  let f (u : I × ℂ) := normal (p u.1) u.2
  have cont : Continuous f := by unfold f normal; fun_prop
  have sub : univ ×ˢ ({0} : Set ℂ) ⊆ f ⁻¹' {x | offS r x} := by
    rintro ⟨t,z⟩ ⟨_,e : z = 0⟩
    subst z; exact (hp t).2
  obtain ⟨U,W,_,op,hU,hW,H⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    ((open_offS r).preimage cont) sub
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp op 0 (hW (mem_singleton 0))
  let s := min 1 (ε/2)
  have sp : 0 < s := lt_min zero_lt_one (by linarith)
  have le : s ≤ 1 := min_le_left _ _
  refine (radial r h sp le).trans (JoinedIn.trans ?_ (radial r (standard r) sp le).symm)
  refine ⟨⟨⟨fun t => shrink (p t) s,by unfold shrink; fun_prop⟩,by simp,by simp⟩,fun t => ?_⟩
  change shrink (p t) s ∈ good r
  refine ⟨mul_ne_zero (hp t).1 (ofReal_ne_zero.mpr sp.ne'),fun z hz => ?_⟩
  rw [shrink_eq]
  apply H (a := (t,s*z))
  refine ⟨hU (mem_univ _),ball ?_⟩
  change dist ((s:ℂ)*z) 0 < ε
  rw [dist_zero_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos sp]
  exact lt_of_le_of_lt (mul_le_of_le_one_right sp.le hz)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))

#print axioms normal_join
end
end Marin.Paths
