import BMR
import FiniteSheets
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/- Two covers used to lift a null homotopy. -/
namespace Marin.Paths
open Set Topology Filter
noncomputable section
set_option maxHeartbeats 1000000

abbrev Punct := {z : ℂ // z ≠ 0}
def third : C(Punct,Punct) :=
  ⟨fun z => ⟨z.val^3,pow_ne_zero _ z.property⟩,by fun_prop⟩

theorem thirdCover : IsCoveringMap third := by
  have sur : Function.Surjective third := by
    intro z
    refine ⟨⟨Complex.exp (Complex.log z.val / 3),Complex.exp_ne_zero _⟩,Subtype.ext ?_⟩
    change Complex.exp _ ^ 3 = z.val
    rw [← Complex.exp_nat_mul,show ((3:ℕ):ℂ) * (Complex.log z.val / 3) =
      Complex.log z.val by push_cast; ring,Complex.exp_log z.property]
  have op : IsOpenMap third := by
    refine isOpenMap_iff_nhds_le.mpr fun z => ?_
    have e : IsOpenEmbedding (Subtype.val : Punct → ℂ) := (show IsOpen {z : ℂ | z ≠ 0} from isOpen_ne_fun continuous_id
      continuous_const).isOpenEmbedding_subtypeVal
    have h := (hasStrictDerivAt_pow 3 z.val).map_nhds_eq (by
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ z.property))
    have a : Filter.map (Subtype.val : Punct → ℂ) (𝓝 (third z)) ≤
        Filter.map (Subtype.val : Punct → ℂ) (Filter.map third (𝓝 z)) := by
      rw [e.map_nhds_eq,Filter.map_map]
      change 𝓝 (z.val^3) ≤ Filter.map ((fun w : ℂ => w^3) ∘ Subtype.val) (𝓝 z)
      rw [← Filter.map_map,e.map_nhds_eq,h]
    exact (Filter.map_le_map_iff Subtype.val_injective).mp a
  let a (l : Fin 3) : C(Punct,Punct) :=
    ⟨fun z => ⟨phase cubic l * z.val,mul_ne_zero (phase_ne _ _) z.property⟩,by fun_prop⟩
  apply finiteSheets third sur op a 0
  · intro z
    exact Subtype.ext (one_mul _)
  · intro l
    refine ⟨⟨fun z => ⟨(phase cubic l)⁻¹ * z.val,
      mul_ne_zero (inv_ne_zero (phase_ne _ _)) z.property⟩,by fun_prop⟩,?_,?_⟩
    · intro z
      exact Subtype.ext (inv_mul_cancel_left₀ (phase_ne _ _) _)
    · intro z
      exact Subtype.ext (mul_inv_cancel_left₀ (phase_ne _ _) _)
  · intro x y
    rw [Subtype.ext_iff,eq_comm]
    change y.val^3 = x.val^3 ↔ _
    rw [roots cubic]
    exact exists_congr fun l => by rw [Subtype.ext_iff,eq_comm]; rfl
  · intro x l m h
    exact faithful_phase cubic (mul_right_cancel₀ x.property (congrArg Subtype.val h))

def point (x : Conf) : Fin 4 → ℂ := ![x.val.1,x.val.2.1,x.val.2.2.1,x.val.2.2.2]

lemma point_inj (x : Conf) : Function.Injective (point x) := by
  rcases x.property with ⟨a,b,c,d,e,f⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [point,a,b,c,d,e,f,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]

lemma point_ext {x y : Conf} (h : ∀ i, point x i = point y i) : x = y :=
  Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3))))

lemma point_range (x : Conf) : range (point x) = forgetOrder x.val := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [point,forgetOrder]
  · rintro (h|h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩

def permuteFour (g : Equiv.Perm (Fin 4)) : C(Conf,Conf) := by
  have cont (i) : Continuous (fun x => point x i) := by
    fin_cases i <;> simp [point] <;> fun_prop
  refine ⟨fun x => ⟨(point x (g 0),point x (g 1),point x (g 2),point x (g 3)),?_⟩,
    ?_⟩
  · simp [fourDistinct,(point_inj x).eq_iff]
  · apply Continuous.subtype_mk
    exact (cont _).prodMk ((cont _).prodMk ((cont _).prodMk (cont _)))

lemma point_perm (g x i) : point (permuteFour g x) i = point x (g i) := by
  fin_cases i <;> rfl

lemma perm_fiber (x y : Conf) :
    unorderedMap x = unorderedMap y ↔ ∃ g, permuteFour g x = y := by
  change Quotient.mk unordered x = Quotient.mk unordered y ↔ _
  rw [Quotient.eq]
  change forgetOrder x.val = forgetOrder y.val ↔ _
  rw [← point_range,← point_range]
  constructor
  · intro h
    have ex (i) : ∃ j, point x j = point y i := by
      change point y i ∈ range (point x)
      rw [h]; exact mem_range_self i
    choose f hf using ex
    have inj : Function.Injective f := by
      intro i j ij
      apply point_inj y
      rw [← hf,← hf,ij]
    exact ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
      point_ext fun i => (point_perm _ _ i).trans (hf i)⟩
  · rintro ⟨g,rfl⟩
    rw [show point (permuteFour g x) = point x ∘ g from funext (point_perm g x)]
    exact (g.surjective.range_comp _).symm

theorem unorderedCover : IsCoveringMap unorderedMap := by
  have op : IsOpenMap unorderedMap := by
    intro U h
    have q : IsQuotientMap unorderedMap := isQuotientMap_quotient_mk'
    refine (congrArg (fun t => @IsOpen _ t (unorderedMap '' U)) q.eq_coinduced).mpr (show IsOpen (unorderedMap ⁻¹' (unorderedMap '' U)) from ?_)
    have e : unorderedMap ⁻¹' (unorderedMap '' U) = ⋃ g, permuteFour g ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,hxy⟩
        obtain ⟨g,rfl⟩ := (perm_fiber x y).mp hxy.symm
        exact mem_iUnion.mpr ⟨g,hy⟩
      · intro hx
        obtain ⟨g,hg⟩ := mem_iUnion.mp hx
        exact ⟨_,hg,((perm_fiber _ _).mpr ⟨g,rfl⟩).symm⟩
    rw [e]
    exact isOpen_iUnion fun g => h.preimage (permuteFour g).continuous
  apply finiteSheets unorderedMap (fun z => Quotient.exists_rep z) op permuteFour
    (Equiv.refl _) _ _ perm_fiber
  · intro x g h eq
    apply Equiv.ext
    intro i
    change permuteFour g x = permuteFour h x at eq
    apply point_inj x
    rw [← point_perm,← point_perm,eq]
  · intro x
    exact point_ext (point_perm _ x)
  · intro g
    refine ⟨permuteFour g.symm,?_,?_⟩ <;> intro x <;> apply point_ext <;>
      intro i <;> simp only [point_perm,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

#print axioms thirdCover
#print axioms unorderedCover
end
end Marin.Paths
