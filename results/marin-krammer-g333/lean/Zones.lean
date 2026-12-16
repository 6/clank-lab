import Middle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/- Order the imaginary parts only where real parts tie.
   Each such open chart contracts onto a vertical configuration. -/
namespace Marin.Paths.Diagram
open Complex hiding I
open scoped unitInterval
noncomputable section
abbrev Perm := Equiv.Perm (Fin 4)

def zone (w : Perm) : Set Conf :=
  {x | ∀ i j, w i < w j →
    (point x i).re ≠ (point x j).re ∨ (point x i).im < (point x j).im}

lemma cont_point (i : Fin 4) : Continuous (fun x => point x i) := by
  fin_cases i <;> simp [point] <;> fun_prop

lemma zone_open (w : Perm) : IsOpen (zone w) := by
  unfold zone
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact (isOpen_ne_fun (continuous_re.comp (cont_point i)) (continuous_re.comp (cont_point j))).union
    (isOpen_lt (continuous_im.comp (cont_point i)) (continuous_im.comp (cont_point j)))

def ranks (v : Fin 4 → ℝ) : Perm := (Tuple.sort v)⁻¹

lemma ranked {v : Fin 4 → ℝ} {i j} (h : ranks v i ≤ ranks v j) : v i ≤ v j := by
  simpa [ranks] using Tuple.monotone_sort v h

lemma zone_cover (x : Conf) : ∃ w, x ∈ zone w := by
  refine ⟨ranks (fun i => (point x i).im),?_⟩
  intro i j h
  refine or_iff_not_imp_left.mpr fun e => lt_of_le_of_ne (ranked h.le) ?_
  intro f
  exact h.ne (congrArg _ (point_inj x (Complex.ext (not_not.mp e) f)))

def tuple (v : Fin 4 → ℂ) := (v 0,v 1,v 2,v 3)

lemma pack {w : Perm} {v : Fin 4 → ℂ} (h : ∀ i j, w i < w j →
    (v i).re ≠ (v j).re ∨ (v i).im < (v j).im) : fourDistinct (tuple v) := by
  have p (i j) (lt : w i < w j) : v i ≠ v j := by
    intro e
    simpa [e] using h i j lt
  have f : Function.Injective v := by
    intro i j e
    exact w.injective (le_antisymm (not_lt.mp fun h => p j i h e.symm)
      (not_lt.mp fun h => p i j h e))
  simp [fourDistinct,tuple,f.eq_iff]

lemma at_tuple (v : Fin 4 → ℂ) (h : fourDistinct (tuple v)) :
    point ⟨tuple v,h⟩ = v := by
  funext i; fin_cases i <;> rfl

def vertical (w : Perm) (i : Fin 4) : ℂ := ((w i).val:ℂ)*Complex.I

lemma vertical_lt {w : Perm} {i j} (h : w i < w j) :
    (vertical w i).im < (vertical w j).im := by
  simp [vertical]
  exact h

def slide (w : Perm) (x : Conf) (t : I) (i : Fin 4) : ℂ :=
  (1-t.val) • point x i + t.val • vertical w i

lemma slide_ok {w : Perm} {x : Conf} (hx : x ∈ zone w) (t : I) (i j) (h : w i < w j) :
    (slide w x t i).re ≠ (slide w x t j).re ∨
    (slide w x t i).im < (slide w x t j).im := by
  by_cases e : t.val = 1
  · right
    simpa [slide,e] using vertical_lt h
  have a := sub_pos.mpr (lt_of_le_of_ne t.property.2 e)
  rcases hx i j h with r|r
  · left
    simpa [slide,vertical,a.ne'] using (mul_right_injective₀ a.ne').ne r
  · right
    simp only [slide,add_im,smul_im,smul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left r a)
      (mul_le_mul_of_nonneg_left (vertical_lt h).le t.property.1)

instance zone_contract (w : Perm) : ContractibleSpace (zone w) := by
  let ctr : zone w :=
    ⟨⟨_,pack (v := vertical w) (w := w) fun _ _ h => Or.inr (vertical_lt h)⟩,by
      intro i j h
      rw [at_tuple]
      exact Or.inr (vertical_lt h)⟩
  let f : C(I × zone w,zone w) :=
    ⟨fun z => ⟨⟨_,pack (slide_ok z.2.property z.1)⟩,by
      intro i j h
      rw [at_tuple]
      exact slide_ok z.2.property z.1 i j h⟩,by
      have c (i) : Continuous (fun z : I × zone w => slide w z.2.val z.1 i) := by
        unfold slide
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((cont_point i).comp (continuous_subtype_val.comp continuous_snd)) |>.add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      exact ((c _).prodMk ((c _).prodMk ((c _).prodMk (c _)))).subtype_mk _ |>.subtype_mk _⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨ctr,⟨{ toContinuousMap := f
                 map_zero_left := fun x => ?_
                 map_one_left := fun x => ?_ }⟩⟩
  · apply Subtype.ext; apply point_ext
    intro i
    simp [f,at_tuple,slide]
  · apply Subtype.ext; apply point_ext
    intro i
    simp [f,ctr,at_tuple,slide]

lemma same_zone {x y : Conf} (w : Perm) {p q : Path x y}
    (hp : ∀ t, p t ∈ zone w) (hq : ∀ t, q t ∈ zone w) : p.Homotopic q := by
  let a : zone w := ⟨x,by simpa using hp 0⟩
  let b : zone w := ⟨y,by simpa using hp 1⟩
  let lift (r : Path x y) (hr : ∀ t, r t ∈ zone w) : Path a b :=
    ⟨⟨fun t => ⟨r t,hr t⟩,r.continuous.subtype_mk _⟩,Subtype.ext r.source,Subtype.ext r.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val,continuous_subtype_val⟩

end
end Marin.Paths.Diagram
