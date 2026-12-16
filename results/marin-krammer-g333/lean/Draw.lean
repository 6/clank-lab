import Zones

/- Read a path in a chart with specified initial
   and final permutations as a based loop after forgetting the order. -/
namespace Marin.Paths.Diagram
open CategoryTheory
open scoped unitInterval
noncomputable section
attribute [local instance] Path.Homotopic.setoid

def home (g : Perm) := permuteFour g (cubesSharp (sharpAt 0))
def spots : Fin 4 → ℂ := ![0,1,64,216]

lemma home_at (g : Perm) (i : Fin 4) : point (home g) i = spots (g i) := by
  rw [home,point_perm]
  generalize g i = j
  fin_cases j <;> norm_num [point,cubesSharp,cubes,sharp_start,spots]

lemma home_down (g : Perm) : unorderedMap (home g) = fourBase := reorder _ _

lemma home_perm (f g : Perm) : permuteFour g (home f) = home (f*g) := by
  apply point_ext
  intro i; rw [point_perm,home_at,home_at]; rfl

def down {f g : Perm} (p : Path (home f) (home g)) : Path fourBase fourBase :=
  ⟨unorderedMap.comp p.toContinuousMap,(congrArg unorderedMap p.source).trans (home_down f),
    (congrArg unorderedMap p.target).trans (home_down g)⟩

def Draw (w f g : Perm) (x : Four) : Prop :=
  ∃ p : Path (home f) (home g), (∀ t, p t ∈ zone w) ∧ fourCls (down p) = x

variable {w f g k : Perm} {x y : Four}

lemma down_join (p : Path (home f) (home g)) (q : Path (home g) (home k)) :
    fourCls (down (p.trans q)) = fourCls (down q) * fourCls (down p) := by
  have h : down (p.trans q) = (down p).trans (down q) := by
    apply Path.ext
    funext t
    change unorderedMap ((p.trans q) t) = _
    rw [Path.trans_apply,Path.trans_apply]; split <;> rfl
  rw [h]; exact CategoryTheory.Aut.ext rfl

lemma join_zone {a b c : Conf} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ zone w) (hq : ∀ t, q t ∈ zone w) :
    ∀ t, (p.trans q) t ∈ zone w := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

lemma Draw.mul (h : Draw w g k x) (l : Draw w f g y) : Draw w f k (x*y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := l
  exact ⟨_,join_zone hq hp,down_join q p⟩

lemma Draw.inv (h : Draw w f g x) : Draw w g f x⁻¹ := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p.symm,fun _ => hp _,CategoryTheory.Aut.ext rfl⟩

lemma Draw.reorderWith (h : Draw w f g x) (l : Perm) : Draw (w*l) (f*l) (g*l) x := by
  obtain ⟨p,hp,rfl⟩ := h
  let q : Path (home (f*l)) (home (g*l)) :=
    (p.map (permuteFour l).continuous).cast (home_perm f l).symm (home_perm g l).symm
  refine ⟨q,?_,congrArg fourCls (Path.ext (funext fun t => reorder l (p t)))⟩
  intro t i j hij
  change (point (permuteFour l (p t)) i).re ≠ (point (permuteFour l (p t)) j).re ∨
    (point (permuteFour l (p t)) i).im < (point (permuteFour l (p t)) j).im
  rw [point_perm,point_perm]
  exact hp t _ _ hij

lemma Draw.unique (h : Draw w f g x) (l : Draw w f g y) : x = y := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := l
  have e : (down p).Homotopic (down q) :=
    ContinuousMap.HomotopicRel.comp_continuousMap (same_zone w hp hq) unorderedMap
  exact CategoryTheory.Aut.ext (Quotient.sound e)

lemma real_strict : StrictMono (fun i => (spots i).re) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [spots] at *

lemma home_zone (w f : Perm) : home f ∈ zone w := by
  intro i j h
  left; rw [home_at,home_at]
  exact fun e => h.ne (congrArg w (f.injective (real_strict.injective e)))

lemma still (w f : Perm) : Draw w f f 1 :=
  ⟨Path.refl _,fun _ => home_zone w f,by
    rw [show down (Path.refl (home f)) = Path.refl fourBase from Path.ext (funext fun _ => home_down f)]
    exact CategoryTheory.Aut.ext rfl⟩

end
end Marin.Paths.Diagram
