import ChartWords

/- At a subdivision point, a single path to a
   permutation of the base configuration stays in every chart at once.
   Ties in real part can be broken in either direction. -/
namespace Marin.Paths.Diagram
open Complex hiding I
open scoped unitInterval
noncomputable section
attribute [local instance] Path.Homotopic.setoid

def rankRe (x : Conf) := ranks (fun i => (point x i).re)

def leg (x : Conf) (t : I) (i : Fin 4) :=
  (1-t.val) • point x i + t.val • spots (rankRe x i)

lemma leg_lt {x : Conf} {t : I} (ht : 0 < t.val) {i j} (h : rankRe x i < rankRe x j) :
    (leg x t i).re < (leg x t j).re := by
  simp only [leg,add_re,smul_re,smul_eq_mul]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ranked h.le) (sub_nonneg.mpr t.2.2))
    (mul_lt_mul_of_pos_left (real_strict h) ht)

lemma leg_ok {w : Perm} {x : Conf} (hx : x ∈ zone w) (t : I) (i j) (h : w i < w j) :
    (leg x t i).re ≠ (leg x t j).re ∨ (leg x t i).im < (leg x t j).im := by
  rcases t.2.1.eq_or_lt with e|ht
  · simpa [leg,← e] using hx i j h
  left
  rcases lt_or_gt_of_ne ((rankRe x).injective.ne (fun eq => h.ne (congrArg w eq))) with a|a
  · exact (leg_lt ht a).ne
  · exact (leg_lt ht a).ne'

def route (x : Conf) : Path x (home (rankRe x)) where
  toFun t := ⟨tuple (leg x t),pack (leg_ok (zone_cover x).choose_spec t)⟩
  continuous_toFun := by
    have c (i) : Continuous (fun t => leg x t i) := by unfold leg; fun_prop
    exact ((c 0).prodMk ((c 1).prodMk ((c 2).prodMk (c 3)))).subtype_mk _
  source' := by
    apply point_ext
    intro i; rw [at_tuple]; simp [leg]
  target' := by
    apply point_ext
    intro i; rw [at_tuple,home_at]; simp [leg]

lemma route_zone {w : Perm} {x : Conf} (hx : x ∈ zone w) (t) : route x t ∈ zone w := by
  have e : point (route x t) = leg x t := at_tuple _ _
  intro i j h
  rw [e]
  exact leg_ok hx t i j h

lemma down_eq {f g : Perm} {p q : Path (home f) (home g)} (h : p.Homotopic q) :
    fourCls (down p) = fourCls (down q) := by
  have e : (down p).Homotopic (down q) :=
    ContinuousMap.HomotopicRel.comp_continuousMap h unorderedMap
  exact CategoryTheory.Aut.ext (Quotient.sound e)

variable {x y z k l : Conf}

def Good (p : Path x y) := ∀ {f g : Perm} (a : Path (home f) x) (b : Path y (home g)),
    (∀ w, x ∈ zone w → ∀ t, a t ∈ zone w) → (∀ w, y ∈ zone w → ∀ t, b t ∈ zone w) →
    fourCls (down ((a.trans p).trans b)) ∈ letters

lemma good_local {p : Path x y} {w : Perm} (hp : ∀ t, p t ∈ zone w) : Good p := by
  intro f g a b ha hb
  exact local_word (join_zone (join_zone (ha w (p.source ▸ hp 0)) hp) (hb w (p.target ▸ hp 1)))

lemma assoc (p : Path x y) (q : Path y z) (r : Path z k) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) := ⟨Path.Homotopy.transAssoc p q r⟩

lemma cancel (u : Path x y) (r : Path y k) (q : Path y z) (b : Path z l) :
    ((u.trans r).trans ((r.symm.trans q).trans b)).Homotopic ((u.trans q).trans b) := by
  have e : (r.trans r.symm).Homotopic (Path.refl y) := ⟨(Path.Homotopy.reflTransSymm r).symm⟩
  have h : ((u.trans r).trans (r.symm.trans q)).Homotopic (u.trans q) :=
    (assoc u r (r.symm.trans q)).trans ((Path.Homotopic.refl u).hcomp
      ((assoc r r.symm q).symm.trans ((e.hcomp (.refl q)).trans ⟨Path.Homotopy.reflTrans q⟩)))
  exact (assoc _ _ _).symm.trans (h.hcomp (.refl b))

lemma Good.join {p : Path x y} {q : Path y z} (hp : Good p) (hq : Good q) :
    Good (p.trans q) := by
  intro f g a b ha hb
  have d := hp a (route y) ha (fun _ hy => route_zone hy)
  have e := hq (route y).symm b (fun _ hy _ => route_zone hy _) hb
  have r := letters.mul_mem e d
  rw [← down_join,down_eq (cancel _ _ _ _),down_eq ((assoc a p q).hcomp (.refl b))] at r
  exact r

lemma Good.hom {p q : Path x y} (hp : Good p) (e : p.Homotopic q) : Good q := by
  intro f g a b ha hb
  rw [← down_eq (((Path.Homotopic.refl a).hcomp e).hcomp (.refl b))]
  exact hp a b ha hb

open Set

lemma good_all (p : Path x y) : Good p := by
  obtain ⟨t,start,inc,⟨n,done⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun w => p ⁻¹' zone w) (fun w => (zone_open w).preimage p.continuous)
    (fun a _ => mem_iUnion.mpr (zone_cover (p a)))
  have build (k) : ∃ (u : Path (t 0) (t k)), Good (u.map p.continuous) := by
    induction k with
    | zero =>
      obtain ⟨w,h⟩ := zone_cover (p (t 0))
      exact ⟨Path.refl _,good_local (w := w) (fun _ => h)⟩
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      have ab := inc (Nat.le_succ k)
      let v : Path (t k) (t (k+1)) := {
        toFun := fun s => min (t (k+1)) (max (t k) s)
        continuous_toFun := by fun_prop
        source' := by simp [min_eq_right ab]
        target' := by simp; exact Or.inr (t (k+1)).property.2 }
      obtain ⟨w,hw⟩ := sub k
      have hv : Good (v.map p.continuous) := good_local (p := v.map p.continuous) (w := w)
        (fun s => @hw (v s) (show v s ∈ Icc (t k) (t (k+1)) from
          ⟨le_min ab (le_max_left _ _),min_le_left _ _⟩))
      exact ⟨u.trans v,by rw [Path.map_trans]; exact hu.join hv⟩
  have fin := build n
  rw [start,done n le_rfl] at fin
  obtain ⟨u,h⟩ := fin
  have cast {a b c d : Conf} (q : Path a b) (e : c = a) (f : d = b)
      (k : Good q) : Good (q.cast e f) := by subst c d; exact k
  have h' : Good (p.reparam u u.continuous u.source u.target) :=
    cast _ p.source.symm p.target.symm h
  intro f g
  exact h'.hom (f := f) (g := g) ⟨(Path.Homotopy.reparam p u u.continuous u.source u.target).symm⟩

lemma good_down {f g : Perm} (p : Path (home f) (home g)) : fourCls (down p) ∈ letters := by
  have h := good_all p (Path.refl _) (Path.refl _) (fun _ h _ => h) (fun _ h _ => h)
  have e : (((Path.refl _).trans p).trans (Path.refl _)).Homotopic p :=
    (show _ from Path.Homotopic.trans ⟨Path.Homotopy.transRefl _⟩ ⟨Path.Homotopy.reflTrans p⟩)
  rwa [down_eq e] at h

theorem generated (x : Four) : x ∈ letters := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient _ _ from x.hom)
  have he : fourCls p = x := CategoryTheory.Aut.ext hp
  obtain ⟨l,hl,h₀⟩ := unorderedCover.exists_path_lifts p.toContinuousMap
    (home 1) (p.source.trans (home_down 1).symm)
  obtain ⟨g,hg⟩ := (perm_fiber (cubesSharp (sharpAt 0)) (l 1)).mp
    (((congrFun hl 1).trans p.target).symm)
  let q : Path (home 1) (home g) := ⟨l,h₀,hg.symm⟩
  have e : down q = p := Path.ext hl
  rw [← he,← e]
  exact good_down q

#print axioms generated
end
end Marin.Paths.Diagram
