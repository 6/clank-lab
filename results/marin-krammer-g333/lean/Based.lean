import Discs

/- Quotient by the four involutions, using
   words so no choice of normal form enters the path arguments. -/
namespace Marin.Paths
noncomputable section
variable (r : Root)
abbrev DeckWord := List (Fin 4)

def move : DeckWord → C(X,X)
  | [] => ContinuousMap.id X
  | i :: w => (reflect r i).comp (move w)

lemma append (u w : DeckWord) (x : X) :
    move r (u ++ w) x = move r u (move r w x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [move, ih]

lemma reverse (w : DeckWord) (x : X) : move r w.reverse (move r w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, append]
    change move r w.reverse (reflect r i (reflect r i (move r w x))) = _
    rw [twice,ih]

def orbit : Setoid X where
  r x y := ∃ w, move r w x = y
  iseqv := by
    refine ⟨fun _ => ⟨[],rfl⟩,?_,?_⟩
    · rintro x _ ⟨w,rfl⟩
      exact ⟨w.reverse,reverse r w x⟩
    · rintro x _ _ ⟨w,rfl⟩ ⟨u,rfl⟩
      exact ⟨u ++ w,append r u w x⟩

def Y := Quotient (orbit r)
instance : TopologicalSpace (Y r) := by unfold Y; infer_instance
def proj : C(X,Y r) := ⟨Quotient.mk (orbit r),continuous_quotient_mk'⟩
lemma fiber (x y : X) : proj r x = proj r y ↔ ∃ w, move r w x = y := Quotient.eq
lemma invariant (w) (x) : proj r (move r w x) = proj r x :=
  ((fiber r x _).mpr ⟨w,rfl⟩).symm

abbrev B := FundamentalGroup (Y r) (proj r base)
abbrev Loop := Path (proj r base) (proj r base)

attribute [local instance] Path.Homotopic.setoid
def cls (p : Loop r) : B r :=
  FundamentalGroup.fromPath (X := TopCat.of (Y r)) ⟦p⟧

theorem order (p q : Loop r) : cls r (p.trans q) = cls r q * cls r p := by
  apply CategoryTheory.Aut.ext
  rfl

lemma cls_eq (p q : Loop r) : cls r p = cls r q ↔ p.Homotopic q := by
  constructor
  · intro h
    exact Quotient.exact (show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦q⟧ from
      congrArg (fun a : B r => a.hom) h)
  · intro h
    apply CategoryTheory.Aut.ext
    exact Quotient.sound h

lemma onto (b : B r) : ∃ p, cls r p = b := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient _ _ from b.hom)
  exact ⟨p,CategoryTheory.Aut.ext hp⟩

def down {x : X} (p : Path base x) (h : proj r x = proj r base) : Loop r :=
  (p.map (proj r).continuous).cast rfl h.symm

def close (w : DeckWord) (p : Path base (move r w base)) : B r :=
  cls r (down r p (invariant r w base))

def join (u w : DeckWord) (p : Path base (move r u base))
    (q : Path base (move r w base)) : Path base (move r (u ++ w) base) :=
  (p.trans (q.map (move r u).continuous)).cast rfl (append r u w base)

lemma close_join (u w) (p q) :
    close r (u ++ w) (join r u w p q) = close r w q * close r u p := by
  unfold close
  rw [← order]
  congr 1
  apply Path.ext
  funext t
  change proj r ((p.trans (q.map (move r u).continuous)) t) = _
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · rfl
  · exact invariant r u _

def generator (i : Fin 4) : B r := close r [i] (half r i)
def meridian (i : Fin 4) : B r := close r [] (full r i)

theorem square (i) : generator r i * generator r i = meridian r i := by
  unfold generator meridian
  rw [← close_join, full_eq]
  unfold close
  congr 1

variable (cov : IsCoveringMap (proj r))
include cov

lemma represented (b : B r) : ∃ w p, close r w p = b := by
  obtain ⟨γ,rfl⟩ := onto r b
  obtain ⟨p,hp,h0⟩ := cov.exists_path_lifts γ.toContinuousMap base γ.source
  have h : proj r base = proj r (p 1) :=
    γ.target.symm.trans (congrFun hp 1).symm
  obtain ⟨w,hw⟩ := (fiber r _ _).mp h
  refine ⟨w,⟨p,h0,hw.symm⟩,?_⟩
  unfold close
  exact congrArg (cls r) (Path.ext hp)

lemma compare {x y : X} (p : Path base x) (q : Path base y)
    (hx : proj r x = proj r base) (hy : proj r y = proj r base)
    (h : cls r (down r p hx) = cls r (down r q hy)) :
    ∃ e : x = y, (p.cast rfl e.symm).Homotopic q := by
  have hh := (cls_eq r _ _).mp h
  have hl := (cov.homotopicRel_iff_comp (f₀ := p.toContinuousMap)
    (f₁ := q.toContinuousMap) (S := {0,1})
    ⟨0,.inl rfl,p.source.trans q.source.symm⟩).mpr hh
  obtain ⟨H⟩ := hl
  have e := (H.eq_fst 1 (.inr rfl)).symm.trans (H.eq_snd 1 (.inr rfl))
  have hxy : x = y := p.target.symm.trans (e.trans q.target)
  subst y
  exact ⟨rfl,⟨H⟩⟩

#print axioms order
#print axioms square
#print axioms represented
#print axioms compare
end
end Marin.Paths
