import Normal
/- Free motion of a positive S loop gives based conjugacy. -/
namespace Marin.Paths
open CategoryTheory Rigidity
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

private def blend (s x y : I) := max (min x y) (max (min (unitInterval.symm s) x) (min s y))

private lemma blend_zero (x y) : blend 0 x y = x := by
  simp [blend,unitInterval.le_one,unitInterval.nonneg,min_eq_right,max_eq_right]
  rw [min_eq_right (show x ≤ 1 from unitInterval.le_one x),max_eq_right (min_le_left ..)]

private lemma blend_one (x y) : blend 1 x y = y := by
  simp [blend,unitInterval.le_one,unitInterval.nonneg,min_eq_right,max_eq_right]
  rw [min_eq_right (show y ≤ 1 from unitInterval.le_one y),max_eq_right (min_le_right ..)]

private lemma blend_same (s x) : blend s x x = x :=
  by unfold blend; rw [min_self,max_eq_left (max_le (min_le_right ..) (min_le_right ..))]

private def deform (p q : Path ((0,0) : I × I) (1,1)) : p.Homotopy q where
  toFun u := (blend u.1 (p u.2).1 (q u.2).1,blend u.1 (p u.2).2 (q u.2).2)
  continuous_toFun := by unfold blend; fun_prop
  map_zero_left := by simp [blend_zero]
  map_one_left := by simp [blend_one]
  prop' t x hx := by
    rcases hx with rfl | hx
    · simp [blend_same]
    · rw [show x = 1 from hx]; simp [blend_same]

variable {r : Root}

theorem edges {x y : Y r} (a : Path x x) (b : Path y y) (p : Path x y)
    (H : C(I × I,Y r))
    (ha : ∀ t, H (0,t) = a t) (hb : ∀ t, H (1,t) = b t)
    (hp : ∀ t, H (t,0) = p t) (hq : ∀ t, H (t,1) = p t) :
    (a.trans p).Homotopic (p.trans b) := by
  let v (s : I) : Path ((s,0) : I × I) (s,1) := ⟨⟨fun t => (s,t),by fun_prop⟩,rfl,rfl⟩
  let u (s : I) : Path ((0,s) : I × I) (1,s) := ⟨⟨fun t => (t,s),by fun_prop⟩,rfl,rfl⟩
  let G := deform ((v 0).trans (u 1)) ((u 0).trans (v 1))
  have e (t) : H (G (0,t)) = (a.trans p) t := by
    rw [show G (0,t) = ((v 0).trans (u 1)) t from G.map_zero_left t]
    simp only [Path.coe_toContinuousMap,Path.trans_apply]
    split_ifs
    · exact ha _
    exact hq _
  have f (t) : H (G (1,t)) = (p.trans b) t := by
    rw [show G (1,t) = ((u 0).trans (v 1)) t from G.map_one_left t]
    simp only [Path.coe_toContinuousMap,Path.trans_apply]
    split_ifs
    · exact hp _
    exact hb _
  refine ⟨{toFun := fun z => H (G z)
           continuous_toFun := H.continuous.comp G.continuous
           map_zero_left := e
           map_one_left := f
           prop' := ?_}⟩
  intro t z hz
  exact (congrArg H (G.prop t z hz)).trans ((congrArg H (G.map_zero_left z)).symm.trans (e z))

def orbitLoop (d : good r) (t : I) : Y r :=
  proj r ⟨normal d.val (exp (((t.val*Real.pi : ℝ) : ℂ) * Complex.I)),
    safe_normal r d.property (norm_exp_ofReal_mul_I _).le (exp_ne_zero _)⟩

lemma continuous_loop : Continuous (fun u : good r × I => orbitLoop u.1 u.2) := by
  apply (proj r).continuous.comp
  apply Continuous.subtype_mk
  unfold normal
  fun_prop

lemma loop_end (d : good r) : orbitLoop d 1 = orbitLoop d 0 := by
  symm
  apply (fiber r _ _).mpr
  refine ⟨[0],Subtype.ext ?_⟩
  change actV r 0 (normal d.val (exp _)) = normal d.val (exp _)
  simp [normal,actV,exp_pi_mul_I,sub_eq_add_neg]

def circle (d : good r) : Path (orbitLoop d 0) (orbitLoop d 0) :=
  ⟨⟨orbitLoop d,continuous_loop.comp (show Continuous fun t => (d,t) by fun_prop)⟩,rfl,loop_end d⟩

lemma std_eq (t) : orbitLoop (⟨std,standard r⟩ : good r) t =
    down r (half r 0) (invariant r [0] base) t := by
  apply congrArg (proj r)
  apply Subtype.ext
  change normal std (exp _) = disc r 0 (exp _)
  simp [normal,std,disc]

lemma slide (d : good r) : ∃ p : Path (orbitLoop d 0) (proj r base),
    ((circle d).trans p).Homotopic (p.trans (down r (half r 0) (invariant r [0] base))) := by
  obtain ⟨g,hg⟩ := normal_join r d.property
  let D (s) : good r := ⟨g s,hg s⟩
  let H : C(I × I,Y r) := ⟨fun u => orbitLoop (D u.1) u.2,continuous_loop.comp
    (show Continuous fun u : I × I => (D u.1,u.2) by unfold D; fun_prop)⟩
  have e (t) : H (0,t) = circle d t :=
    congrArg (fun a => orbitLoop a t) (show D 0 = d from Subtype.ext g.source)
  have f (t) : H (1,t) = down r (half r 0) (invariant r [0] base) t :=
    (congrArg (fun a => orbitLoop a t) (show D 1 = ⟨std,standard r⟩ from
      Subtype.ext g.target)).trans (std_eq t)
  let p : Path (orbitLoop d 0) (proj r base) :=
    ⟨⟨fun s => H (s,0),by fun_prop⟩,e 0,(f 0).trans (Path.source _)⟩
  exact ⟨p,edges _ _ _ H e f (fun _ => rfl) (fun t => loop_end (D t))⟩

attribute [local instance] Path.Homotopic.setoid

/-- Start with any access path to any positive normal circle at a smooth S point. -/
def PositiveS (a : B r) : Prop :=
  ∃ (d : good r) (stem : Path (proj r base) (orbitLoop d 0)),
    a.hom ≫ (FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦stem⟧) =
      FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦stem.trans (circle d)⟧

theorem conjugacy {a : B r} (h : PositiveS a) :
    ∃ x : B r, x * a * x⁻¹ = generator r 0 := by
  obtain ⟨d,s,hs⟩ := h
  obtain ⟨p,hp⟩ := slide d
  let S := FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦s⟧
  let P := FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦p⟧
  let A := FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦circle d⟧
  change a.hom ≫ S = S ≫ A at hs
  have sq : A ≫ P = P ≫ (generator r 0).hom := Quotient.sound hp
  refine ⟨cls r (s.trans p),?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply CategoryTheory.Aut.ext
  change a.hom ≫ (S ≫ P) = (S ≫ P) ≫ (generator r 0).hom
  rw [← Category.assoc,hs,Category.assoc,sq,Category.assoc]

theorem of_positive (q : Braid →* B r) (sur : Function.Surjective q)
    (s : PositiveS (q (generators 0))) : Marked r :=
  ⟨q,sur,conjugacy s⟩

theorem of_positive_rev (q : Braid → B r) (sur : Function.Surjective q)
    (rev : ∀ a b, q (a*b) = q b * q a)
    (s : PositiveS (q (generators 0))) : Marked r :=
  of_chronological q sur rev (conjugacy s)

#print axioms of_positive
#print axioms of_positive_rev
end
end Marin.Paths
