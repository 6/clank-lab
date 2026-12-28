import CdTwo.Cone
import CdTwo.FinPres

/-!
The universal cover of a connected coloured cube complex, as an explicit complex.

`H` is the group with one generator for each cube and these relations: a cube that is not an edge
is trivial, the two ways round a square agree, and a chosen path from the base point to each vertex
is trivial. The cover is `X × H`, where passing to an upper face multiplies by the edge passed.
-/

open Finset

namespace CdTwo

variable {ι : Type} [LinearOrder ι]

/-- The lowest vertex, and the edges and squares there, of every cube. -/
structure Low (X : Cx ι) where
  lv : X.Cube → X.Cube
  le : ι → X.Cube → X.Cube
  lv_col : ∀ c, X.col (lv c) = ∅
  lv_v : ∀ c, X.col c = ∅ → lv c = c
  le_col : ∀ i c, i ∈ X.col c → X.col (le i c) = {i}
  le_e : ∀ i c, X.col c = {i} → le i c = c
  lv_le : ∀ i c, i ∈ X.col c → X.d false i (le i c) = lv c
  lv_d : ∀ i c, i ∈ X.col c → lv (X.d false i c) = lv c
  lv_u : ∀ i c, i ∈ X.col c → lv (X.d true i c) = X.d true i (le i c)
  le_d : ∀ i j c, i ∈ X.col c → j ∈ X.col c → i ≠ j → le i (X.d false j c) = le i c
  sq : ∀ i j c, i ∈ X.col c → j ∈ X.col c → i ≠ j → ∃ s, X.col s = {i, j} ∧
    X.d false j s = le i c ∧ X.d false i s = le j c ∧
    X.d true i s = le j (X.d true i c) ∧ X.d true j s = le i (X.d true j c)

/-- Paths from `b`, recorded as words in the edges. -/
inductive Reach (X : Cx ι) (b : X.Cube) : X.Cube → FreeGroup X.Cube → Prop
  | nil : Reach X b b 1
  | up {i e w} : X.col e = {i} → Reach X b (X.d false i e) w →
      Reach X b (X.d true i e) (w * FreeGroup.of e)
  | down {i e w} : X.col e = {i} → Reach X b (X.d true i e) w →
      Reach X b (X.d false i e) (w * (FreeGroup.of e)⁻¹)

/-- A connected complex with a base point and a chosen path to every vertex. -/
structure Based (X : Cx ι) extends Low X where
  b : X.Cube
  b_col : X.col b = ∅
  wd : X.Cube → FreeGroup X.Cube
  wd_b : wd b = 1
  wd_r : ∀ v, X.col v = ∅ → Reach X b v (wd v)

namespace Based

variable {X : Cx ι} (B : Based X)

/-- The relations. -/
inductive Rel : FreeGroup X.Cube → Prop
  | junk {c} : (∀ i, X.col c ≠ {i}) → Rel (FreeGroup.of c)
  | sq {i j s} : i ≠ j → X.col s = {i, j} → Rel (FreeGroup.of (X.d false j s) *
      FreeGroup.of (X.d true i s) * (FreeGroup.of (X.d false i s) * FreeGroup.of (X.d true j s))⁻¹)
  | wd {v} : X.col v = ∅ → Rel (B.wd v)

/-- The deck group. -/
abbrev H := PresentedGroup {r | B.Rel r}

/-- The class of a word. -/
abbrev cl : FreeGroup X.Cube →* B.H := PresentedGroup.mk _

/-- The class of an edge. -/
def g (c : X.Cube) : B.H := B.cl (FreeGroup.of c)

lemma rel {r : FreeGroup X.Cube} (h : B.Rel r) : B.cl r = 1 := PresentedGroup.one_of_mem h

lemma g_sq {i j : ι} {s : X.Cube} (hij : i ≠ j) (hs : X.col s = {i, j}) :
    B.g (X.d false j s) * B.g (X.d true i s) = B.g (X.d false i s) * B.g (X.d true j s) := by
  have := B.rel (Rel.sq hij hs)
  rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at this
  exact this

/-- Two homomorphisms out of the group agree if they agree on the generators. -/
lemma ext {K : Type} [Group K] {f f' : B.H →* K} (h : ∀ c, f (B.g c) = f' (B.g c)) : f = f' :=
  PresentedGroup.ext h

/-- Homomorphisms out of the group. -/
noncomputable def lift {K : Type} [Group K] (f : X.Cube → K)
    (h : ∀ r, B.Rel r → FreeGroup.lift f r = 1) : B.H →* K := PresentedGroup.toGroup h

lemma lift_cl {K : Type} [Group K] (f : X.Cube → K)
    (h : ∀ r, B.Rel r → FreeGroup.lift f r = 1) (w) : B.lift f h (B.cl w) = FreeGroup.lift f w := rfl

lemma lift_g {K : Type} [Group K] (f : X.Cube → K)
    (h : ∀ r, B.Rel r → FreeGroup.lift f r = 1) (c) : B.lift f h (B.g c) = f c := by
  rw [g, lift_cl, FreeGroup.lift_apply_of]

/-! ### Heights -/

/-- The signed length of a word. -/
def len : FreeGroup X.Cube →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

/-- The height of a vertex along its chosen path. -/
def pot (v : X.Cube) : ℤ := Multiplicative.toAdd (len (B.wd v))

open Classical in
/-- The height change of an edge, compared with the chosen heights of its ends. -/
noncomputable def ph (c : X.Cube) : Multiplicative ℤ :=
  if h : ∃ i, X.col c = {i} then
    Multiplicative.ofAdd (B.pot (X.d false h.choose c) + 1 - B.pot (X.d true h.choose c)) else 1

lemma ph_e {i : ι} {c : X.Cube} (h : X.col c = {i}) :
    B.ph c = Multiplicative.ofAdd (B.pot (X.d false i c) + 1 - B.pot (X.d true i c)) := by
  have ex : ∃ i, X.col c = {i} := ⟨i, h⟩
  have : ex.choose = i := singleton_injective (ex.choose_spec.symm.trans h)
  unfold ph; rw [dite_eq_left ex, this]

lemma ph_path {v : X.Cube} {w : FreeGroup X.Cube} (h : Reach X B.b v w) :
    Multiplicative.toAdd (FreeGroup.lift B.ph w) = Multiplicative.toAdd (len w) - B.pot v := by
  have b0 : B.pot B.b = 0 := by unfold pot; rw [B.wd_b, map_one]; rfl
  induction h with
  | nil => rw [MonoidHom.map_one, MonoidHom.map_one, b0]; rfl
  | up he _ ih =>
    rw [MonoidHom.map_mul, MonoidHom.map_mul, toAdd_mul, toAdd_mul, ih, FreeGroup.lift_apply_of, B.ph_e he]
    simp only [len, FreeGroup.lift_apply_of, toAdd_ofAdd]; ring
  | down he _ ih =>
    rw [MonoidHom.map_mul, MonoidHom.map_mul, toAdd_mul, toAdd_mul, ih, MonoidHom.map_inv,
      MonoidHom.map_inv, FreeGroup.lift_apply_of,
      B.ph_e he]
    simp only [len, FreeGroup.lift_apply_of, toAdd_ofAdd, toAdd_inv]; ring

lemma pair_faces {i j : ι} {s : X.Cube} (hij : i ≠ j) (hs : X.col s = {i, j}) (ε : Bool) :
    X.col (X.d ε i s) = {j} ∧ X.col (X.d ε j s) = {i} := by
  constructor
  · rw [X.col_d ε i s (by simp [hs]), hs]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    grind
  · rw [X.col_d ε j s (by simp [hs]), hs]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    grind

/-- The height homomorphism. -/
noncomputable def φ : B.H →* Multiplicative ℤ := B.lift B.ph (by
  intro r hr
  cases hr with
  | @junk c hc =>
    rw [FreeGroup.lift_apply_of]; unfold ph
    rw [dite_eq_right]; rintro ⟨i, hi⟩; exact hc i hi
  | @sq i j s hij hs =>
    have mi : i ∈ X.col s := by simp [hs]
    have mj : j ∈ X.col s := by simp [hs]
    rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one]
    simp only [FreeGroup.lift_apply_of]
    rw [B.ph_e (pair_faces hij hs false).2, B.ph_e (pair_faces hij hs true).1,
      B.ph_e (pair_faces hij hs false).1, B.ph_e (pair_faces hij hs true).2,
      X.d_comm false false i j s mi mj hij, X.d_comm true false i j s mi mj hij,
      X.d_comm false true i j s mi mj hij, X.d_comm true true i j s mi mj hij,
      ← ofAdd_add, ← ofAdd_add]
    congr 1; ring
  | @wd v hv =>
    have := B.ph_path (B.wd_r v hv)
    have e : Multiplicative.toAdd (FreeGroup.lift B.ph (B.wd v)) = 0 := by
      rw [this]; unfold pot; ring
    exact Multiplicative.toAdd.injective e)

lemma φ_g {i : ι} {c : X.Cube} (h : X.col c = {i}) :
    Multiplicative.toAdd (B.φ (B.g c)) = B.pot (X.d false i c) + 1 - B.pot (X.d true i c) := by
  unfold φ; rw [lift_g, B.ph_e h]; rfl

/-! ### The cover -/

/-- **The universal cover.** -/
@[reducible] noncomputable def U : CubeCx ι where
  Cube := X.Cube × B.H
  col p := X.col p.1
  d ε i p := (X.d ε i p.1, if ε then p.2 * B.g (B.le i p.1) else p.2)
  ht p := Multiplicative.toAdd (B.φ p.2) + B.pot (B.lv p.1)
  col_d ε i p h := X.col_d ε i p.1 h
  d_comm := by
    intro ε δ i j p hi hj hij
    refine Prod.ext (X.d_comm ε δ i j p.1 hi hj hij) ?_
    obtain ⟨s, hs, s1, s2, s3, s4⟩ := B.sq i j p.1 hi hj hij
    have := B.g_sq hij hs
    rw [s1, s2, s3, s4] at this
    cases ε <;> cases δ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [B.le_d j i p.1 hj hi hij.symm]
    · rw [B.le_d i j p.1 hi hj hij]
    · rw [mul_assoc, mul_assoc, this]
  ht_bot i p h := by
    simp only [Bool.false_eq_true, ite_false]; rw [B.lv_d i p.1 h]
  ht_top i p h := by
    simp only [ite_true]
    rw [map_mul, toAdd_mul, B.φ_g (B.le_col i p.1 h), B.lv_u i p.1 h, B.lv_le i p.1 h]; ring

/-- The projection is a covering. -/
noncomputable def proj : Cx.Cover B.U.cx X where
  f := Prod.fst
  col _ := rfl
  d _ _ _ _ := rfl
  lift := by
    rintro ε i c ⟨c', h⟩ hi rfl
    cases ε
    · exact ⟨(c, h), rfl, rfl⟩
    · refine ⟨(c, h * (B.g (B.le i c))⁻¹), rfl, Prod.ext rfl ?_⟩
      show h * (B.g (B.le i c))⁻¹ * B.g (B.le i c) = h
      group
  uniq := by
    rintro ε i ⟨c, h⟩ ⟨c', h'⟩ hi rfl he
    have he := congrArg Prod.snd he
    refine Prod.ext rfl ?_
    cases ε
    · exact he
    · exact mul_right_cancel (b := B.g (B.le i c)) he

/-- The end of a path lifted from `(b, h)`. -/
lemma path_const (p : B.U.Cube → Prop)
    (hp : ∀ e ∈ Set.univ, ∀ i, B.U.col e = {i} → (p (B.U.d false i e) ↔ p (B.U.d true i e)))
    {v : X.Cube} {w : FreeGroup X.Cube} (hw : Reach X B.b v w) (h : B.H) :
    p (B.b, h) ↔ p (v, h * B.cl w) := by
  induction hw with
  | nil => rw [map_one, mul_one]
  | @up i e w he _ ih =>
    rw [ih]
    have := hp (e, h * B.cl w) trivial i he
    refine this.trans (iff_of_eq (congrArg p (Prod.ext rfl ?_)))
    show h * B.cl w * B.g (B.le i e) = _
    rw [B.le_e i e he, map_mul, mul_assoc]; rfl
  | @down i e w he _ ih =>
    rw [ih]
    have := hp (e, h * B.cl w * (B.g e)⁻¹) trivial i he
    have e1 : B.U.d true i (e, h * B.cl w * (B.g e)⁻¹) = (X.d true i e, h * B.cl w) := by
      refine Prod.ext rfl ?_
      show h * B.cl w * (B.g e)⁻¹ * B.g (B.le i e) = _
      rw [B.le_e i e he]; group
    rw [e1] at this
    refine this.symm.trans (iff_of_eq (congrArg p (Prod.ext rfl ?_)))
    show h * B.cl w * (B.g e)⁻¹ = _
    rw [map_mul, map_inv, mul_assoc]; rfl

/-- The cover is connected. -/
theorem conn : B.U.Conn Set.univ := by
  intro p hp
  have toB : ∀ v, X.col v = ∅ → ∀ h, (p (B.b, h) ↔ p (v, h)) := by
    intro v hv h
    have := B.path_const p hp (B.wd_r v hv) h
    rwa [B.rel (Rel.wd hv), mul_one] at this
  have step : ∀ c h, (p (B.b, h) ↔ p (B.b, h * B.g c)) := by
    intro c h
    by_cases hc : ∃ i, X.col c = {i}
    · obtain ⟨i, hi⟩ := hc
      have mi : i ∈ X.col c := by simp [hi]
      have e0 : ∀ ε, X.col (X.d ε i c) = ∅ := fun ε => by rw [X.col_d ε i c mi, hi]; simp
      rw [toB _ (e0 false) h, toB _ (e0 true) (h * B.g c)]
      have := hp (c, h) trivial i hi
      refine this.trans (iff_of_eq (congrArg p (Prod.ext rfl ?_)))
      show h * B.g (B.le i c) = _
      rw [B.le_e i c hi]
    · have : B.g c = 1 := B.rel (Rel.junk (not_exists.mp hc))
      rw [this, mul_one]
  have all : ∀ w : FreeGroup X.Cube, ∀ h, (p (B.b, h) ↔ p (B.b, h * B.cl w)) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro h; rw [map_one, mul_one]
    | of c => intro h; exact step c h
    | inv_of c ih =>
      intro h
      have := step c (h * (B.g c)⁻¹)
      rw [inv_mul_cancel_right] at this
      rw [map_inv]; exact this.symm
    | mul x y hx hy => intro h; rw [hx h, hy (h * B.cl x), map_mul, mul_assoc]
  rintro ⟨v, h⟩ - ⟨v', h'⟩ - hv hv' hpv
  have h1 := (toB v hv h).mpr hpv
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (h⁻¹ * h')
  have h2 := (all w h).mp h1
  have : h * B.cl w = h' := by
    have hw : B.cl w = h⁻¹ * h' := hw
    rw [hw]; group
  rw [this] at h2
  exact (toB v' hv' h').mp h2

/-! ### The cover has no loops -/

section loops

variable {K : Type} [Group K]

/-- `H` acts on functions `H → K` by translating the argument. -/
def tr (H K : Type) [Group H] [Group K] : H →* MulAut (H → K) where
  toFun h :=
    { toFun := fun f x => f (x * h)
      invFun := fun f x => f (x * h⁻¹)
      left_inv := fun f => by funext x; simp
      right_inv := fun f => by funext x; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [mul_assoc]

/-- The group in which a path is recorded by its label from every starting point. -/
abbrev G (K : Type) [Group K] := (B.H → K) ⋊[tr B.H K] B.H

/-- The product of labels `k` along a word. -/
def hol (k : X.Cube → B.H → K) : FreeGroup X.Cube →* B.G K :=
  FreeGroup.lift fun c => ⟨k c, B.g c⟩

lemma hol_right (k : X.Cube → B.H → K) (w) : (B.hol k w).right = B.cl w := by
  have : (SemidirectProduct.rightHom).comp (B.hol k) = B.cl := by
    ext c; simp [hol, g]
  exact DFunLike.congr_fun this w

lemma hol_mul (k : X.Cube → B.H → K) (w w' h) :
    (B.hol k (w * w')).left h = (B.hol k w).left h * (B.hol k w').left (h * B.cl w) := by
  rw [map_mul, SemidirectProduct.mul_left, hol_right]; rfl

lemma hol_of (k : X.Cube → B.H → K) (c) : B.hol k (FreeGroup.of c) = ⟨k c, B.g c⟩ := by
  simp [hol]

lemma hol_inv (k : X.Cube → B.H → K) (c h) :
    (B.hol k (FreeGroup.of c)⁻¹).left h = (k c (h * (B.g c)⁻¹))⁻¹ := by
  have := B.hol_mul k (FreeGroup.of c)⁻¹ (FreeGroup.of c) h
  rw [inv_mul_cancel, map_one, hol_of, map_inv B.cl] at this
  exact eq_inv_of_mul_eq_one_left this.symm

/-- The cover has no loops: every cocycle on it is a coboundary. -/
theorem loopFree : B.U.LoopFree Set.univ := by
  classical
  intro K _ a ha
  -- labels on edges, trivial on other cubes
  let k : X.Cube → B.H → K := fun c h => if ∃ i, X.col c = {i} then a (c, h) else 1
  have ke : ∀ {c i}, X.col c = {i} → ∀ h, k c h = a (c, h) := fun hc h =>
    ite_eq_left ⟨_, hc⟩
  have kj : ∀ {c}, (∀ i, X.col c ≠ {i}) → k c = 1 := fun hc => by
    funext h; exact ite_eq_right (not_exists.mpr hc)
  -- the label of the chosen path to each vertex
  let P : X.Cube → B.H → K := fun v h => (B.hol k (B.wd v)).left h
  have Pb : ∀ h, P B.b h = 1 := fun h => by simp only [P, B.wd_b, map_one]; rfl
  -- normalised labels, trivial along the chosen paths
  let k' : X.Cube → B.H → K := fun c h => if hc : ∃ i, X.col c = {i} then
    P (X.d false hc.choose c) h * k c h * (P (X.d true hc.choose c) (h * B.g c))⁻¹ else 1
  have k'e : ∀ {c i}, X.col c = {i} → ∀ h,
      k' c h = P (X.d false i c) h * k c h * (P (X.d true i c) (h * B.g c))⁻¹ := by
    intro c i hc h
    have ex : ∃ i, X.col c = {i} := ⟨i, hc⟩
    have : ex.choose = i := singleton_injective (ex.choose_spec.symm.trans hc)
    simp only [k', dite_eq_left ex, this]
  have k'j : ∀ {c}, (∀ i, X.col c ≠ {i}) → k' c = 1 := fun hc => by
    funext h; exact dite_eq_right (not_exists.mpr hc)
  have path : ∀ {v w}, Reach X B.b v w → ∀ h,
      (B.hol k' w).left h = (B.hol k w).left h * (P v (h * B.cl w))⁻¹ := by
    intro v w hw
    induction hw with
    | nil => intro h; rw [Pb]; simp
    | @up i e w he _ ih =>
      intro h
      rw [hol_mul, hol_mul, ih, hol_of, hol_of, map_mul, ← mul_assoc]
      show _ * k' e _ = _ * k e _ * (P _ (h * B.cl w * B.g e))⁻¹
      rw [k'e he]; group
    | @down i e w he _ ih =>
      intro h
      rw [hol_mul, hol_mul, ih, hol_inv, hol_inv, k'e he, inv_mul_cancel_right, map_mul, map_inv,
        ← mul_assoc]
      show _ = _ * (P _ (h * B.cl w * (B.g e)⁻¹))⁻¹
      group
  -- so they define a homomorphism from the deck group
  have rels : ∀ r, B.Rel r → FreeGroup.lift (fun c => (⟨k' c, B.g c⟩ : B.G K)) r = 1 := by
    intro r hr
    have hR : (B.hol k' r).right = 1 := by rw [hol_right, B.rel hr]
    refine SemidirectProduct.ext ?_ hR
    show (B.hol k' r).left = 1
    cases hr with
    | @junk c hc => rw [hol_of]; exact k'j hc
    | @sq i j s hij hs =>
      have mi : i ∈ X.col s := by simp [hs]
      have mj : j ∈ X.col s := by simp [hs]
      have e : B.hol k' (FreeGroup.of (X.d false j s) * FreeGroup.of (X.d true i s)) =
          B.hol k' (FreeGroup.of (X.d false i s) * FreeGroup.of (X.d true j s)) := by
        refine SemidirectProduct.ext ?_ ?_
        · funext h
          rw [hol_mul, hol_mul, hol_of, hol_of, hol_of, hol_of]
          show k' _ h * k' _ (h * B.g _) = k' _ h * k' _ (h * B.g _)
          obtain ⟨f1, f2⟩ := pair_faces hij hs false
          obtain ⟨t1, t2⟩ := pair_faces hij hs true
          rw [k'e f1, k'e f2, k'e t1, k'e t2, X.d_comm false false i j s mi mj hij,
            X.d_comm true false i j s mi mj hij, X.d_comm false true i j s mi mj hij,
            X.d_comm true true i j s mi mj hij, mul_assoc h, mul_assoc h, B.g_sq hij hs,
            ke f1, ke f2, ke t1, ke t2]
          have := ha (s, h) trivial i j hij hs
          have g1 : B.g (B.le i s) = B.g (X.d false j s) := by
            rw [← B.le_d i j s mi mj hij, B.le_e i _ f2]
          have g2 : B.g (B.le j s) = B.g (X.d false i s) := by
            rw [← B.le_d j i s mj mi hij.symm, B.le_e j _ f1]
          simp only [Bool.false_eq_true, ite_false, ite_true, g1, g2] at this
          have fin : ∀ p x y q z u r : K, x * z = y * u →
              p * x * q⁻¹ * (q * z * r⁻¹) = p * x * z * r⁻¹ := by intros; group
          calc _ = P (X.d false j (X.d false i s)) h *
                (a (X.d false j s, h) * a (X.d true i s, h * B.g (X.d false j s))) *
                (P (X.d true j (X.d true i s)) (h * (B.g (X.d false i s) * B.g (X.d true j s))))⁻¹ := by
                  group
            _ = _ := by rw [this]; group
        · rw [hol_right, hol_right, map_mul, map_mul]; exact B.g_sq hij hs
      rw [map_mul, map_inv, e, mul_inv_cancel]; rfl
    | @wd v hv =>
      funext h
      rw [path (B.wd_r v hv), B.rel (Rel.wd hv), mul_one]
      exact mul_inv_cancel _
  let Ψ : B.H →* B.G K := B.lift _ rels
  have Ψr : ∀ h, (Ψ h).right = h := by
    have : (SemidirectProduct.rightHom).comp Ψ = MonoidHom.id B.H :=
      B.ext fun c => by
        rw [MonoidHom.comp_apply]; simp only [Ψ]; rw [lift_g]; rfl
    exact fun h => DFunLike.congr_fun this h
  let q : B.H → K := fun h => (Ψ h).left 1
  have hq : ∀ c h, q (h * B.g c) = q h * k' c h := by
    intro c h
    simp only [q]
    rw [map_mul, SemidirectProduct.mul_left, Ψr]
    have : Ψ (B.g c) = ⟨k' c, B.g c⟩ := B.lift_g _ rels c
    rw [this]
    show (Ψ h).left 1 * k' c (1 * h) = _
    rw [one_mul]
  refine ⟨fun p => q p.2 * P p.1 p.2, ?_⟩
  rintro ⟨e, h⟩ - i he
  have he : X.col e = {i} := he
  show a (e, h) = (q h * P (X.d false i e) h)⁻¹ *
    (q (h * B.g (B.le i e)) * P (X.d true i e) (h * B.g (B.le i e)))
  rw [B.le_e i e he, hq, k'e he, ke he]; group

end loops

end Based
end CdTwo
