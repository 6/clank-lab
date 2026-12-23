import Binary
import Digraph
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Atoms.Finite

/-! A finite idempotent monoid as the endomorphism monoid of a colored digraph
with few arcs of each color at each vertex. -/

namespace IdempotentMonoid

/-- A left congruence of `M`: an equivalence relation preserved by every left
multiplication. -/
def LeftCong (M : Type) [Monoid M] :=
  {R : Setoid M // ∀ m x y, R x y → R (m * x) (m * y)}

namespace LeftCong
variable {M : Type} [Monoid M]

instance [Finite M] : Finite (LeftCong M) := by
  have : Finite (Setoid M) :=
    Finite.of_injective (fun R : Setoid M => fun x y => R x y)
      fun R S h => Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y)
  exact Subtype.finite

instance : PartialOrder (LeftCong M) := Subtype.partialOrder _

/-- Equality. -/
def eq (M : Type) [Monoid M] : LeftCong M :=
  ⟨⊥, fun m _ _ h => congrArg (m * ·) h⟩

/-- `x` and `y` are related when `x * s = y * s`. -/
def ker (s : M) : LeftCong M :=
  ⟨Setoid.ker (· * s), fun m x y h => by
    change m * x * s = m * y * s
    rw [mul_assoc, mul_assoc]
    exact congrArg (m * ·) h⟩

/-- Left multiplication on the classes of a left congruence. -/
def act (R : LeftCong M) (m : M) : Quotient R.1 → Quotient R.1 :=
  Quotient.map (m * ·) fun _ _ h => R.2 m _ _ h

/-- If `S` covers `R`, then each class of `S` contains at most two classes of `R`. -/
theorem covBy_binary [Finite M] (idem : ∀ x : M, x * x = x) {R S : LeftCong M} (h : R ⋖ S)
    {x y z : M} (xy : S.1 x y) (xz : S.1 x z) : R.1 x y ∨ R.1 x z ∨ R.1 y z := by
  let _ : MulAction M (Quotient R.1) :=
    { smul := R.act
      one_smul := fun q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk R.1) (one_mul x)
      mul_smul := fun a b q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk R.1) (mul_assoc a b x) }
  have smul_mk : ∀ (m x : M), m • Quotient.mk R.1 x = Quotient.mk R.1 (m * x) :=
    fun _ _ => rfl
  let f : Quotient R.1 → Quotient S.1 := Quotient.map id fun _ _ g => h.le g
  have hf : ∀ x y, f (Quotient.mk R.1 x) = f (Quotient.mk R.1 y) ↔ S.1 x y :=
    fun x y => Quotient.eq (r := S.1)
  have inv : ∀ (m : M) p q, Setoid.ker f p q → Setoid.ker f (m • p) (m • q) := by
    intro m p q
    refine Quotient.inductionOn₂ p q fun x y g => ?_
    exact (hf _ _).mpr (S.2 m x y ((hf x y).mp g))
  have ne : Setoid.ker f ≠ ⊥ := by
    intro e
    refine h.lt.not_ge fun x y g => ?_
    have : Setoid.ker f (Quotient.mk R.1 x) (Quotient.mk R.1 y) := (hf x y).mpr g
    rw [e] at this
    exact Quotient.exact this
  have min : ∀ η : Setoid (Quotient R.1),
      (∀ (m : M) p q, η p q → η (m • p) (m • q)) → η ≤ Setoid.ker f →
      η = ⊥ ∨ η = Setoid.ker f := by
    intro η hη le
    let T : LeftCong M :=
      ⟨Setoid.comap (Quotient.mk R.1) η, fun m x y g => hη m _ _ g⟩
    have rt : R ≤ T := fun x y g => by
      change η _ _
      rw [Quotient.sound g]
    have ts : T ≤ S := fun x y g => (hf x y).mp (le g)
    rcases h.eq_or_eq rt ts with e | e
    · left
      refine le_bot_iff.mp fun p q => ?_
      refine Quotient.inductionOn₂ p q fun x y g => ?_
      have : T.1 x y := g
      rw [e] at this
      exact Quotient.sound this
    · right
      refine le_antisymm le fun p q => ?_
      refine Quotient.inductionOn₂ p q fun x y g => ?_
      have : S.1 x y := (hf x y).mp g
      rw [← e] at this
      exact this
  have := minimal_congruence_binary idem (Setoid.ker f) inv ne min
    (Quotient.mk R.1 x) (Quotient.mk R.1 y) (Quotient.mk R.1 z)
    ((hf x y).mpr xy) ((hf x z).mpr xz)
  exact this.imp Quotient.exact (Or.imp Quotient.exact Quotient.exact)

/-- A property that holds for equality and passes to covers holds for every
left congruence. -/
theorem induction [Finite M] {p : LeftCong M → Prop} (h0 : p (eq M))
    (up : ∀ R S, R ⋖ S → p R → p S) (R : LeftCong M) : p R := by
  induction R using WellFoundedLT.induction with
  | ind S ih =>
    by_cases h : S = eq M
    · exact h ▸ h0
    · have lt : eq M < S := lt_of_le_of_ne (fun x y (g : x = y) => g ▸ S.1.refl x) (Ne.symm h)
      obtain ⟨R, -, hR⟩ := exists_le_covBy_of_lt lt
      exact up R S hR (ih R hR.lt)

end LeftCong

variable (M : Type) [Monoid M]

/-- The vertices: the classes of all left congruences. -/
abbrev Vertex := Σ R : LeftCong M, Quotient R.1

/-- The colors: the pairs `R ⋖ S` of left congruences, and the elements of `M`. -/
abbrev Color := {p : LeftCong M × LeftCong M // p.1 ⋖ p.2} ⊕ M

variable {M}

/-- The class of `x` modulo `R`, as a vertex. -/
def node (R : LeftCong M) (x : M) : Vertex M := ⟨R, Quotient.mk R.1 x⟩

theorem node_eq {R : LeftCong M} {x y : M} : node R x = node R y ↔ R.1 x y := by
  constructor
  · intro h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
  · intro h
    exact congrArg (Sigma.mk R) (Quotient.sound h)

theorem node_fst {R S : LeftCong M} {x y : M} (h : node R x = node S y) : R = S :=
  congrArg Sigma.fst h

theorem exists_node (v : Vertex M) : ∃ R x, v = node R x := by
  obtain ⟨R, q⟩ := v
  exact Quotient.inductionOn q fun x => ⟨R, x, rfl⟩

variable (M) in
/-- The layered digraph. The color of `R ⋖ S` has the arcs from `x` modulo `R`
to `x` modulo `S`. The color of `s` has the arcs from the class of `x` in
`ker s` to `x * s` in the layer of equality. -/
def layered : ColoredDigraph (Vertex M) (Color M) where
  arc
    | .inl p, u, v => ∃ x, u = node p.1.1 x ∧ v = node p.1.2 x
    | .inr s, u, v => ∃ x, u = node (LeftCong.ker s) x ∧ v = node (LeftCong.eq M) (x * s)

/-- Every vertex has at most one outgoing arc of each color. -/
theorem layered_out {c : Color M} {u v w : Vertex M}
    (h : (layered M).arc c u v) (g : (layered M).arc c u w) : v = w := by
  rcases c with p | s
  · obtain ⟨x, rfl, rfl⟩ := h
    obtain ⟨y, e, rfl⟩ := g
    exact node_eq.mpr (p.2.le (node_eq.mp e))
  · obtain ⟨x, rfl, rfl⟩ := h
    obtain ⟨y, e, rfl⟩ := g
    have k : x * s = y * s := node_eq.mp e
    rw [k]

/-- Every vertex has at most two incoming arcs of each color. -/
theorem layered_in [Finite M] (idem : ∀ x : M, x * x = x) {c : Color M} {u v w t : Vertex M}
    (h : (layered M).arc c u t) (g : (layered M).arc c v t) (k : (layered M).arc c w t) :
    u = v ∨ u = w ∨ v = w := by
  rcases c with p | s
  · obtain ⟨x, rfl, rfl⟩ := h
    obtain ⟨y, rfl, e⟩ := g
    obtain ⟨z, rfl, f⟩ := k
    exact (LeftCong.covBy_binary idem p.2 (node_eq.mp e) (node_eq.mp f)).imp node_eq.mpr
      (Or.imp node_eq.mpr node_eq.mpr)
  · obtain ⟨x, rfl, rfl⟩ := h
    obtain ⟨y, rfl, e⟩ := g
    have k : x * s = y * s := node_eq.mp e
    exact .inl (node_eq.mpr k)

/-- Left multiplication by `m` on all layers. -/
def leftMul (m : M) : Vertex M → Vertex M := fun v => ⟨v.1, v.1.act m v.2⟩

theorem leftMul_node (m : M) (R : LeftCong M) (x : M) :
    leftMul m (node R x) = node R (m * x) := rfl

theorem leftMul_mem (m : M) : (leftMul m : Function.End (Vertex M)) ∈ (layered M).End := by
  rintro (p | s) _ _ ⟨x, rfl, rfl⟩
  · exact ⟨m * x, rfl, rfl⟩
  · exact ⟨m * x, rfl, by rw [leftMul_node, mul_assoc]⟩

/-- Every endomorphism of the layered digraph is a left multiplication. -/
theorem eq_leftMul [Finite M] {f : Vertex M → Vertex M}
    (hf : (f : Function.End (Vertex M)) ∈ (layered M).End) : ∃ m, f = leftMul m := by
  have base : ∀ x, ∃ y, f (node (LeftCong.eq M) x) = node (LeftCong.eq M) y := by
    intro x
    obtain ⟨y, -, h⟩ := hf (.inr 1) (node (LeftCong.ker 1) x) (node (LeftCong.eq M) x)
      ⟨x, rfl, by rw [mul_one]⟩
    exact ⟨_, h⟩
  choose h hh using base
  have all : ∀ R x, f (node R x) = node R (h x) := by
    intro R
    induction R using LeftCong.induction with
    | h0 => exact hh
    | up R S c ih =>
      intro x
      obtain ⟨y, e, g⟩ := hf (.inl ⟨(R, S), c⟩) (node R x) (node S x) ⟨x, rfl, rfl⟩
      rw [g]
      exact node_eq.mpr (S.1.symm (c.le (node_eq.mp ((ih x).symm.trans e))))
  have right : ∀ x s, h (x * s) = h x * s := by
    intro x s
    obtain ⟨y, e, g⟩ := hf (.inr s) (node (LeftCong.ker s) x)
      (node (LeftCong.eq M) (x * s)) ⟨x, rfl, rfl⟩
    have e' : h x * s = y * s := node_eq.mp ((all _ x).symm.trans e)
    have g' : h (x * s) = y * s := node_eq.mp ((hh _).symm.trans g)
    exact g'.trans e'.symm
  refine ⟨h 1, funext fun v => ?_⟩
  obtain ⟨R, x, rfl⟩ := exists_node v
  rw [all, leftMul_node, ← right, one_mul]

/-- `M` is the endomorphism monoid of its layered digraph. -/
theorem layered_end [Finite M] : Nonempty (M ≃* (layered M).End) := by
  let φ : M →* (layered M).End :=
    { toFun := fun m => ⟨leftMul m, leftMul_mem m⟩
      map_one' := Subtype.ext <| funext fun v => by
        obtain ⟨R, x, rfl⟩ := exists_node v
        change leftMul 1 (node R x) = node R x
        rw [leftMul_node, one_mul]
      map_mul' := fun a b => Subtype.ext <| funext fun v => by
        obtain ⟨R, x, rfl⟩ := exists_node v
        change leftMul (a * b) (node R x) = leftMul a (leftMul b (node R x))
        rw [leftMul_node, leftMul_node, leftMul_node, mul_assoc] }
  refine ⟨MulEquiv.ofBijective φ ⟨fun a b h => ?_, fun f => ?_⟩⟩
  · have := congrFun (congrArg Subtype.val h) (node (LeftCong.eq M) 1)
    have e : a * 1 = b * 1 := node_eq.mp this
    simpa only [mul_one] using e
  · obtain ⟨m, hm⟩ := eq_leftMul f.2
    exact ⟨m, Subtype.ext hm.symm⟩

/-- A finite monoid whose elements are all idempotent is the endomorphism monoid
of a finite nonempty colored digraph in which every vertex has at most one
outgoing arc and at most two incoming arcs of each color. -/
theorem exists_layered {M : Type} [Monoid M] [Finite M] (idem : ∀ x : M, x * x = x) :
    ∃ (V K : Type) (_ : Finite V) (_ : Nonempty V) (_ : Finite K) (D : ColoredDigraph V K),
      (∀ c x y z, D.arc c x y → D.arc c x z → y = z) ∧
      (∀ c x y z t, D.arc c y x → D.arc c z x → D.arc c t x → y = z ∨ y = t ∨ z = t) ∧
      Nonempty (M ≃* D.End) :=
  ⟨Vertex M, Color M, inferInstance, ⟨node (LeftCong.eq M) 1⟩, inferInstance, layered M,
    fun _ _ _ _ => layered_out, fun _ _ _ _ _ => layered_in idem, layered_end⟩

end IdempotentMonoid
