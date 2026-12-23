import Digraph
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Card

/-! Every colored digraph with at most two arcs of each color into and out of
every vertex has the same endomorphism monoid as a digraph with two colors in
which every vertex has an incoming arc, an outgoing arc and at most three arcs. -/

namespace IdempotentMonoid.ColoredDigraph

variable {V : Type} {n : ℕ} (D : ColoredDigraph V (Fin n))

/-- The new vertices: a path of `2 * n` positions for each old vertex, and
connection vertices for the arcs that are present. -/
inductive Node where
  | pos (x : V) (i : Fin (2 * n))
  | send (x : V) (c : Fin n) (h : ∃ y, D.arc c x y)
  | recv (x : V) (c : Fin n) (h : ∃ y, D.arc c y x)

open Node

/-- The new arcs. The first color, `false`, runs along the paths and joins the
connection vertices of an old arc. The second color, `true`, joins the last
position of a path to the first, and the connection vertices to the paths. -/
inductive Arc : Bool → D.Node → D.Node → Prop where
  | step (x i j) (h : j.val = i.val + 1) : Arc false (.pos x i) (.pos x j)
  | close (x i j) (hi : i.val + 1 = 2 * n) (hj : j.val = 0) : Arc true (.pos x i) (.pos x j)
  | send (x c h i) (hi : i.val = 2 * c.val) : Arc true (.pos x i) (.send x c h)
  | recv (x c h i) (hi : i.val = 2 * c.val + 1) : Arc true (.recv x c h) (.pos x i)
  | old {x y c} (h : D.arc c x y) : Arc false (.send x c ⟨y, h⟩) (.recv y c ⟨x, h⟩)

/-- The digraph with two colors. -/
def twoColor : ColoredDigraph D.Node Bool := ⟨D.Arc⟩

instance [Finite V] : Finite D.Node := by
  let f : D.Node → (V × Fin (2 * n)) ⊕ (V × Fin n) ⊕ (V × Fin n)
    | .pos x i => .inl (x, i)
    | .send x c _ => .inr (.inl (x, c))
    | .recv x c _ => .inr (.inr (x, c))
  refine Finite.of_injective f ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [f]

theorem card_le_two {A : Type*} [Finite A] (h : ∀ x y z : A, x = y ∨ x = z ∨ y = z) :
    Nat.card A ≤ 2 := by
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← not_lt, Fintype.two_lt_card_iff]
  rintro ⟨x, y, z, h1, h2, h3⟩
  rcases h x y z with h | h | h <;> contradiction

theorem card_le_one {A : Type*} [Finite A] (h : ∀ x y : A, x = y) : Nat.card A ≤ 1 :=
  Finite.card_le_one_iff_subsingleton.mpr ⟨h⟩

variable {D}

theorem pos_congr {x : V} {i j : Fin (2 * n)} (h : i.val = j.val) :
    (Node.pos x i : D.Node) = .pos x j := by rw [Fin.ext h]

theorem send_congr {x : V} {c d : Fin n} {p q} (h : c.val = d.val) :
    (Node.send x c p : D.Node) = .send x d q := by obtain rfl := Fin.ext h; rfl

theorem recv_congr {x : V} {c d : Fin n} {p q} (h : c.val = d.val) :
    (Node.recv x c p : D.Node) = .recv x d q := by obtain rfl := Fin.ext h; rfl

theorem inl_congr {k : Bool} {u v w : D.Node} {p q} (h : v = w) :
    (Sum.inl ⟨(k, v), p⟩ : D.twoColor.Out u ⊕ D.twoColor.In u) = Sum.inl ⟨(k, w), q⟩ := by
  subst h; rfl

theorem inr_congr {k : Bool} {u v w : D.Node} {p q} (h : v = w) :
    (Sum.inr ⟨(k, v), p⟩ : D.twoColor.Out u ⊕ D.twoColor.In u) = Sum.inr ⟨(k, w), q⟩ := by
  subst h; rfl

theorem twoColor_out (hn : 2 ≤ n) (v : D.Node) : Nonempty (D.twoColor.Out v) := by
  cases v with
  | pos x i =>
    by_cases h : i.val + 1 = 2 * n
    · exact ⟨⟨(true, _), .close x i ⟨0, by omega⟩ h rfl⟩⟩
    · exact ⟨⟨(false, _), .step x i ⟨i.val + 1, by omega⟩ rfl⟩⟩
  | send x c h => exact ⟨⟨(false, _), .old h.choose_spec⟩⟩
  | recv x c h => exact ⟨⟨(true, _), .recv x c h ⟨2 * c.val + 1, by omega⟩ rfl⟩⟩

theorem twoColor_in (hn : 2 ≤ n) (v : D.Node) : Nonempty (D.twoColor.In v) := by
  cases v with
  | pos x i =>
    by_cases h : i.val = 0
    · exact ⟨⟨(true, _), .close x ⟨2 * n - 1, by omega⟩ i (by simp; omega) h⟩⟩
    · exact ⟨⟨(false, _), .step x ⟨i.val - 1, by omega⟩ i (by simp; omega)⟩⟩
  | send x c h => exact ⟨⟨(true, _), .send x c h ⟨2 * c.val, by omega⟩ rfl⟩⟩
  | recv x c h => exact ⟨⟨(false, _), .old h.choose_spec⟩⟩

/-- Every vertex of the new digraph has at most three arcs. -/
theorem twoColor_degree [Finite V]
    (out : ∀ c x y z t, D.arc c x y → D.arc c x z → D.arc c x t → y = z ∨ y = t ∨ z = t)
    (inn : ∀ c x y z t, D.arc c y x → D.arc c z x → D.arc c t x → y = z ∨ y = t ∨ z = t)
    (v : D.Node) :
    Nat.card (D.twoColor.Out v) + Nat.card (D.twoColor.In v) ≤ 3 := by
  cases v with
  | pos x i =>
    rw [← Nat.card_sum]
    -- the colors and directions of the arcs at a position fall into three classes
    let f : D.twoColor.Out (.pos x i) ⊕ D.twoColor.In (.pos x i) → Fin 3
      | .inl ⟨(false, _), _⟩ => 0
      | .inl ⟨(true, _), _⟩ => if i.val % 2 = 0 then 1 else 0
      | .inr ⟨(false, _), _⟩ => 2
      | .inr ⟨(true, _), _⟩ => if i.val % 2 = 0 then 2 else 1
    have hf : Function.Injective f := by
      rintro (⟨⟨_, _⟩, p⟩ | ⟨⟨_, _⟩, p⟩) (⟨⟨_, _⟩, q⟩ | ⟨⟨_, _⟩, q⟩) h <;>
        cases p <;> cases q <;> simp only [f] at h <;>
        first
        | (exfalso; omega)
        | exact absurd h (by decide)
        | (exfalso; split_ifs at h <;> omega)
        | (refine inl_congr (pos_congr ?_); omega)
        | (refine inr_congr (pos_congr ?_); omega)
        | (refine inl_congr (send_congr ?_); omega)
        | (refine inr_congr (recv_congr ?_); omega)
    simpa using Nat.card_le_card_of_injective f hf
  | send x c h =>
    refine Nat.add_le_add (card_le_two ?_) (card_le_one ?_)
    · rintro ⟨⟨_, _⟩, p⟩ ⟨⟨_, _⟩, q⟩ ⟨⟨_, _⟩, r⟩
      cases p with | old p => cases q with | old q => cases r with | old r =>
        rcases out _ _ _ _ _ p q r with h | h | h <;> cases h <;> simp
    · rintro ⟨⟨_, _⟩, p⟩ ⟨⟨_, _⟩, q⟩
      cases p with | send _ _ _ i hi => cases q with | send _ _ _ j hj =>
        obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
        rfl
  | recv x c h =>
    change _ ≤ 1 + 2
    refine Nat.add_le_add (card_le_one ?_) (card_le_two ?_)
    · rintro ⟨⟨_, _⟩, p⟩ ⟨⟨_, _⟩, q⟩
      cases p with | recv _ _ _ i hi => cases q with | recv _ _ _ j hj =>
        obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
        rfl
    · rintro ⟨⟨_, _⟩, p⟩ ⟨⟨_, _⟩, q⟩ ⟨⟨_, _⟩, r⟩
      cases p with | old p => cases q with | old q => cases r with | old r =>
        rcases inn _ _ _ _ _ p q r with h | h | h <;> cases h <;> simp

/-- The map of the new digraph induced by an endomorphism of `D`. -/
def lift (f : D.End) : D.Node → D.Node
  | .pos x i => .pos (f.1 x) i
  | .send x c h => .send (f.1 x) c (h.imp' f.1 fun y e => f.2 c x y e)
  | .recv x c h => .recv (f.1 x) c (h.imp' f.1 fun y e => f.2 c y x e)

theorem lift_mem (f : D.End) : (lift f : Function.End D.Node) ∈ D.twoColor.End := by
  intro k u v e
  cases e with
  | step _ _ _ h => exact .step _ _ _ h
  | close _ _ _ hi hj => exact .close _ _ _ hi hj
  | send _ _ _ _ h => exact .send _ _ _ _ h
  | recv _ _ _ _ h => exact .recv _ _ _ _ h
  | old p => exact .old (f.2 _ _ _ p)

/-- An arc of the first color out of a position leads to the next position. -/
theorem step_of_pos {y : V} {j : Fin (2 * n)} {w : D.Node} (h : D.Arc false (.pos y j) w) :
    ∃ k : Fin (2 * n), k.val = j.val + 1 ∧ w = .pos y k := by
  cases h with
  | step _ _ k h => exact ⟨k, h, rfl⟩

/-- The first vertex of a walk with two arcs of the first color is a position. -/
theorem pos_of_walk {u v w : D.Node} (h : D.Arc false u v) (g : D.Arc false v w) :
    ∃ y j, u = .pos y j := by
  cases h with
  | step y j => exact ⟨y, j, rfl⟩
  | old => cases g

/-- Every endomorphism of the new digraph is induced by one of `D`. -/
theorem eq_lift (hn : 2 ≤ n) {g : D.Node → D.Node}
    (h : (g : Function.End D.Node) ∈ D.twoColor.End) : ∃ f, lift f = g := by
  have arc : ∀ {k u v}, D.Arc k u v → D.Arc k (g u) (g v) := fun e => h _ _ _ e
  have hp : ∀ x, ∃ y, ∀ i, g (.pos x i) = .pos y i := by
    intro x
    obtain ⟨y, j, hj⟩ := pos_of_walk
      (arc (.step x ⟨0, by omega⟩ ⟨1, by omega⟩ rfl))
      (arc (.step x ⟨1, by omega⟩ ⟨2, by omega⟩ rfl))
    have walk : ∀ i (hi : i < 2 * n),
        ∃ k : Fin (2 * n), k.val = j.val + i ∧ g (.pos x ⟨i, hi⟩) = .pos y k := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨j, rfl, hj⟩
      | succ i ih =>
        intro hi
        obtain ⟨k, hk, e⟩ := ih (by omega)
        have := arc (.step x ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl)
        rw [e] at this
        obtain ⟨l, hl, e'⟩ := step_of_pos this
        exact ⟨l, by omega, e'⟩
    have j0 : j.val = 0 := by
      obtain ⟨k, hk, -⟩ := walk (2 * n - 1) (by omega)
      omega
    refine ⟨y, fun i => ?_⟩
    obtain ⟨k, hk, e⟩ := walk i.val i.isLt
    rw [e, show k = i from Fin.ext (by omega)]
  choose f hf using hp
  have fs : ∀ x c p, ∃ q, g (.send x c p) = .send (f x) c q := by
    intro x c p
    have e := arc (.send x c p ⟨2 * c.val, by omega⟩ rfl)
    rw [hf] at e
    generalize g (.send x c p) = w at e
    cases e with
    | close _ _ _ hi => exact absurd hi (by simp only; omega)
    | send _ d q _ hd =>
      obtain rfl : c = d := Fin.ext (by simp only at hd; omega)
      exact ⟨q, rfl⟩
  have fr : ∀ x c p, ∃ q, g (.recv x c p) = .recv (f x) c q := by
    intro x c p
    have e := arc (.recv x c p ⟨2 * c.val + 1, by omega⟩ rfl)
    rw [hf] at e
    generalize g (.recv x c p) = w at e
    cases e with
    | close _ _ _ _ hj => exact absurd hj (by simp only; omega)
    | recv _ d q _ hd =>
      obtain rfl : c = d := Fin.ext (by simp only at hd; omega)
      exact ⟨q, rfl⟩
  have hf' : (f : Function.End V) ∈ D.End := by
    intro c x y e
    have he := arc (.old e)
    rw [(fs x c _).choose_spec, (fr y c _).choose_spec] at he
    cases he
    assumption
  refine ⟨⟨f, hf'⟩, funext fun v => ?_⟩
  cases v with
  | pos x i => exact (hf x i).symm
  | send x c p => exact (fs x c p).choose_spec.symm
  | recv x c p => exact (fr x c p).choose_spec.symm

/-- `D` and the new digraph have isomorphic endomorphism monoids. -/
theorem twoColor_end (hn : 2 ≤ n) : Nonempty (D.End ≃* D.twoColor.End) := by
  let φ : D.End →* D.twoColor.End :=
    { toFun := fun f => ⟨lift f, lift_mem f⟩
      map_one' := Subtype.ext <| funext fun v => by cases v <;> rfl
      map_mul' := fun f g => Subtype.ext <| funext fun v => by cases v <;> rfl }
  refine ⟨MulEquiv.ofBijective φ ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · refine Subtype.ext (funext fun x => ?_)
    exact (Node.pos.inj (congrFun (congrArg Subtype.val h) (.pos x ⟨0, by omega⟩))).1
  · obtain ⟨f, hf⟩ := eq_lift hn g.2
    exact ⟨f, Subtype.ext hf⟩

/-- The same for any finite set of colors. -/
theorem exists_twoColor {V K : Type} [Finite V] [Finite K] (D : ColoredDigraph V K)
    (out : ∀ c x y z t, D.arc c x y → D.arc c x z → D.arc c x t → y = z ∨ y = t ∨ z = t)
    (inn : ∀ c x y z t, D.arc c y x → D.arc c z x → D.arc c t x → y = z ∨ y = t ∨ z = t) :
    ∃ (W : Type) (_ : Finite W) (E : ColoredDigraph W Bool),
      (Nonempty V → Nonempty W) ∧
      (∀ v, Nonempty (E.Out v)) ∧ (∀ v, Nonempty (E.In v)) ∧
      (∀ v, Nat.card (E.Out v) + Nat.card (E.In v) ≤ 3) ∧ Nonempty (D.End ≃* E.End) := by
  -- number the colors and add two unused ones
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  let ι : K → Fin (m + 2) := fun c => Fin.castAdd 2 (e c)
  have hι : Function.Injective ι := (Fin.castAdd_injective m 2).comp e.injective
  let F : ColoredDigraph V (Fin (m + 2)) := ⟨fun i x y => ∃ c, ι c = i ∧ D.arc c x y⟩
  have hF : D.End = F.End := by
    ext f
    constructor
    · rintro h _ x y ⟨c, rfl, a⟩
      exact ⟨c, rfl, h c x y a⟩
    · intro h c x y a
      obtain ⟨d, hd, b⟩ := h (ι c) x y ⟨c, rfl, a⟩
      exact hι hd ▸ b
  refine ⟨F.Node, inferInstance, F.twoColor, fun ⟨x⟩ => ⟨.pos x ⟨0, by omega⟩⟩,
    twoColor_out (by omega), twoColor_in (by omega), twoColor_degree ?_ ?_,
    hF ▸ twoColor_end (by omega)⟩
  · rintro _ x y z t ⟨c, rfl, p⟩ ⟨d, hd, q⟩ ⟨d', hd', r⟩
    cases hι hd; cases hι hd'
    exact out c x y z t p q r
  · rintro _ x y z t ⟨c, rfl, p⟩ ⟨d, hd, q⟩ ⟨d', hd', r⟩
    cases hι hd; cases hι hd'
    exact inn c x y z t p q r

end IdempotentMonoid.ColoredDigraph
