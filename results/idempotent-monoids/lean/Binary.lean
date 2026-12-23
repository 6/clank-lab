import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.WellFounded

/-! Minimal congruences of actions of finite idempotent monoids. -/

namespace IdempotentMonoid

/-- A nonempty predicate on a finite type has a minimal element for any
transitive relation. -/
theorem exists_minimal {A : Type*} [Finite A] (p : A → Prop) (le : A → A → Prop)
    (tr : ∀ {x y z}, le x y → le y z → le x z) (hp : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → le b a → le a b := by
  let lt : A → A → Prop := fun x y => le x y ∧ ¬ le y x
  have : IsTrans A lt := ⟨fun x y z h g => ⟨tr h.1 g.1, fun k => h.2 (tr g.1 k)⟩⟩
  have : Std.Irrefl lt := ⟨fun x h => h.2 h.1⟩
  have wf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
  obtain ⟨a, pa, ha⟩ := wf.has_min {a | p a} hp
  exact ⟨a, pa, fun b pb hb => by_contra fun h => ha b pb ⟨hb, h⟩⟩

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- If `θ` is a minimal nontrivial congruence, then a map that does not
separate the translates of one nontrivial `θ`-pair is constant on `θ`-classes. -/
theorem constant_on_classes {θ : Setoid X}
    (inv : ∀ (m : M) x y, θ x y → θ (m • x) (m • y))
    (min : ∀ η : Setoid X, (∀ (m : M) x y, η x y → η (m • x) (m • y)) →
      η ≤ θ → η = ⊥ ∨ η = θ)
    {Y : Type*} (F : X → Y) {u v : X} (uv : θ u v) (ne : u ≠ v)
    (h : ∀ m : M, F (m • u) = F (m • v)) {x y : X} (xy : θ x y) : F x = F y := by
  let η : Setoid X :=
    { r := fun x y => θ x y ∧ ∀ m : M, F (m • x) = F (m • y)
      iseqv := ⟨fun x => ⟨θ.refl x, fun _ => rfl⟩,
        fun h => ⟨θ.symm h.1, fun m => (h.2 m).symm⟩,
        fun h g => ⟨θ.trans h.1 g.1, fun m => (h.2 m).trans (g.2 m)⟩⟩ }
  have hη : ∀ (m : M) x y, η x y → η (m • x) (m • y) := fun m x y h =>
    ⟨inv m x y h.1, fun k => by simpa only [mul_smul] using h.2 (k * m)⟩
  rcases min η hη (fun _ _ h => h.1) with e | e
  · have : η u v := ⟨uv, h⟩
    rw [e] at this
    exact absurd this ne
  · have : η x y := e ▸ xy
    simpa only [one_smul] using this.2 1

/-- Let a finite monoid whose elements are all idempotent act on a set. Every
class of a minimal nontrivial congruence has at most two elements. -/
theorem minimal_congruence_binary [Finite M] (idem : ∀ m : M, m * m = m)
    (θ : Setoid X)
    (inv : ∀ (m : M) x y, θ x y → θ (m • x) (m • y)) (ne : θ ≠ ⊥)
    (min : ∀ η : Setoid X, (∀ (m : M) x y, η x y → η (m • x) (m • y)) →
      η ≤ θ → η = ⊥ ∨ η = θ) :
    ∀ x y z, θ x y → θ x z → x = y ∨ x = z ∨ y = z := by
  -- `sep m`: the element `m` separates some `θ`-pair
  let sep : M → Prop := fun m => ∃ x y, θ x y ∧ m • x ≠ m • y
  have ex : ∃ m, sep m := by
    by_contra h
    refine ne (le_bot_iff.mp fun {x y} xy => ?_)
    by_contra n
    exact h ⟨1, x, y, xy, by simpa only [one_smul] using (show x ≠ y from n)⟩
  let le : M → M → Prop := fun f e => f * e = f ∧ e * f = f
  have tr : ∀ {x y z}, le x y → le y z → le x z := by
    intro x y z h g
    refine ⟨?_, ?_⟩
    · rw [← h.1, mul_assoc, g.1]
    · rw [← h.2, ← mul_assoc, g.2]
  obtain ⟨e, ⟨u₀, v₀, uv₀, huv⟩, hmin⟩ := exists_minimal sep le tr ex
  -- `e * k * e` is `e` or separates nothing
  have key : ∀ k, sep (e * k * e) → e * k * e = e := by
    intro k hk
    have lo : le (e * k * e) e :=
      ⟨by rw [mul_assoc, idem], by rw [← mul_assoc, ← mul_assoc, idem]⟩
    exact lo.2.symm.trans (hmin _ hk lo).1
  -- every nontrivial pair is separated by some `e * m`
  have move : ∀ {f : M} {u v}, sep f → θ u v → u ≠ v →
      ∃ m : M, (f * m) • u ≠ (f * m) • v := by
    rintro f u v ⟨x, y, xy, hxy⟩ uv n
    by_contra h
    push Not at h
    exact hxy (constant_on_classes inv min (fun x => f • x) uv n
      (fun m => by simpa only [mul_smul] using h m) xy)
  have se : sep e := ⟨u₀, v₀, uv₀, huv⟩
  obtain ⟨a, ha⟩ : ∃ a, a = e • u₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = e • v₀ := ⟨_, rfl⟩
  have ea : e • a = a := by rw [ha, ← mul_smul, idem]
  have eb : e • b = b := by rw [hb, ← mul_smul, idem]
  have ab : θ a b := by rw [ha, hb]; exact inv e _ _ uv₀
  have nab : a ≠ b := by rw [ha, hb]; exact huv
  have sand : ∀ k, (e * k) • a ≠ (e * k) • b → e * k * e = e := by
    intro k h
    refine key k ⟨a, b, ab, ?_⟩
    rwa [mul_smul (e * k), ea, mul_smul (e * k), eb]
  -- a translate `k • a ≠ k • b` forces `e * k * e = e`
  have edge : ∀ k : M, k • a ≠ k • b → e * k * e = e := by
    intro k h
    obtain ⟨m, hm⟩ := move se (inv k _ _ ab) h
    have h1 : e * (m * k) * e = e := by
      apply sand
      simpa only [mul_smul] using hm
    calc e * k * e = e * (m * k) * e * k * e := by rw [h1]
      _ = e * m * (k * e * (k * e)) := by simp only [mul_assoc]
      _ = e := by rw [idem]; simpa only [mul_assoc] using h1
  -- if `e * m` separates something, then `e * m * e = e`
  have back : ∀ m, sep (e * m) → e * m * e = e := by
    intro m h
    obtain ⟨k, hk⟩ := move h ab nab
    have h1 : e * (m * k) * e = e := by
      apply sand
      simpa only [mul_assoc] using hk
    calc e * m * e = e * m * (e * (m * k) * e) := by rw [h1]
      _ = e * m * (e * m) * k * e := by simp only [mul_assoc]
      _ = e := by rw [idem]; simpa only [mul_assoc] using h1
  have both : ∀ m k : M, sep (e * m) → k • a ≠ k • b → e * m * k * e = e := by
    intro m k hm hk
    have h1 := back m hm
    have h2 := edge k hk
    calc e * m * k * e = (e * k * e) * m * k * (e * m * e) := by rw [h1, h2]
      _ = e * ((k * e * m) * (k * e * m)) * e := by simp only [mul_assoc]
      _ = (e * k * e) * m * e := by rw [idem]; simp only [mul_assoc]
      _ = e := by rw [h2, h1]
  -- a point of a nontrivial class is `k • a` or `k • b` with `k • a ≠ k • b`
  have cover : ∀ {x y}, θ x y → x ≠ y →
      ∃ k : M, k • a ≠ k • b ∧ (x = k • a ∨ x = k • b) := by
    intro x y xy n
    by_contra h
    push Not at h
    suffices h' : (x = x) = (y = x) from n (h'.mp rfl).symm
    refine constant_on_classes inv min (fun t => (t = x)) ab nab (fun m => ?_) xy
    by_cases hm : m • a = m • b
    · simp only [hm]
    · obtain ⟨h1, h2⟩ := h m hm
      exact propext ⟨fun h => absurd h.symm h1, fun h => absurd h.symm h2⟩
  -- on nontrivial classes `e` takes the values `a` and `b` only, and
  -- `e * m` agrees with `e` unless it separates nothing
  have value : ∀ {x y}, θ x y → x ≠ y → (e • x = a ∨ e • x = b) ∧
      ∀ m, sep (e * m) → (e * m) • x = e • x := by
    intro x y xy n
    obtain ⟨k, hk, hx⟩ := cover xy n
    have h1 := edge k hk
    have on : ∀ {c : X}, e • c = c → e • k • c = c := fun {c} hc => by
      conv_lhs => rw [← hc, ← mul_smul, ← mul_smul, h1]
      exact hc
    have on' : ∀ m, sep (e * m) → ∀ {c : X}, e • c = c → (e * m) • k • c = c :=
      fun m hm {c} hc => by
        conv_lhs => rw [← hc, ← mul_smul, ← mul_smul, both m k hm hk]
        exact hc
    rcases hx with rfl | rfl
    · exact ⟨.inl (on ea), fun m hm => (on' m hm ea).trans (on ea).symm⟩
    · exact ⟨.inr (on eb), fun m hm => (on' m hm eb).trans (on eb).symm⟩
  -- hence `e` is injective on each class
  have inj : ∀ {x y}, θ x y → x ≠ y → e • x ≠ e • y := by
    intro x y xy n h
    obtain ⟨m, hm⟩ := move se xy n
    have hs : sep (e * m) := ⟨x, y, xy, hm⟩
    exact hm (((value xy n).2 m hs).trans
      (h.trans ((value (θ.symm xy) n.symm).2 m hs).symm))
  intro x y z xy xz
  by_contra h
  push Not at h
  obtain ⟨n1, n2, n3⟩ := h
  have yz := θ.trans (θ.symm xy) xz
  have i1 := inj xy n1
  have i2 := inj xz n2
  have i3 := inj yz n3
  rcases (value xy n1).1 with p | p <;> rcases (value (θ.symm xy) n1.symm).1 with q | q <;>
    rcases (value (θ.symm xz) n2.symm).1 with r | r <;> simp_all

end IdempotentMonoid
