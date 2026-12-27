import BoundedTreewidth.Basic

/-!
# Recovering a graph from its decorated version

Attach connected graphs at the vertices of `J`, and mark some vertices of `J`. If no single
vertex separates another vertex of `J` from all marks, the marked result determines `J` and the
attached rooted graphs.
-/

namespace BTW

/-- `x` and `y` are joined by a walk that avoids `w`. -/
def Avoid {V : Type} (G : SimpleGraph V) (w x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ w ∧ b ≠ w) x y

/-- No single other vertex separates `x` from all the marks. -/
def IsCore {V ι : Type} (G : SimpleGraph V) (mk : ι → V) (x : V) : Prop :=
  ∀ w, w ≠ x → ∃ i, mk i ≠ w ∧ Avoid G w x (mk i)

theorem rtg_lift {V W : Type} {r : V → V → Prop} {p : W → W → Prop} (f : V → W)
    (h : ∀ a b, r a b → p (f a) (f b)) {x y : V} (hxy : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen p (f x) (f y) := by
  induction hxy with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

theorem Avoid.map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : Function.Injective f) (h : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) {w x y : V}
    (p : Avoid G w x y) : Avoid H (f w) (f x) (f y) :=
  rtg_lift f (fun a b h' => ⟨h a b h'.1, hf.ne h'.2.1, hf.ne h'.2.2⟩) p

theorem IsCore.map_iso {V W ι : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {mk : ι → V} {mk' : ι → W} (hm : ∀ i, φ (mk i) = mk' i) {x : V} (hx : IsCore G mk x) :
    IsCore H mk' (φ x) := by
  intro w hw
  obtain ⟨i, h1, h2⟩ := hx (φ.symm w) (fun h => hw (by rw [← h]; simp))
  refine ⟨i, fun h => h1 (by rw [← h, ← hm]; simp), ?_⟩
  have := Avoid.map (H := H) φ φ.injective (fun a b h => φ.map_adj_iff.2 h) h2
  simpa [hm] using this

section
variable {A ι : Type} {J : SimpleGraph A} {s : A → ℕ} {c : ∀ a, SimpleGraph (Fin (s a + 1))}

/-- The copy of `a` in the decorated graph. -/
def rt (s : A → ℕ) (a : A) : Σ a, Fin (s a + 1) := ⟨a, 0⟩

theorem rt_eta {x : Σ a, Fin (s a + 1)} (h : x.2 = 0) : rt s x.1 = x :=
  Sigma.ext rfl (heq_of_eq h.symm)

theorem rt_injective : Function.Injective (rt s) := fun _ _ h => congrArg Sigma.fst h

theorem attach_rt {a b : A} : (attach J s c).Adj (rt s a) (rt s b) ↔ J.Adj a b := by
  constructor
  · intro h
    generalize hx : rt s a = x at h
    generalize hy : rt s b = y at h
    change AttachAdj J s c x y at h
    cases h with
    | color h =>
      cases hx; cases hy; exact ((c _).loopless.irrefl _ h).elim
    | base h => cases hx; cases hy; exact h
  · exact fun h => .base h

theorem attach_fiber {a : A} {i j : Fin (s a + 1)} :
    (attach J s c).Adj ⟨a, i⟩ ⟨a, j⟩ ↔ (c a).Adj i j := by
  constructor
  · intro h
    generalize hx : (⟨a, i⟩ : Σ a, Fin (s a + 1)) = x at h
    generalize hy : (⟨a, j⟩ : Σ a, Fin (s a + 1)) = y at h
    change AttachAdj J s c x y at h
    cases h with
    | color h => cases hx; cases hy; exact h
    | base h => cases hx; cases hy; exact (J.loopless.irrefl _ h).elim
  · exact fun h => .color h

/-- Adjacent vertices lie over the same vertex of `J`, or are both copies of vertices of `J`. -/
theorem attach_adj_cases {x y : Σ a, Fin (s a + 1)} (h : (attach J s c).Adj x y) :
    x.1 = y.1 ∨ (x.2 = 0 ∧ y.2 = 0) := by
  change AttachAdj J s c x y at h
  cases h with
  | color h => exact .inl rfl
  | base h => exact .inr ⟨rfl, rfl⟩

/-- The vertices over `x.1` other than the root are closed under steps avoiding the root. -/
theorem fiber_closed {x : Σ a, Fin (s a + 1)} (h0 : x.2 ≠ 0) (y : Σ a, Fin (s a + 1))
    (hy : Avoid (attach J s c) (rt s x.1) x y) : y.1 = x.1 ∧ y.2 ≠ 0 := by
  induction hy with
  | refl => exact ⟨rfl, h0⟩
  | tail _ hstep ih =>
    obtain ⟨hadj, -, hne⟩ := hstep
    rename_i y z _
    rcases attach_adj_cases hadj with h | ⟨h, -⟩
    · have h' : z.1 = x.1 := h.symm.trans ih.1
      exact ⟨h', fun hz => hne (by rw [← rt_eta hz, h'])⟩
    · exact (ih.2 h).elim

variable {mk : ι → A}

theorem isCore_attach (hJ : ∀ a, IsCore J mk a) (hA : Nontrivial A) (x : Σ a, Fin (s a + 1)) :
    IsCore (attach J s c) (fun i => rt s (mk i)) x ↔ x.2 = 0 := by
  constructor
  · intro hx
    by_contra h0
    obtain ⟨i, h1, h2⟩ := hx (rt s x.1) (fun h => h0 (by rw [← h]; rfl))
    exact (fiber_closed h0 _ h2).2 rfl
  · intro h0 w hw
    obtain ⟨a, rfl⟩ : ∃ a, rt s a = x := ⟨_, rt_eta h0⟩
    by_cases hw0 : w.2 = 0
    · obtain ⟨b, rfl⟩ : ∃ b, rt s b = w := ⟨_, rt_eta hw0⟩
      obtain ⟨i, h1, h2⟩ := hJ a b (fun h => hw (by rw [h]))
      exact ⟨i, rt_injective.ne h1,
        Avoid.map (rt s) rt_injective (fun a b h => attach_rt.2 h) h2⟩
    · obtain ⟨b, hb⟩ := exists_ne a
      obtain ⟨i, h1, h2⟩ := hJ a b hb
      have hne : ∀ a, rt s a ≠ w := fun a h => hw0 (by rw [← h]; rfl)
      exact ⟨i, hne _, rtg_lift (rt s)
        (fun a b h => ⟨attach_rt.2 h.1, hne _, hne _⟩) h2⟩

end

section
variable {A A' ι : Type} {J : SimpleGraph A} {s : A → ℕ} {c : ∀ a, SimpleGraph (Fin (s a + 1))}
  {J' : SimpleGraph A'} {s' : A' → ℕ} {c' : ∀ a, SimpleGraph (Fin (s' a + 1))}
  {mk : ι → A} {mk' : ι → A'}

/-- An isomorphism of the decorated graphs that maps the copy of `J` to the copy of `J'` comes from
an isomorphism of `J` and `J'` and rooted isomorphisms of the attached graphs. -/
theorem recover_of_core (hc : ∀ a, (c a).Connected) (Φ : attach J s c ≃g attach J' s' c')
    (core : ∀ x, x.2 = 0 ↔ (Φ x).2 = 0) :
    ∃ e : A ≃ A', (∀ a b, J.Adj a b ↔ J'.Adj (e a) (e b)) ∧
      ∀ a, ∃ φ : c a ≃g c' (e a), φ 0 = 0 ∧ ∀ i, Φ ⟨a, i⟩ = ⟨e a, φ i⟩ := by
  have h1 : ∀ a, rt s' (Φ (rt s a)).1 = Φ (rt s a) := fun a => rt_eta ((core _).1 rfl)
  have h2 : ∀ a, rt s (Φ.symm (rt s' a)).1 = Φ.symm (rt s' a) := fun a =>
    rt_eta ((core _).2 (by rw [Φ.apply_symm_apply]; rfl))
  let e : A ≃ A' :=
    { toFun := fun a => (Φ (rt s a)).1
      invFun := fun a => (Φ.symm (rt s' a)).1
      left_inv := fun a => by
        have : Φ.symm (rt s' (Φ (rt s a)).1) = rt s a := by rw [h1]; simp
        simp only [this]; rfl
      right_inv := fun a => by
        have : Φ (rt s (Φ.symm (rt s' a)).1) = rt s' a := by rw [h2]; simp
        simp only [this]; rfl }
  have he : ∀ a, Φ (rt s a) = rt s' (e a) := fun a => (h1 a).symm
  have hadj : ∀ a b, J.Adj a b ↔ J'.Adj (e a) (e b) := by
    intro a b
    rw [← attach_rt (s := s) (c := c), ← attach_rt (s := s') (c := c'), ← he, ← he]
    exact Φ.map_adj_iff.symm
  -- vertices over `a` go to vertices over `e a`
  have fib : ∀ a i, (Φ ⟨a, i⟩).1 = e a := by
    intro a i
    obtain ⟨p⟩ := (hc a).preconnected 0 i
    have : ∀ (j k : Fin (s a + 1)) (p : (c a).Walk j k), (Φ ⟨a, j⟩).1 = e a →
        (Φ ⟨a, k⟩).1 = e a := by
      intro j k p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        rename_i u v w _
        intro hu
        apply ih
        have hh : (attach J' s' c').Adj (Φ ⟨a, u⟩) (Φ ⟨a, v⟩) :=
          Φ.map_adj_iff.2 (attach_fiber.2 h)
        rcases attach_adj_cases hh with h' | ⟨h', h''⟩
        · rw [← h', hu]
        · have hu0 := (core ⟨a, u⟩).2 h'
          have hv0 := (core ⟨a, v⟩).2 h''
          have : u = v := hu0.trans hv0.symm
          exact ((c a).ne_of_adj h this).elim
    exact this 0 i p rfl
  have fib' : ∀ x, (Φ x).1 = e x.1 := fun ⟨a, i⟩ => fib a i
  refine ⟨e, hadj, fun a => ?_⟩
  let ψ : Fin (s a + 1) ≃ Fin (s' (e a) + 1) :=
    (Equiv.sigmaSubtype (β := fun a => Fin (s a + 1)) a).symm.trans
      ((Φ.toEquiv.subtypeEquiv (p := fun x => x.1 = a) (q := fun y => y.1 = e a)
        (fun x => by
          change _ ↔ (Φ x).1 = e a
          rw [fib', e.apply_eq_iff_eq])).trans
        (Equiv.sigmaSubtype (β := fun a => Fin (s' a + 1)) (e a)))
  have hψ : ∀ i, (⟨e a, ψ i⟩ : Σ a, Fin (s' a + 1)) = Φ ⟨a, i⟩ := by
    intro i
    have := congrArg Subtype.val ((Equiv.sigmaSubtype (β := fun a => Fin (s' a + 1))
      (e a)).symm_apply_apply ⟨Φ ⟨a, i⟩, fib a i⟩)
    exact this
  refine ⟨⟨ψ, fun {i j} => ?_⟩, ?_, fun i => (hψ i).symm⟩
  · rw [← attach_fiber (J := J'), hψ, hψ, Φ.map_adj_iff, attach_fiber]
  · have h := hψ 0
    have h3 : Φ ⟨a, 0⟩ = ⟨e a, 0⟩ := he a
    rw [h3] at h
    exact eq_of_heq (Sigma.mk.inj h).2

/-- An isomorphism of the decorated graphs that respects the marks comes from an isomorphism of
the underlying graphs and rooted isomorphisms of the attached graphs. -/
theorem recover (hc : ∀ a, (c a).Connected)
    (hJ : ∀ a, IsCore J mk a) (hJ' : ∀ a, IsCore J' mk' a)
    (hA : Nontrivial A) (hA' : Nontrivial A')
    (Φ : attach J s c ≃g attach J' s' c')
    (hΦ : ∀ i, Φ (rt s (mk i)) = rt s' (mk' i)) :
    ∃ e : A ≃ A', (∀ a b, J.Adj a b ↔ J'.Adj (e a) (e b)) ∧ (∀ i, e (mk i) = mk' i) ∧
      ∀ a, ∃ φ : c a ≃g c' (e a), φ 0 = 0 := by
  have hΦs : ∀ i, Φ.symm (rt s' (mk' i)) = rt s (mk i) := fun i => by rw [← hΦ]; simp
  obtain ⟨e, he, hφ⟩ := recover_of_core hc Φ fun x => by
    rw [← isCore_attach (c := c) hJ hA, ← isCore_attach (c := c') hJ' hA']
    refine ⟨IsCore.map_iso Φ hΦ, fun h => ?_⟩
    have := IsCore.map_iso Φ.symm hΦs h
    simpa using this
  refine ⟨e, he, fun i => ?_, fun a => ?_⟩
  · obtain ⟨φ, h0, h1⟩ := hφ (mk i)
    have h2 := h1 0
    rw [h0] at h2
    exact congrArg Sigma.fst (h2.symm.trans (hΦ i))
  · obtain ⟨φ, h0, -⟩ := hφ a
    exact ⟨φ, h0⟩

end

end BTW
