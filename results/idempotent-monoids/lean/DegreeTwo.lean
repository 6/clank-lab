import Binary
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Graphs of maximum degree at most two have endomorphisms that are not
idempotent, apart from the graphs with at most one vertex. -/

namespace IdempotentMonoid

/-! `Trail E P a b R` says that the relation `R` orients edges of `E` on the
set `P` in the way a path from `a` to `b` does: every point of `P` but `b` has a
unique successor and every point but `a` a unique predecessor. Further directed
cycles in `P` are allowed and do no harm. -/
variable {W : Type*} {E R : W → W → Prop} {P : W → Prop} {a b : W}

structure Trail (E : W → W → Prop) (P : W → Prop) (a b : W)
    (R : W → W → Prop) : Prop where
  start : P a
  last : P b
  ne : a ≠ b
  edge : ∀ {x y}, R x y → P x ∧ P y ∧ E x y
  forward : ∀ {x}, P x → x ≠ b → ∃ y, R x y
  backward : ∀ {x}, P x → x ≠ a → ∃ y, R y x
  noIn : ∀ x, ¬R x a
  noOut : ∀ x, ¬R b x
  uniq : ∀ {x y z}, R x y → R x z → y=z
  uniqBack : ∀ {x y z}, R y x → R z x → y=z
  noRev : ∀ {x y}, R x y → ¬R y x

theorem Trail.reverse (c : Trail E P a b R) (s : ∀ x y, E x y → E y x) :
    Trail E P b a (fun x y => R y x) :=
  ⟨c.last,c.start,c.ne.symm,fun h =>
    ⟨(c.edge h).2.1,(c.edge h).1,s _ _ (c.edge h).2.2⟩,
    c.backward,c.forward,c.noOut,c.noIn,c.uniqBack,c.uniq,c.noRev⟩

theorem Trail.extend (c : Trail E P a b R) {z : W} (hz : ¬P z) (ez : E b z) :
    Trail E (fun x => P x ∨ x=z) a z (fun x y => R x y ∨ x=b ∧ y=z) := by
  have ha := c.start
  have hb := c.last
  have ed := @c.edge
  have nIn := c.noIn
  have nOut := c.noOut
  have u := @c.uniq
  have v := @c.uniqBack
  have nr := @c.noRev
  constructor
  · exact .inl ha
  · exact .inr rfl
  · grind
  · grind
  · intro x hx h
    by_cases e : x = b
    · exact ⟨z,.inr ⟨e,rfl⟩⟩
    obtain ⟨y,r⟩ := c.forward (hx.resolve_right h) e
    exact ⟨y,.inl r⟩
  · rintro x (hx|rfl) h
    · obtain ⟨y,r⟩ := c.backward hx h
      exact ⟨y,.inl r⟩
    · exact ⟨b,.inr ⟨rfl,rfl⟩⟩
  all_goals grind

theorem singleEdge (h : E a b) (ne : a ≠ b) :
    Trail E (fun x => x=a ∨ x=b) a b (fun x y => x=a ∧ y=b) := by
  constructor
  · exact .inl rfl
  · exact .inr rfl
  · exact ne
  · grind
  · exact fun hx hn => ⟨b,hx.resolve_right hn,rfl⟩
  · exact fun hx hn => ⟨a,rfl,hx.resolve_left hn⟩
  all_goals grind


/-- A symmetric irreflexive relation with an edge, in which no point has three
distinct neighbors, is preserved by a map that is not idempotent. -/
theorem shift [Finite W] (loop : ∀ x, ¬E x x) (s : ∀ x y, E x y → E y x)
    (d : ∀ x i j k, E x i → E x j → E x k → i = j ∨ i = k ∨ j = k)
    {u v : W} (e : E u v) :
    ∃ f : W → W, (∀ x y, E x y → E (f x) (f y)) ∧ f ∘ f ≠ f := by
  classical
  have ne : u ≠ v := fun h => loop v (h ▸ e)
  obtain ⟨P, ⟨a, b, R, c⟩, maxi⟩ := exists_minimal
    (fun Q => ∃ i j S, Trail E Q i j S) (fun Q T => ∀ x, T x → Q x)
    (fun l r x h => l x (r x h)) ⟨_, u, v, _, singleEdge e ne⟩
  have ends {i j z : W} {S} (t : Trail E P i j S) (h : E j z) : P z := by
    apply Classical.byContradiction
    intro out
    exact out (maxi _ ⟨i,z,_,t.extend out h⟩ (fun _ h' => .inl h') z (.inr rfl))
  have endpoint {x y} (px : P x) (h : E x y) (r : ¬R x y) (l : ¬R y x) :
      x = a ∨ x = b := by
    by_cases ha : x = a
    · exact .inl ha
    right
    apply Classical.byContradiction
    intro hb
    obtain ⟨i,hi⟩ := c.backward px ha
    obtain ⟨j,hj⟩ := c.forward px hb
    rcases d x i j y (s _ _ (c.edge hi).2.2) (c.edge hj).2.2 h with eq|eq|eq
    · exact c.noRev hi (eq ▸ hj)
    · exact l (eq ▸ hi)
    · exact r (eq ▸ hj)
  have closed {x y} (px : P x) (h : E x y) : P y := by
    by_cases r : R x y
    · exact (c.edge r).2.1
    by_cases l : R y x
    · exact (c.edge l).1
    rcases endpoint px h r l with rfl|rfl
    · exact ends (c.reverse s) h
    · exact ends c h
  -- Move along each arrow, closing up if possible and bouncing back otherwise.
  have chooseNext (x : W) : ∃ y, (¬P x → y=x) ∧ (P x → P y ∧ E x y) ∧
      (∀ z, R x z → y=z) ∧ (x=b → E b a → y=a) := by
    by_cases px : P x
    · by_cases xb : x=b
      · subst x
        by_cases h : E b a
        · exact ⟨a,fun hn => absurd px hn,fun _ => ⟨c.start,h⟩,
            fun z r => absurd r (c.noOut z),fun _ _ => rfl⟩
        obtain ⟨z,hz⟩ := c.backward px c.ne.symm
        exact ⟨z,fun hn => absurd px hn,fun _ => ⟨(c.edge hz).1,s _ _ (c.edge hz).2.2⟩,
          fun i r => absurd r (c.noOut i),fun _ h' => absurd h' h⟩
      obtain ⟨z,hz⟩ := c.forward px xb
      exact ⟨z,fun hn => absurd px hn,fun _ => (c.edge hz).2,
        fun _ r => c.uniq hz r,fun h => absurd h xb⟩
    exact ⟨x,fun _ => rfl,fun p => absurd p px,
      fun _ r => absurd (c.edge r).1 px,fun h => absurd (h.symm ▸ c.last) px⟩
  let f := fun x => Classical.choose (chooseNext x)
  have spec (x) := Classical.choose_spec (chooseNext x)
  have moves {x} (h : P x) : P (f x) ∧ E x (f x) := (spec x).2.1 h
  have step {x y} (r : R x y) : E (f x) (f y) := by
    have eq : f x = y := (spec x).2.2.1 y r
    rw [eq]
    exact (moves (c.edge r).2.1).2
  have wrap (h : E b a) : E (f b) (f a) := by
    have eq : f b = a := (spec b).2.2.2 rfl h
    rw [eq]
    exact (moves c.start).2
  refine ⟨f,?_,?_⟩
  · intro x y h
    by_cases px : P x
    · by_cases r : R x y
      · exact step r
      by_cases l : R y x
      · exact s _ _ (step l)
      have ex := endpoint px h r l
      have ey := endpoint (closed px h) (s _ _ h) l r
      rcases ex with rfl|rfl <;> rcases ey with h'|h' <;> subst y
      · exact absurd h (loop _)
      · exact s _ _ (wrap (s _ _ h))
      · exact wrap h
      · exact absurd h (loop _)
    have py : ¬P y := fun hy => px (closed hy (s _ _ h))
    have fx : f x = x := (spec x).1 px
    have fy : f y = y := (spec y).1 py
    rwa [fx,fy]
  · intro eq
    have e' : f (f a) = f a := congrFun eq a
    have h := (moves (moves c.start).1).2
    rw [e'] at h
    exact loop (f a) h

/-- A graph of maximum degree at most two and with at least two vertices has an
endomorphism that is not idempotent. -/
theorem exists_not_idempotent [Fintype W] [Nontrivial W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 2) : ∃ f : G →g G, f * f ≠ f := by
  classical
  by_cases e : ∃ u v, G.Adj u v
  · obtain ⟨u, v, e⟩ := e
    have d : ∀ x i j k, G.Adj x i → G.Adj x j → G.Adj x k → i = j ∨ i = k ∨ j = k := by
      intro x i j k hi hj hk
      by_contra n
      push Not at n
      have := (G.degree_le_maxDegree x).trans h
      rw [← G.card_neighborFinset_eq_degree] at this
      refine this.not_gt (Finset.two_lt_card_iff.mpr ⟨i, j, k, ?_⟩)
      simpa using ⟨hi, hj, hk, n⟩
    obtain ⟨f, hf, n⟩ := shift (fun x => G.irrefl) (fun x y h => h.symm) d e
    exact ⟨⟨f, fun {x y} h => hf x y h⟩, fun k => n (congrArg DFunLike.coe k)⟩
  · obtain ⟨u, v, ne⟩ := exists_pair_ne W
    refine ⟨⟨Equiv.swap u v, fun {x y} h => absurd ⟨x, y, h⟩ e⟩, fun k => ne ?_⟩
    have := DFunLike.congr_fun k u
    change Equiv.swap u v (Equiv.swap u v u) = Equiv.swap u v u at this
    simpa using this

end IdempotentMonoid
