import Reduction

namespace PegProduct

def framed (f : V → W) (outside : W → Prop) (s : V → Prop) (w : W) : Prop :=
  (∃ v, f v = w ∧ s v) ∨ ((¬ ∃ v, f v = w) ∧ outside w)

theorem framed_inside {f : V → W} (inj : Function.Injective f) (outside : W → Prop)
    (s : V → Prop) (v : V) : framed f outside s (f v) ↔ s v := by
  constructor
  · rintro (⟨u, eq, hu⟩ | ⟨no, _⟩)
    · exact inj eq ▸ hu
    · exact False.elim (no ⟨v,rfl⟩)
  · exact fun h => Or.inl ⟨v,rfl,h⟩

theorem framed_outside {f : V → W} {w : W} (no : ¬ ∃ v, f v = w)
    (outside : W → Prop) (s : V → Prop) : framed f outside s w ↔ outside w := by
  simp [framed, no, show (¬ ∃ v, f v = w ∧ s v) from fun ⟨v, e, _⟩ => no ⟨v,e⟩]

theorem Jump.frame {G : Board V} {H : Board W} {s t : V → Prop}
    (f : V → W) (inj : Function.Injective f)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (outside : W → Prop) (step : Jump G s t) :
    Jump H (framed f outside s) (framed f outside t) := by
  obtain ⟨a,b,c,hab,hbc,hac,eab,ebc,ha,hb,hc,ht⟩ := step
  refine ⟨f a,f b,f c,fun e => hab (inj e),fun e => hbc (inj e),fun e => hac (inj e),
    edge eab,edge ebc, ?_,?_,?_,?_⟩
  · simpa only [framed_inside inj]
  · simpa only [framed_inside inj]
  · simpa only [framed_inside inj]
  · intro w
    by_cases h : ∃ v, f v = w
    · obtain ⟨v,rfl⟩ := h
      have key (u : V) : f v = f u ↔ v = u := ⟨fun e => inj e, congrArg f⟩
      simpa only [framed_inside inj, ne_eq, key] using ht v
    · have no (v : V) : w ≠ f v := fun e => h ⟨v,e.symm⟩
      simp only [framed_outside h, no, ne_eq, not_false_eq_true, false_or, and_true]

theorem Trace.frame {G : Board V} {H : Board W} {s t : V → Prop} {states}
    (f : V → W) (inj : Function.Injective f)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (outside : W → Prop) (trail : Trace G s states t) :
    Trace H (framed f outside s) (states.map (framed f outside)) (framed f outside t) := by
  induction trail with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step.frame f inj edge outside) ih

inductive Reach (G : Board V) : (V → Prop) → (V → Prop) → Prop
  | refl (s) : Reach G s s
  | prepend : Jump G s t → Reach G t u → Reach G s u

theorem Trace.reach {G : Board V} {s t : V → Prop} {states}
    (trace : Trace G s states t) : Reach G s t := by
  induction trace with
  | nil => exact .refl _
  | cons step _ ih => exact .prepend step ih

theorem Reach.trace {G : Board V} {s t : V → Prop} (path : Reach G s t) :
    ∃ states, Trace G s states t := by
  induction path with
  | refl => exact ⟨_, .nil _⟩
  | prepend step _ ih =>
    obtain ⟨_, trail⟩ := ih
    exact ⟨_, .cons step trail⟩

theorem Reach.trans {G : Board V} {s t u : V → Prop}
    (left : Reach G s t) (right : Reach G t u) : Reach G s u := by
  induction left with
  | refl => exact right
  | prepend step _ ih => exact .prepend step (ih right)

theorem Reach.frame {G : Board V} {H : Board W} {s t : V → Prop}
    (f : V → W) (inj : Function.Injective f)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (outside : W → Prop) (path : Reach G s t) :
    Reach H (framed f outside s) (framed f outside t) := by
  obtain ⟨_, trail⟩ := path.trace
  exact (trail.frame f inj edge outside).reach

theorem Trace.split {G : Board V} {s t q : V → Prop} {states}
    (path : Trace G s states t) (event : q ∈ states) : Reach G s q ∧ Reach G q t := by
  induction path with
  | nil =>
    simp only [List.mem_singleton] at event
    subst q
    exact ⟨.refl _, .refl _⟩
  | cons step tail ih =>
    rcases List.mem_cons.mp event with equal | later
    · subst q
      exact ⟨.refl _, .prepend step tail.reach⟩
    · obtain ⟨a,b⟩ := ih later
      exact ⟨.prepend step a,b⟩

end PegProduct
