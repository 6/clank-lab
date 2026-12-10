import Attachment

namespace PegProduct

section Schedule

variable {V W : Type} {G : Board V} {H : Board W} {f : V → W}

structure Job (H : Board W) (f : V → W) where
  region : W → Prop
  ready : (V → Prop) → Prop
  separate : ∀ v, ¬region (f v)
  clear : ∀ s q, ready s → (∀ v, q (f v) ↔ s v) →
    Reach H (overlay region q full) (overlay region q empty)

def pending (tasks : List (Job H f)) (outside : W → Prop) (w : W) : Prop :=
  outside w ∨ ∃ task ∈ tasks, task.region w

def disjoint (u v : W → Prop) : Prop := ∀ w, u w → ¬v w

theorem clear_ready {s : V → Prop} {outside : W → Prop} (inj : Function.Injective f)
    (tasks : List (Job H f)) (waiting : List (Job H f))
    (waitMem : ∀ task ∈ waiting, task ∈ tasks)
    (exactWait : ∀ task ∈ tasks, task ∈ waiting ↔ ¬task.ready s)
    (pairwise : tasks.Pairwise (fun a b => disjoint a.region b.region))
    (room : ∀ task ∈ tasks, disjoint task.region outside) :
    Reach H (framed f (pending tasks outside) s) (framed f (pending waiting outside) s) := by
  classical
  induction tasks generalizing waiting outside with
  | nil =>
    cases waiting with
    | nil => exact .refl _
    | cons a rest => exact False.elim (List.not_mem_nil (waitMem a (by simp)))
  | cons a rest ih =>
    have ha : a ∈ a :: rest := by simp
    have pair := List.pairwise_cons.mp pairwise
    by_cases fires : a.ready s
    · have noA : a ∉ waiting := fun h => ((exactWait a ha).mp h) fires
      have waitTail : ∀ task ∈ waiting, task ∈ rest := by
        intro t ht
        rcases List.mem_cons.mp (waitMem t ht) with e | inTail
        · exact False.elim (noA (e ▸ ht))
        · exact inTail
      let q := framed f (pending rest outside) s
      have step := a.clear s q fires (framed_inside inj _ _)
      have first : overlay a.region q full = framed f (pending (a :: rest) outside) s := by
        funext w
        apply propext
        by_cases hw : a.region w
        · have no : ¬∃ v, f v = w := fun ⟨v,e⟩ => a.separate v (e ▸ hw)
          simp [overlayOn hw, framed_outside no, full, pending, hw]
        · simp only [overlayOff hw, q, framed, pending, List.mem_cons]
          grind
      have last : overlay a.region q empty = q := by
        funext w
        apply propext
        by_cases hw : a.region w
        · have no : ¬∃ v, f v = w := fun ⟨v,e⟩ => a.separate v (e ▸ hw)
          simp only [overlayOn hw, empty, q, framed_outside no, pending, false_iff,
            not_or, not_exists]
          exact ⟨room a ha w hw, fun task ht => pair.1 task ht.1 w hw ht.2⟩
        · exact overlayOff hw
      rw [first, last] at step
      exact step.trans (ih waiting waitTail (fun t ht => exactWait t (by simp [ht]))
        pair.2 (fun t ht => room t (by simp [ht])))
    · let waitTail := waiting.filter (fun t => decide (t ∈ rest))
      have waitTailMem : ∀ t ∈ waitTail, t ∈ rest := by
        intro t ht; simpa [waitTail] using (List.mem_filter.mp ht).2
      have waitTailExact : ∀ t ∈ rest, t ∈ waitTail ↔ ¬t.ready s := by
        intro t ht
        simpa [waitTail, ht] using exactWait t (by simp [ht])
      let outer : W → Prop := fun w => outside w ∨ a.region w
      have roomTail : ∀ t ∈ rest, disjoint t.region outer := by
        intro t ht w hw h
        rcases h with h | h
        · exact room t (by simp [ht]) w hw h
        · exact pair.1 t ht w h hw
      have step := ih waitTail waitTailMem waitTailExact pair.2 roomTail
      have pFirst : pending rest outer = pending (a :: rest) outside := by
        funext w
        apply propext
        simp only [pending, outer, List.mem_cons]
        grind
      have pLast : pending waitTail outer = pending waiting outside := by
        funext w
        apply propext
        have h : a ∈ waiting := (exactWait a ha).mpr fires
        have union (t : Job H f) (ht : t ∈ waiting) : t = a ∨ t ∈ waitTail := by
          rcases List.mem_cons.mp (waitMem t ht) with e | r
          · exact Or.inl e
          · exact Or.inr (List.mem_filter.mpr ⟨ht, by simpa using r⟩)
        have sub (t : Job H f) (ht : t ∈ waitTail) : t ∈ waiting := (List.mem_filter.mp ht).1
        simp only [pending, outer]
        grind
      rw [pFirst, pLast] at step
      exact step

theorem Trace.schedule {s t : V → Prop} {states}
    (trail : Trace G s states t)
    (inj : Function.Injective f)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (tasks : List (Job H f)) (outside : W → Prop)
    (pairwise : tasks.Pairwise (fun a b => disjoint a.region b.region))
    (room : ∀ task ∈ tasks, disjoint task.region outside)
    (times : ∀ task ∈ tasks, ∃ q ∈ states, task.ready q) :
    Reach H (framed f (pending tasks outside) s) (framed f outside t) := by
  classical
  induction trail generalizing tasks with
  | nil s =>
    have step := clear_ready (s := s) inj tasks [] (by simp) (by
      intro task ht
      obtain ⟨q, hq, event⟩ := times task ht
      have e : q = s := by simpa using hq
      subst q
      simp [event]) pairwise room
    have zero : pending ([] : List (Job H f)) outside = outside := by
      funext w; simp [pending]
    simpa only [zero] using step
  | @cons s u states t jump tail ih =>
    let waiting := tasks.filter (fun job => decide (¬job.ready s))
    have mem : ∀ job ∈ waiting, job ∈ tasks := fun _ h => (List.mem_filter.mp h).1
    have exactMem : ∀ job ∈ tasks, job ∈ waiting ↔ ¬job.ready s := by
      intro job hm
      simp [waiting, hm]
    have step := clear_ready inj tasks waiting mem exactMem pairwise room
    refine step.trans (.prepend (jump.frame f inj edge _) (ih waiting ?_ ?_ ?_))
    · exact pairwise.sublist List.filter_sublist
    · exact fun job hm => room job (mem job hm)
    · intro job hm
      obtain ⟨q, hq, ready⟩ := times job (mem job hm)
      rcases List.mem_cons.mp hq with e | later
      · exact False.elim ((exactMem job (mem job hm)).mp hm (e ▸ ready))
      · exact ⟨q, later, ready⟩

end Schedule
end PegProduct
