import Speed.Reroot
open T

def Same (a b : T) := ∀ k, Built k a ↔ Built k b
def SameRoot (a b : T) := ∀ k m, Fits k a m ↔ Fits k b m

theorem SameRoot.forget (h : SameRoot a b) : Same a b := by
  intro k
  rw [roundsOK,roundsOK]
  exact exists_congr (h k)

theorem SameRoot.extend (h : SameRoot a b) (c : T) : SameRoot (add a c) (add b c) := by
  intro k m
  rw [branchOK k,branchOK k]
  simp only [h k]

theorem swapLast (h : Fits k (add (add a b) c) m) : Fits k (add (add a c) b) m := by
  obtain ⟨_,_,_,s,h',hc,lc⟩ := (branchOK ..).mp h
  obtain ⟨_,_,_,t,ha,hb,lb⟩ := (branchOK ..).mp h'
  obtain ⟨_,p,q⟩ := exchange s t
  exact assemble p (assemble q ha hc lc) hb lb

theorem swapBranches (a b c : T) : SameRoot (add (add a b) c) (add (add a c) b) :=
  fun _ _ => ⟨swapLast,swapLast⟩

structure Exterior (f : T → T) : Prop where
  cong : ∀ a b, SameRoot a b → SameRoot (f a) (f b)
  move : ∀ a b, Same (f (add a b)) (add b (f a))

theorem emptyExterior : Exterior id where
  cong := fun _ _ h => h
  move := fun _ _ _ => ⟨fun h => flipOne h _ _ rfl,fun h => flipOne h _ _ rfl⟩

theorem Exterior.attach (e : Exterior f) (c : T) : Exterior (fun x => f (add x c)) where
  cong := fun _ _ h => e.cong _ _ (h.extend c)
  move := fun a b k => ((e.cong _ _ (swapBranches a b c)).forget k).trans
    (e.move (add a c) b k)

theorem reroot {t} (v : Vertex t) {f} (e : Exterior f) : Same (f t) (focus f v) := by
  induction v generalizing f with
  | base => exact fun _ => Iff.rfl
  | @left a b v ih => exact ih (e.attach b)
  | @right b a v ih =>
    exact fun k => (e.move a b k).trans (ih (emptyExterior.attach (f a)) k)

theorem sdBlack (t : T) : black (sd t) = sub t := by
  induction t <;> simp [sd,black,white,sub, *]

theorem impossible (t : T) : ∀ u, ¬Picks (white (sd t)) u := by
  induction t with
  | tip => intro u h; cases h
  | add a b ia ib =>
    intro u h
    simp only [sd,white,black] at h
    cases h with
    | first w =>
      cases w with
      | more _ p => exact ib _ p
    | later w => exact ia _ w

theorem classify (t : T) (f g : T → T) (e : Exterior f) (d : ∀ x, g (sd x) = sd (f x))
    (r u : T) (hr : r ∈ orientations (sd t) g) (w : Keeps (black r) u) : Same (f t) u := by
  induction t generalizing f g with
  | tip =>
    rw [sd,orientations,List.mem_singleton] at hr
    subst r
    rw [← sd.eq_1, d, sdBlack] at w
    rw [(forcedOK ..).mp w]
    exact fun _ => Iff.rfl
  | add a b ia ib =>
    simp only [sd,orientations,List.mem_append,List.mem_singleton] at hr
    rcases hr with h|(h|h)
    · refine ia _ _ (e.attach b) ?_ h
      intro x
      exact d (add x b)
    · subst r
      simp only [black,d] at w
      cases w with
      | more _ p => exact False.elim (impossible _ _ p)
    · have s := ib (fun x => add x (f a)) _ (emptyExterior.attach (f a))
        (by intro x; simp only [sd,d]) h
      exact fun k => (e.move a b k).trans (s k)

theorem reverseTransfer (t : T) (k : Nat) : decision (sd t) k = true ↔ Built k t := by
  rw [correct]
  constructor
  · rintro ⟨v,u,w,h⟩
    exact (classify t id id emptyExterior (fun _ => rfl) _ _
      ((enumerates ..).mpr ⟨v,rfl⟩) w k).mpr h
  · intro h
    obtain ⟨v,hv⟩ := (enumerates ..).mp (original (sd t) id)
    refine ⟨v,t,?_,h⟩
    rw [hv,id_eq,sdBlack,forcedOK]

theorem answer : Answer := ⟨correct,reverseTransfer⟩
