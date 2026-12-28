import Speed.Peel
open T
namespace Forest

theorem pickIff {bs : Choices} {t} : Pick bs t ↔ ∃ h, Has bs h ∧ Keep h true t := by
  induction bs using Choices.rec (motive_1 := fun _ => True) with
  | leaf | more => trivial
  | nil =>
    constructor
    · intro h; cases h
    · simp [Has]
  | cons a bs _ ih =>
    constructor
    · intro h
      cases h with
      | first v => exact ⟨a,.inl rfl,v⟩
      | later v =>
        obtain ⟨h,l,w⟩ := ih.mp v
        exact ⟨h,.inr l,w⟩
    · rintro ⟨h,m,v⟩
      rcases m with rfl|m
      · exact .first v
      · exact .later (ih.mpr ⟨_,m,v⟩)

theorem congrBoth {a b c d} (l : SameRoot a b) (r : SameRoot c d) :
    SameRoot (add a c) (add b d) := by
  intro k m
  rw [branchOK k,branchOK k]
  simp only [l k,r k]

theorem matchOK : Matches := by
  intro b i h v
  induction v with
  | @leaf b i l e =>
    intro f t
    constructor
    · rintro ⟨c,g,p⟩
      have no (x) (r : c.row i x) := e x (((g i p.live).2 x).mp r)
      cases p with
      | tip s =>
        cases f
        · exact ⟨tip,.leaf,fun _ _ => Iff.rfl⟩
        · obtain ⟨x,r⟩ := s.2
          exact (no x ((r x).mpr rfl)).elim
      | add g _ _ => exact (no _ g.2.2.1).elim
    · intro w
      cases w
      exact ⟨⟨fun j => j = i,b.row⟩,fun j u => ⟨u.symm ▸ l,fun _ => Iff.rfl⟩,
        .tip ⟨fun _ => Iff.rfl,e⟩⟩
  | @more b i x p a bs child _ r s _ _ mem il ir =>
    intro f t
    constructor
    · intro w
      rcases w.peel s r with ⟨rfl,h⟩|⟨j,u,v,o,z,d,e⟩
      · obtain ⟨y,q,k⟩ := (il _ _).1 h
        exact ⟨_,.drop q,k⟩
      · obtain ⟨y,q,k⟩ := (il _ _).1 z
        obtain ⟨y',q',k'⟩ := (ir j o _ _).1 d
        have m := (mem (child j)).mpr ⟨j,o,rfl⟩
        exact ⟨_,.more q (pickIff.mpr ⟨_,m,q'⟩),fun n l =>
          (e n l).trans (congrBoth k k' n l)⟩
    · intro g
      cases g with
      | drop h => exact Real.drop s r ((il _ _).2 h)
      | more g h =>
        obtain ⟨h,m,q⟩ := pickIff.mp h
        obtain ⟨j,o,rfl⟩ := (mem h).mp m
        exact Real.join s r o ((il _ _).2 g) ((ir j o _ _).2 q)

theorem answer : Claim := main_of_inputs ⟨orientOK,assembleOK,matchOK⟩

end Forest
