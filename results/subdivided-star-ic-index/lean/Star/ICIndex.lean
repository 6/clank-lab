import Star.Counting

namespace Spider

/-- The center is included. On each arm a connected induced subgraph
retains neither vertex, the inner vertex, or both vertices. -/
inductive CenteredWeight : List Arm → Nat → Prop where
  | none : CenteredWeight [] 0
  | omitArm (p : Arm) : CenteredWeight A t → CenteredWeight (p::A) t
  | inner (p : Arm) : CenteredWeight A t → CenteredWeight (p::A) (t+p.1)
  | both (p : Arm) : CenteredWeight A t → CenteredWeight (p::A) (t+p.1+p.2)

/-- If the center is absent, a nonempty connected induced subgraph
lies in one arm, where either singleton or the edge is connected. -/
inductive ArmWeight (A : List Arm) : Nat → Prop where
  | inner (p : Arm) : p ∈ A → ArmWeight A p.1
  | outer (p : Arm) : p ∈ A → ArmWeight A p.2
  | both (p : Arm) : p ∈ A → ArmWeight A (p.1+p.2)

/-- Possible weights of connected induced subgraphs of the once-subdivided
star with center label c and inner/outer labels given by A. The two
constructors follow from the unique path between vertices of this tree. -/
inductive ConnectedWeight (c : Nat) (A : List Arm) : Nat → Prop where
  | center : CenteredWeight A t → ConnectedWeight c A (c+t)
  | arm : ArmWeight A t → ConnectedWeight c A t

/-- A positive integer vertex labeling in which all weights from one
through the total vertex weight occur on connected induced subgraphs. -/
def ICColoring (c : Nat) (A : List Arm) : Prop :=
  0 < c ∧ (∀ p ∈ A, 0 < p.1 ∧ 0 < p.2) ∧
  ∀ x, 0 < x → x ≤ c+weight A → ConnectedWeight c A x

theorem centeredWeight_iff {A t} : CenteredWeight A t ↔ offsets 1 A t := by
  constructor
  · intro h
    induction h with
    | none => exact Nat.zero_lt_one
    | omitArm p _ ih => exact ⟨_,ih,Or.inl rfl⟩
    | inner p _ ih => exact ⟨_,ih,Or.inr (Or.inl rfl)⟩
    | both p _ ih => exact ⟨_,ih,Or.inr (Or.inr rfl)⟩
  · induction A generalizing t with
    | nil =>
      intro h
      have eq : t = 0 := by change t < 1 at h; omega
      rw [eq]
      exact CenteredWeight.none
    | cons p A ih =>
      rintro ⟨u,hu,eq | eq | eq⟩ <;> rw [eq]
      · exact CenteredWeight.omitArm p (ih hu)
      · exact CenteredWeight.inner p (ih hu)
      · exact CenteredWeight.both p (ih hu)

theorem armWeight_iff {A x} : ArmWeight A x ↔ outside A x := by
  rw [outside_iff]
  constructor
  · intro h
    cases h with
    | inner p hp => exact ⟨p,hp,by simp [diffs]⟩
    | outer p hp => exact ⟨p,hp,by simp [diffs]⟩
    | both p hp => exact ⟨p,hp,by simp [diffs]⟩
  · rintro ⟨p,hp,h⟩
    simp only [diffs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ArmWeight.inner p hp
    · exact ArmWeight.outer p hp
    · exact ArmWeight.both p hp

theorem icColoring_iff {c A} : ICColoring c A ↔ covers 1 c A := by
  constructor
  · rintro ⟨hc,ha,h⟩
    refine ⟨hc,ha,?_⟩
    intro x hx hs
    cases h x hx (by simpa only [Nat.sub_self,Nat.add_zero] using hs) with
    | center h => exact Or.inr (Or.inr ⟨_,centeredWeight_iff.mp h,rfl⟩)
    | arm h => exact Or.inr (Or.inl (armWeight_iff.mp h))
  · rintro ⟨hc,ha,h⟩
    refine ⟨hc,ha,?_⟩
    intro x hx hs
    rcases h x hx (by simpa only [Nat.sub_self,Nat.add_zero] using hs) with h | h | ⟨t,ht,rfl⟩
    · omega
    · exact ConnectedWeight.arm (armWeight_iff.mpr h)
    · exact ConnectedWeight.center (centeredWeight_iff.mpr ht)

/-- The IC-index is the maximum total weight of an IC-coloring.
Attainment and the upper bound state that maximum without a choice of
default for graphs with no such coloring. -/
def HasICIndex (n m : Nat) : Prop :=
  (∃ c A, A.length = n ∧ ICColoring c A ∧ c+weight A = m) ∧
  (∀ c A, A.length = n → ICColoring c A → c+weight A ≤ m)

theorem icIndex_of_claim (h : Claim) (n : Nat) (hn : 4 ≤ n) : HasICIndex n (3^n+3) := by
  simpa only [HasICIndex,icColoring_iff] using h n hn

end Spider
