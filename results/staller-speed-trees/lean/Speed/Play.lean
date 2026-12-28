import Speed.Wood

namespace Forest
variable {a b : Board} {k : Nat} {free : Nat → Prop}

-- Only free variables may be played. A move on an already won board is unnecessary.
def Done (b : Board) := ∃ i, b.live i ∧ ∀ x, ¬b.row i x

def Legal (b : Board) (free : Nat → Prop) : Nat → Prop
  | 0 => Done b
  | k+1 => Done b ∨ ∃ x, free x ∧
     (Done (b.take x) ∨ ((∃ y, free y ∧ y ≠ x) ∧
       ∀ y, free y → y ≠ x →
         Legal ((b.take x).block y) (fun z => free z ∧ z ≠ x ∧ z ≠ y) k))

def Available (b : Board) (free : Nat → Prop) := ∀ i, b.live i → ∀ x, b.row i x → free x
def Better (a b : Board) := ∀ i, b.live i → a.live i ∧ ∀ x, a.row i x → b.row i x

theorem Win.better (h : Win b k) (q : Better a b) : Win a k := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨i,l,r⟩ := h
    exact ⟨i,(q i l).1,fun x v => r x ((q i l).2 _ v)⟩
  | succ k ih =>
    obtain ⟨x,v⟩ := h
    exact ⟨x,fun y => ih (v y) fun i l =>
      ⟨⟨(q i l.1).1,fun z => l.2 ⟨(q i l.1).2 y z.1,z.2⟩⟩,
       fun _ z => ⟨(q i l.1).2 _ z.1,z.2⟩⟩⟩

theorem Available.next (v : Available b free) (x y : Nat) :
    Available ((b.take x).block y) (fun z => free z ∧ z ≠ x ∧ z ≠ y) :=
  fun i l z r => ⟨v i l.1 z r.1,r.2,fun e => l.2 (e ▸ r)⟩

theorem legal (v : Available b free) (n : Nat) : Win b n ↔ Legal b free n := by
  induction n generalizing b free with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · intro h
      by_cases d : Done b
      · exact .inl d
      obtain ⟨x,r⟩ := h
      have live : ∃ i, b.live i := by
        have existsRow {c : Board} {n} (w : Win c n) : ∃ i, c.live i := by
          induction n generalizing c with
          | zero => obtain ⟨i,l,_⟩ := w; exact ⟨i,l⟩
          | succ _ ih =>
            obtain ⟨x,h⟩ := w
            obtain ⟨i,l⟩ := ih (h x)
            exact ⟨i,l.1⟩
        obtain ⟨i,l⟩ := existsRow (r x)
        exact ⟨i,l.1⟩
      obtain ⟨i,l⟩ := live
      have move : ∃ z, free z ∧ ∀ j, b.live j → ∀ y, (b.take z).row j y → (b.take x).row j y := by
        by_cases f : free x
        · exact ⟨x,f,fun _ _ _ p => p⟩
        have ex : ∃ z, b.row i z :=
          Classical.byContradiction fun e => d ⟨i,l,fun z t => e ⟨z,t⟩⟩
        obtain ⟨z,g⟩ := ex
        exact ⟨z,v i l z g,fun j m y p => ⟨p.1,fun eq => f (eq ▸ v j m y p.1)⟩⟩
      obtain ⟨z,f,g⟩ := move
      refine .inr ⟨z,f,?_⟩
      by_cases done : Done (b.take z)
      · exact .inl done
      refine .inr ⟨?_,fun y _ _ => (ih (v.next z y)).mp ((r y).better ?_)⟩
      · exact Classical.byContradiction fun e => done ⟨i,l,fun y p => e ⟨y,v i l y p.1,p.2⟩⟩
      · exact fun j m => ⟨⟨m.1,fun p => m.2 (g j m.1 _ p)⟩,g j m.1⟩
    · rintro (d|⟨x,f,d|⟨⟨z,u,t⟩,h⟩⟩)
      · exact Win.mono (k := 0) d (Nat.zero_le _)
      · obtain ⟨i,l,e⟩ := d
        exact ⟨x,fun y => Win.mono (k := 0) ⟨i,⟨l,e y⟩,e⟩ (Nat.zero_le _)⟩
      · refine ⟨x,fun y => ?_⟩
        by_cases e : free y ∧ y ≠ x
        · exact (ih (v.next x y)).mpr (h y e.1 e.2)
        · exact ((ih (v.next x z)).mpr (h z u t)).lift fun i l =>
            ⟨⟨l.1,fun p => e ⟨v i l.1 y p.1,p.2⟩⟩,fun _ => Iff.rfl⟩

theorem checked {g : Data} {col : Nat → Bool} (v : Available g.board free) (n : Nat) :
    (g.simple → Positive g.board → Acyclic g.board →
      (solve g n = true ↔ Legal g.board free n)) ∧
    (g.simple → Wood g.board col →
      (treeSolve g col n = true ↔ Legal g.board free n)) := by
  have eq := legal v n
  exact ⟨fun u z a => (solveOK u z a n).trans eq,fun u w => (treeSolveOK u w n).trans eq⟩

end Forest

namespace Forest.Graph

/-- Staller starts and takes one free graph vertex per turn, aiming to own
the closed neighbourhood of an allowed centre. -/
def StallerWins (g : Graph) (centres : Nat → Bool) (moves : Nat) : Prop :=
  Legal (g.closedNbhdBoard centres) (· < g.order) moves

theorem checkedGraph {g : Graph} (hf : g.Acyclic) {col : Nat → Bool} (hc : g.Proper col)
    (centres : Nat → Bool) (moves : Nat) :
    treeSolve (g.closedNbhdData centres) col moves = true ↔ g.StallerWins centres moves := by
  have board := g.closedNbhdData_board centres
  have available : Available (g.closedNbhdData centres).board (· < g.order) := by
    rw [board]
    exact fun _ _ _ row => row.2.1
  have wood := closedNbhdBoard_wood hf hc centres
  rw [← board] at wood
  have result := (Forest.checked available moves).2 (g.closedNbhdData_simple centres) wood
  rwa [board] at result

theorem graphDecision {g : Graph} (hf : g.Acyclic) :
    ∃ col, g.Proper col ∧ ∀ centres moves,
      treeSolve (g.closedNbhdData centres) col moves = true ↔ g.StallerWins centres moves := by
  obtain ⟨col, hc⟩ := two_colourable hf
  exact ⟨col, hc, checkedGraph hf hc⟩

/-- info: 'Forest.Graph.checkedGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkedGraph

/-- info: 'Forest.Graph.graphDecision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graphDecision

end Forest.Graph
