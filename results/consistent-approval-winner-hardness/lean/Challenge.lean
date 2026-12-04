import TwoParty

open TwoParty

-- Restate the checks with the incident-count test and exact cover expanded.
example {E T : Type*} [DecidableEq E] [DecidableEq T] [Fintype T]
    {k : ℕ} (hk : 2 ≤ k) (u : Finset E) (hu : u.Nonempty) (hs : u.card = 3*k)
    (edge : T → Finset E) (sub : ∀ t, edge t ⊆ u) (size : ∀ t, (edge t).card = 3)
    (covered : ∀ e ∈ u, ∃ t, e ∈ edge t)
    (rule : (E × Fin k → Finset (Candidate T k)) → Finset (E × Fin k) → Committee T k → Prop)
    (hc : ∀ b, Consistent (rule b)) (hp : TwoPartyAgreement rule)
    (w : Committee T k) (hw : rule (ballot edge) (electorate u) w) :
    (∃ s : Finset T, ∀ e ∈ u, ∃! t, t ∈ s ∧ e ∈ edge t) ↔
      ∀ e ∈ u, ∃! c, c ∈ w.val ∧ Touch edge e c :=
  decide_on_ballots hk hu hs edge sub size covered rule hc hp w hw

example {k ca cb a b : ℕ} (hk : 2 ≤ k) (ha : k ≤ ca) (hb : k ≤ cb) (h : a+b = k) :
    DHondtTwoParty k ca cb a b ↔ a = 1 := dhondt_exact_seats hk ha hb h

/-- info: 'TwoParty.decide_on_ballots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoParty.decide_on_ballots

/-- info: 'TwoParty.dhondt_exact_seats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoParty.dhondt_exact_seats
