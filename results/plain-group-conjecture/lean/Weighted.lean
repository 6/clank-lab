import Challenge

/-! Newman's lemma for a finite system whose rules lower a weight. If `check`
succeeds on all pairs of rules at all offsets, then the system is confluent. -/

structure System (α : Type) where
  rules : List (List α × List α)
  weight : α → ℕ
  lowers : ∀ a ∈ rules, (a.2.map weight).sum < (a.1.map weight).sum

namespace System
variable {α : Type} [DecidableEq α] (S : System α)

def wt (u : List α) : ℕ := (u.map S.weight).sum

omit [DecidableEq α] in
theorem wt_append (u v : List α) : S.wt (u ++ v) = S.wt u + S.wt v := by simp [wt]

inductive Step : List α → List α → Prop where
  | atRule (p q : List α) (a : List α × List α) (h : a ∈ S.rules) :
      Step (p ++ (a.1 ++ q)) (p ++ (a.2 ++ q))

inductive Red : List α → List α → Prop where
  | refl (a) : Red a a
  | cons {a b c} : S.Step a b → Red b c → Red a c

def Join (u v : List α) : Prop := ∃ z, S.Red u z ∧ S.Red v z

variable {S}

omit [DecidableEq α] in
theorem Step.lt {u v} (h : S.Step u v) : S.wt v < S.wt u := by
  cases h with
  | atRule p q a ha =>
    have : S.wt a.2 < S.wt a.1 := S.lowers a ha
    simp only [wt_append]
    omega

omit [DecidableEq α] in
theorem Red.trans {u v z} (h : S.Red u v) (k : S.Red v z) : S.Red u z := by
  induction h with
  | refl => exact k
  | cons h _ ih => exact .cons h (ih k)

omit [DecidableEq α] in
theorem Red.le {u v} (h : S.Red u v) : S.wt v ≤ S.wt u := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans ih (Nat.le_of_lt h.lt)

omit [DecidableEq α] in
theorem Step.ctx {u v} (h : S.Step u v) (p q : List α) :
    S.Step (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | atRule i j a ha =>
    simpa only [List.append_assoc] using Step.atRule (p ++ i) (j ++ q) a ha

omit [DecidableEq α] in
theorem Red.ctx {u v} (h : S.Red u v) (p q : List α) :
    S.Red (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (h.ctx p q) ih

omit [DecidableEq α] in
theorem Join.ctx {u v} (h : S.Join u v) (p q : List α) :
    S.Join (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨z, h, k⟩ := h
  exact ⟨_, h.ctx p q, k.ctx p q⟩

omit [DecidableEq α] in
theorem Join.symm {u v} (h : S.Join u v) : S.Join v u := by
  obtain ⟨z, h, k⟩ := h
  exact ⟨z, k, h⟩

variable (S)

/-- One-step successors, listed by position and rule. -/
def steps : List α → List (List α)
  | [] => []
  | c :: w => ((S.rules.filter fun a => a.1.isPrefixOf (c :: w)).map fun a =>
      a.2 ++ (c :: w).drop a.1.length) ++ (steps w).map (c :: ·)

variable {S}

theorem steps_sound {w v} (h : v ∈ S.steps w) : S.Step w v := by
  induction w generalizing v with
  | nil => simp [steps] at h
  | cons c w ih =>
    simp only [steps, List.mem_append, List.mem_map, List.mem_filter,
      List.isPrefixOf_iff_prefix] at h
    rcases h with ⟨a, ⟨ha, q, hq⟩, rfl⟩ | ⟨z, hz, rfl⟩
    · have := Step.atRule (S := S) [] q a ha
      simpa [← hq] using this
    · simpa using (ih hz).ctx [c] []

variable (S)

def reduce : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => match S.steps w with
    | [] => w
    | v :: _ => reduce n v

variable {S}

theorem reduces (n) (w) : S.Red w (S.reduce n w) := by
  induction n generalizing w with
  | zero => exact .refl _
  | succ n ih =>
    rw [reduce]
    cases e : S.steps w with
    | nil => exact .refl _
    | cons v l => exact .cons (steps_sound (by rw [e]; exact List.mem_cons_self)) (ih v)

variable (S)

def joins (u v : List α) : Bool := decide (S.reduce 12 u = S.reduce 12 v)

/-- Both containment orders for a second left side starting `i` places into the first. -/
def test (a b : List α × List α) (i : ℕ) : Bool :=
  let p := a.1.take i
  let d := a.1.drop i
  (!d.isPrefixOf b.1 || S.joins (a.2 ++ b.1.drop d.length) (p ++ b.2)) &&
  (!b.1.isPrefixOf d || S.joins a.2 (p ++ b.2 ++ d.drop b.1.length))

def check : Bool :=
  S.rules.all fun a => S.rules.all fun b => (List.range a.1.length).all (S.test a b)

variable {S}

theorem joins_ok {u v} (h : S.joins u v = true) : S.Join u v := by
  have e : S.reduce 12 u = S.reduce 12 v := of_decide_eq_true h
  exact ⟨_, reduces 12 u, e.symm ▸ reduces 12 v⟩

theorem tests (hc : S.check = true) {a b} (ha : a ∈ S.rules) (hb : b ∈ S.rules)
    {p d : List α} (e : a.1 = p ++ d) (hd : d ≠ []) :
    (d <+: b.1 → S.Join (a.2 ++ b.1.drop d.length) (p ++ b.2)) ∧
    (b.1 <+: d → S.Join a.2 (p ++ b.2 ++ d.drop b.1.length)) := by
  have hi : p.length < a.1.length := by
    rw [e, List.length_append]
    have : 0 < d.length := List.length_pos_of_ne_nil hd
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc a ha)
    b hb) _ (List.mem_range.mpr hi)
  simp [test, e] at h
  constructor
  · intro hu
    exact joins_ok (h.1.resolve_left (by simp [hu]))
  · intro hu
    rw [List.append_assoc]
    exact joins_ok (h.2.resolve_left (by simp [hu]))

theorem ordered (hc : S.check = true) {a b} (ha : a ∈ S.rules) (hb : b ∈ S.rules)
    {p q z : List α} (eq : a.1 ++ q = p ++ (b.1 ++ z)) :
    S.Join (a.2 ++ q) (p ++ (b.2 ++ z)) := by
  rcases List.append_eq_append_iff.mp eq with ⟨i, e, rfl⟩ | ⟨d, e, he⟩
  · subst p
    refine ⟨a.2 ++ i ++ (b.2 ++ z), ?_, ?_⟩
    · apply Red.cons _ (.refl _)
      simpa only [List.append_assoc] using Step.atRule (S := S) (a.2 ++ i) z b hb
    · apply Red.cons _ (.refl _)
      simpa only [List.append_assoc, List.nil_append] using
        Step.atRule (S := S) [] (i ++ (b.2 ++ z)) a ha
  · by_cases h : d = []
    · subst d
      simp at he e
      rw [← e, ← he]
      exact ⟨a.2 ++ (b.2 ++ z), .cons (.atRule a.2 z b hb) (.refl _),
        .cons (.atRule [] (b.2 ++ z) a ha) (.refl _)⟩
    have f := tests hc ha hb e h
    rcases List.append_eq_append_iff.mp he with ⟨k, hk, hq⟩ | ⟨k, hk, hq⟩
    · have j := f.2 ⟨k, hk.symm⟩
      rw [hk] at j
      simp at j
      simpa only [hq, List.nil_append, List.append_assoc] using j.ctx [] q
    · have j := f.1 ⟨k, hk.symm⟩
      rw [hk] at j
      simp at j
      simpa only [hq, List.nil_append, List.append_assoc] using j.ctx [] z

theorem localJoin (hc : S.check = true) {u v w} (h : S.Step u v) (k : S.Step u w) :
    S.Join v w := by
  cases h with
  | atRule p q a ha =>
    generalize he : p ++ (a.1 ++ q) = u at k
    cases k with
    | atRule i j b hb =>
      rcases List.append_eq_append_iff.mp he with ⟨m, rfl, h⟩ | ⟨m, rfl, h⟩
      · simpa [List.append_assoc] using (ordered hc ha hb h).ctx p []
      · simpa [List.append_assoc] using (ordered hc hb ha h).symm.ctx i []

theorem confluent (hc : S.check = true) (u : List α) {v w} (h : S.Red u v) (k : S.Red u w) :
    S.Join v w := by
  induction u using (measure S.wt).wf.induction generalizing v w with
  | h u ih =>
    cases h with
    | refl => exact ⟨_, k, .refl _⟩
    | @cons _ a _ ua av =>
      cases k with
      | refl => exact ⟨_, .refl _, .cons ua av⟩
      | @cons _ b _ ub bw =>
        obtain ⟨z, az, bz⟩ := localJoin hc ua ub
        obtain ⟨d, vd, zd⟩ := ih a ua.lt av az
        obtain ⟨e, we, ze⟩ := ih b ub.lt bw bz
        obtain ⟨f, df, ef⟩ := ih z (Nat.lt_of_le_of_lt az.le ua.lt) zd ze
        exact ⟨f, vd.trans df, we.trans ef⟩

/-! ### In the terms of `Challenge.lean` -/

open Challenge

omit [DecidableEq α] in
theorem red_iff {u v : FreeMonoid α} :
    Relation.ReflTransGen (Challenge.Step (S.rules : Rules α)) u v ↔ S.Red u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨p, q, l, r, hr, rfl, rfl⟩ := h
      refine ih.trans (.cons ?_ (.refl _))
      have e (w : FreeMonoid α) : p * w * q = p * (w * q) := mul_assoc p w q
      rw [e, e]
      exact Step.atRule p q (l, r) hr
  · intro h
    induction h with
    | refl => exact .refl
    | cons h _ ih =>
      cases h with
      | atRule p q a ha =>
        exact .head ⟨p, q, a.1, a.2, ha, (List.append_assoc p a.1 q).symm,
          (List.append_assoc p a.2 q).symm⟩ ih

theorem challenge_confluent (hc : S.check = true) : Confluent (S.rules : Rules α) := by
  intro u v w h k
  obtain ⟨z, a, b⟩ := confluent hc u (red_iff.mp h) (red_iff.mp k)
  exact ⟨z, red_iff.mpr a, red_iff.mpr b⟩

omit [DecidableEq α] in
theorem mk_eq_of_red {u v : List α} (h : S.Red u v) :
    PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) u =
      PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) v := by
  induction h with
  | refl => rfl
  | cons h _ ih =>
    refine Eq.trans ?_ ih
    cases h with
    | atRule p q a ha =>
      let f := PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α))
      have e : f a.1 = f a.2 := PresentedMonoid.mk_eq_mk_of_rel ha
      calc f (p ++ (a.1 ++ q)) = f p * (f a.1 * f q) :=
            (map_mul f _ _).trans (congrArg _ (map_mul f _ _))
        _ = f p * (f a.2 * f q) := by rw [e]
        _ = f (p ++ (a.2 ++ q)) :=
            ((map_mul f _ _).trans (congrArg _ (map_mul f _ _))).symm

theorem mk_eq {u v : List α} (h : S.joins u v = true) :
    PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) u =
      PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) v := by
  obtain ⟨_, a, b⟩ := joins_ok h
  exact (mk_eq_of_red a).trans (mk_eq_of_red b).symm

/-- Equal elements of the presented monoid have a common descendant. -/
theorem join_of_mk (hc : S.check = true) {u v : FreeMonoid α}
    (h : PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) u =
      PresentedMonoid.mk (fun u v => (u, v) ∈ (S.rules : Rules α)) v) : S.Join u v := by
  have h' : ConGen.Rel (fun u v : FreeMonoid α => (u, v) ∈ (S.rules : Rules α)) u v :=
    PresentedMonoid.mk_eq_mk_iff.mp h
  clear h
  have trans {u v w : List α} (h : S.Join u v) (k : S.Join v w) : S.Join u w := by
    obtain ⟨a, ua, va⟩ := h
    obtain ⟨b, vb, wb⟩ := k
    obtain ⟨c, ac, bc⟩ := confluent hc v va vb
    exact ⟨c, ua.trans ac, wb.trans bc⟩
  induction h' with
  | of u v h =>
    refine ⟨v, .cons ?_ (.refl _), .refl _⟩
    have k := Step.atRule (S := S) [] [] (u, v) h
    rwa [List.nil_append, List.nil_append, List.append_nil, List.append_nil] at k
  | refl u => exact ⟨u, .refl _, .refl _⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact trans ih ik
  | @mul a b c d _ _ ih ik =>
    have h₁ := ih.ctx [] c
    have h₂ := ik.ctx b []
    simp only [List.append_nil] at h₁ h₂
    exact trans h₁ h₂

end System
