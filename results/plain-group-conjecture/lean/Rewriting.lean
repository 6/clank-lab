import Challenge

/-! The twelve rules, their confluence, and the words used for the group.

`checked` tests every pair of rules at every overlap, and `confluent` extends
this to all words by Newman's lemma. -/
namespace Counterexample

open Challenge Letter

abbrev W := List Letter
abbrev Rule := W × W

/-- `Challenge.rules`, with words as lists. -/
def rules : List Rule :=
  [([r,r],[s]), ([r,s],[R]), ([r,R],[]),
   ([s,r],[R]), ([s,s],[]), ([s,R],[r]),
   ([R,r],[]), ([R,s],[r]), ([R,R],[s]),
   ([x,y,x,y],[]), ([y,x,y,x],[]), ([x,y,s,x,y],[s,x,y,s])]

theorem rules_eq : rules = Challenge.rules := rfl

inductive Step : W → W → Prop where
  | atRule (p q : W) (a : Rule) (h : a ∈ rules) :
      Step (p ++ (a.1 ++ q)) (p ++ (a.2 ++ q))

inductive Red : W → W → Prop where
  | refl (a) : Red a a
  | cons {a b c} : Step a b → Red b c → Red a c

def Join (u v : W) : Prop := ∃ z, Red u z ∧ Red v z

theorem short : ∀ a ∈ rules, a.2.length < a.1.length := by decide

theorem Step.lt {u v} (h : Step u v) : v.length < u.length := by
  cases h with
  | atRule p q a ha =>
    have := short a ha
    simp only [List.length_append]
    omega

theorem Red.trans {u v z} (h : Red u v) (k : Red v z) : Red u z := by
  induction h with
  | refl => exact k
  | cons h _ ih => exact .cons h (ih k)

theorem Red.le {u v} (h : Red u v) : v.length ≤ u.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans ih (Nat.le_of_lt h.lt)

theorem Step.ctx {u v} (h : Step u v) (p q : W) :
    Step (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | atRule i j a ha =>
    simpa only [List.append_assoc] using Step.atRule (p ++ i) (j ++ q) a ha

theorem Red.ctx {u v} (h : Red u v) (p q : W) :
    Red (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (h.ctx p q) ih

theorem Join.ctx {u v} (h : Join u v) (p q : W) :
    Join (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨z,h,k⟩ := h
  exact ⟨_, h.ctx p q, k.ctx p q⟩

theorem Join.symm {u v} (h : Join u v) : Join v u := by
  obtain ⟨z,h,k⟩ := h
  exact ⟨z,k,h⟩

-- Enumerate all one-step successors by prefix and rule.
def starts (w : W) : List W :=
  (rules.filter fun a => a.1.isPrefixOf w).map fun a => a.2 ++ w.drop a.1.length

def steps : W → List W
  | [] => []
  | c :: w => starts (c :: w) ++ (steps w).map (c :: ·)

theorem mem_starts {w v} : v ∈ starts w ↔
    ∃ a ∈ rules, ∃ q : W, w = a.1 ++ q ∧ v = a.2 ++ q := by
  simp only [starts, List.mem_map, List.mem_filter, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨a,⟨ha,⟨q,hq⟩⟩,rfl⟩
    exact ⟨a,ha,q,hq.symm,by simp [← hq]⟩
  · rintro ⟨a,ha,q,rfl,rfl⟩
    exact ⟨a,⟨ha,⟨q,rfl⟩⟩,by simp⟩

theorem step_iff {w v} : Step w v ↔ v ∈ steps w := by
  constructor
  · rintro ⟨p,q,a,ha⟩
    induction p with
    | nil =>
      have he := (mem_starts (w := a.1 ++ q) (v := a.2 ++ q)).mpr ⟨a,ha,q,rfl,rfl⟩
      simp only [List.nil_append]
      cases hw : a.1 ++ q with
      | nil =>
        have := short a ha
        have hz := congrArg List.length hw
        simp only [List.length_append, List.length_nil] at hz
        omega
      | cons => rw [hw] at he; exact List.mem_append_left _ he
    | cons c p ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  · induction w generalizing v with
    | nil => simp [steps]
    | cons c w ih =>
      simp only [steps, List.mem_append, mem_starts, List.mem_map]
      rintro (⟨a,ha,q,hw,rfl⟩ | ⟨z,hz,rfl⟩)
      · rw [hw]; exact .atRule [] q a ha
      · simpa using (ih hz).ctx [c] []

def reduce : Nat → W → W
  | 0, w => w
  | n+1, w => match steps w with
    | [] => w
    | v :: _ => reduce n v

theorem reduces (n) (w) : Red w (reduce n w) := by
  induction n generalizing w with
  | zero => exact .refl _
  | succ n ih =>
    rw [reduce]
    cases e : steps w with
    | nil => exact .refl _
    | cons v l => exact .cons (step_iff.mpr (by rw [e]; exact List.mem_cons_self)) (ih v)

def joins (u v : W) : Bool := decide (reduce 10 u = reduce 10 v)

theorem joins_ok {u v} (h : joins u v = true) : Join u v := by
  have e : reduce 10 u = reduce 10 v := of_decide_eq_true h
  exact ⟨_,reduces 10 u, e.symm ▸ reduces 10 v⟩

-- For two left sides with the second starting i places into the first,
-- compare their common stretch. Check both possible containment orders.
def test (a b : Rule) (i : Nat) : Bool :=
  let p := a.1.take i
  let d := a.1.drop i
  (!d.isPrefixOf b.1 || joins (a.2 ++ b.1.drop d.length) (p ++ b.2)) &&
  (!b.1.isPrefixOf d || joins a.2 (p ++ b.2 ++ d.drop b.1.length))

set_option maxHeartbeats 4000000 in
theorem checked : rules.all (fun a => rules.all (fun b =>
    (List.range a.1.length).all (test a b))) = true := by decide +kernel

theorem tests {a b : Rule} (ha : a ∈ rules) (hb : b ∈ rules)
    {p d : W} (e : a.1 = p ++ d) (hd : d ≠ []) :
    (d <+: b.1 → Join (a.2 ++ b.1.drop d.length) (p ++ b.2)) ∧
    (b.1 <+: d → Join a.2 (p ++ b.2 ++ d.drop b.1.length)) := by
  have hi : p.length < a.1.length := by
    rw [e, List.length_append]
    have : 0 < d.length := by cases d <;> simp_all
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked a ha)
    b hb) _ (List.mem_range.mpr hi)
  simp [test, e] at h
  constructor
  · intro hu
    have hu' := List.isPrefixOf_iff_prefix.mpr hu
    exact joins_ok (h.1.resolve_left (by simp [hu']))
  · intro hu
    have hu' := List.isPrefixOf_iff_prefix.mpr hu
    rw [List.append_assoc]
    exact joins_ok (h.2.resolve_left (by simp [hu']))

theorem ordered {a b : Rule} (ha : a ∈ rules) (hb : b ∈ rules)
    {p q z : W} (eq : a.1 ++ q = p ++ (b.1 ++ z)) :
    Join (a.2 ++ q) (p ++ (b.2 ++ z)) := by
  rcases List.append_eq_append_iff.mp eq with ⟨i,e,rfl⟩ | ⟨d,e,he⟩
  · subst p
    refine ⟨a.2 ++ i ++ (b.2 ++ z), ?_, ?_⟩
    · apply Red.cons _ (.refl _)
      simpa only [List.append_assoc] using Step.atRule (a.2 ++ i) z b hb
    · apply Red.cons _ (.refl _)
      simpa only [List.append_assoc, List.nil_append] using Step.atRule [] (i ++ (b.2 ++ z)) a ha
  · by_cases h : d = []
    · subst d
      simp at he e
      rw [← e, ← he]
      refine ⟨a.2 ++ (b.2 ++ z), .cons (.atRule a.2 z b hb) (.refl _),
        .cons (.atRule [] (b.2 ++ z) a ha) (.refl _)⟩
    have f := tests ha hb e h
    rcases List.append_eq_append_iff.mp he with ⟨k,hk,hq⟩ | ⟨k,hk,hq⟩
    · have j := f.2 ⟨k,hk.symm⟩
      rw [hk] at j
      simp at j
      simpa only [hq,List.nil_append,List.append_assoc] using j.ctx [] q
    · have j := f.1 ⟨k,hk.symm⟩
      rw [hk] at j
      simp at j
      simpa only [hq,List.nil_append,List.append_assoc] using j.ctx [] z

theorem localJoin {u v w} (h : Step u v) (k : Step u w) : Join v w := by
  cases h with
  | atRule p q a ha =>
    generalize he : p ++ (a.1 ++ q) = u at k
    cases k with
    | atRule i j b hb =>
      rcases List.append_eq_append_iff.mp he with ⟨m,rfl,h⟩ | ⟨m,rfl,h⟩
      · simpa [List.append_assoc] using (ordered ha hb h).ctx p []
      · simpa [List.append_assoc] using (ordered hb ha h).symm.ctx i []

theorem confluent (u : W) {v w} (h : Red u v) (k : Red u w) : Join v w := by
  induction u using (measure (fun l : W => l.length)).wf.induction generalizing v w with
  | h u ih =>
    cases h with
    | refl => exact ⟨_, k, .refl _⟩
    | @cons _ a _ ua av =>
      cases k with
      | refl => exact ⟨_, .refl _, .cons ua av⟩
      | @cons _ b _ ub bw =>
        obtain ⟨z,az,bz⟩ := localJoin ua ub
        obtain ⟨d,vd,zd⟩ := ih a ua.lt av az
        obtain ⟨e,we,ze⟩ := ih b ub.lt bw bz
        obtain ⟨f,df,ef⟩ := ih z (Nat.lt_of_le_of_lt az.le ua.lt) zd ze
        exact ⟨f,vd.trans df,we.trans ef⟩

inductive Conv : W → W → Prop where
  | refl (u) : Conv u u
  | step {u v} : Step u v → Conv u v
  | symm {u v} : Conv u v → Conv v u
  | trans {u v w} : Conv u v → Conv v w → Conv u w

theorem Red.conv {u v} (h : Red u v) : Conv u v := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .trans (.step h) ih

theorem Join.conv {u v} (h : Join u v) : Conv u v := by
  obtain ⟨_,a,b⟩ := h
  exact .trans a.conv b.conv.symm

theorem Conv.join {u v} (h : Conv u v) : Join u v := by
  induction h with
  | refl => exact ⟨_,.refl _,.refl _⟩
  | step h => exact ⟨_,.cons h (.refl _),.refl _⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik =>
    obtain ⟨_,a,b⟩ := ih
    obtain ⟨_,c,d⟩ := ik
    obtain ⟨_,e,f⟩ := confluent _ b c
    exact ⟨_,a.trans e,d.trans f⟩

theorem Conv.ctx {u v} (h : Conv u v) (p q : W) :
    Conv (p ++ u ++ q) (p ++ v ++ q) := (h.join.ctx p q).conv


def invLetter : Letter → W
  | r => [R]
  | R => [r]
  | s => [s]
  | x => [y,x,y]
  | y => [x,y,x]

theorem invPair (a) : Conv ([a] ++ invLetter a) [] ∧ Conv (invLetter a ++ [a]) [] := by
  cases a <;> constructor <;> apply Join.conv <;> apply joins_ok <;> decide +kernel

theorem group (u : W) : ∃ v, Conv (u ++ v) [] ∧ Conv (v ++ u) [] := by
  induction u with
  | nil => exact ⟨[], .refl _, .refl _⟩
  | cons a u ih =>
    obtain ⟨v,h,k⟩ := ih
    obtain ⟨p,q⟩ := invPair a
    refine ⟨v ++ invLetter a, .trans ?_ p, .trans ?_ k⟩
    · simpa using h.ctx [a] (invLetter a)
    · simpa [List.append_assoc] using q.ctx v u

def powWord (u : W) : Nat → W
  | 0 => []
  | n+1 => u ++ powWord u n

def nontrivial (u : W) := ¬ Conv u []

theorem Red.of_normal {u v} (h : Red u v) (e : steps u = []) : u = v := by
  cases h with
  | refl => rfl
  | cons h _ =>
    have := step_iff.mp h
    simp [e] at this

theorem nonid {u} (h : steps u = []) (k : u ≠ []) : nontrivial u := by
  intro he
  obtain ⟨_,a,b⟩ := he.join
  exact k ((a.of_normal h).trans (b.of_normal rfl).symm)

theorem normalPow (n : Nat) : steps (powWord [r,x,y] n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      change steps (r::x::y::powWord [r,x,y] (n+1)) = []
      rw [steps, steps, steps, ih]
      rfl

end Counterexample
