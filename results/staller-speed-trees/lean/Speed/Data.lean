import Speed.Finish
namespace Forest

structure Data where
  rows : List Nat
  vars : Nat → List Nat

def Data.board (a : Data) : Board :=
  ⟨fun i => i ∈ a.rows, fun i x => x ∈ a.vars i⟩

def kids (a : Data) (i x : Nat) :=
  a.rows.filter fun j => j != i && (a.vars j).contains x

def children (js : List Nat) (p : Nat → Host) : Choices :=
  js.foldr (fun j t => .cons (p j) t) .nil

def walk (a : Data) : Nat → Nat → List Nat → Host
  | 0, _, _ => .leaf
  | _+1, _, [] => .leaf
  | n+1, i, x::xs =>
    .more (walk a n i xs) (children (kids a i x) fun j =>
      walk a n j ((a.vars j).filter (· != x)))

def Data.labels (a : Data) := a.rows.flatMap a.vars
def Data.n (a : Data) := a.labels.length
def Data.roots (a : Data) := a.rows.map fun i => walk a a.n i (a.vars i)
def Data.simple (a : Data) := ∀ i ∈ a.rows, (a.vars i).Nodup

def Covers (b : Board) (xs : List Nat) :=
  ∀ i, b.live i → ∀ x, b.row i x → x ∈ xs

-- Rows other than i are intact. Variables still present see all their rows.
structure Region (a : Data) (b : Board) (i : Nat) (vs : List Nat) : Prop where
  live : b.live i
  root : ∀ x, b.row i x ↔ x ∈ vs
  sub : ∀ j, b.live j → a.board.live j ∧ ∀ x, b.row j x → a.board.row j x
  full : ∀ j, b.live j → j ≠ i → ∀ x, b.row j x ↔ a.board.row j x
  closed : ∀ j y r, b.live j → b.row j y → a.board.live r → a.board.row r y →
    b.live r ∧ b.row r y

variable {b : Board} {a : Data} {i j x n : Nat} {vs xs : List Nat} {p : Nat → Nat}

theorem Region.below (g : Region a b i vs) (r : b.row i x) (s : SplitAt b x p)
    (l : b.live j) (v : b.row j x) (zs : List Nat)
    (e : ∀ z, b.row j z ∧ z ≠ x ↔ z ∈ zs) : Region a (b.below p x j) j zs := by
  refine ⟨⟨l,rfl⟩,e,fun m h => ⟨(g.sub m h.1).1,
    fun y w => (g.sub m h.1).2 y w.1⟩,?_,?_⟩
  · intro m h ne y
    have no : ¬b.row m x := fun w => ne (s.2 m j h.1 l w v h.2)
    have mi : m ≠ i := by rintro rfl; exact no r
    refine ⟨fun w => (g.sub _ h.1).2 y w.1,fun w => ?_⟩
    have my := (g.full _ h.1 mi y).mpr w
    exact ⟨my,fun eq => no (eq ▸ my)⟩
  · intro m y u h w lu ru
    obtain ⟨lv,rv⟩ := g.closed _ _ _ h.1 w.1 lu ru
    exact ⟨⟨lv,(s.1 u m y lv h.1 ⟨rv,w.2⟩ w).trans h.2⟩,rv,w.2⟩

theorem hasChildren (js : List Nat) (p : Nat → Host) (h : Host) :
    Has (children js p) h ↔ ∃ j ∈ js, p j = h := by
  induction js with
  | nil => simp [children,Has]
  | cons j js ih =>
    change h = p j ∨ Has (children js p) h ↔ _
    simp [ih,or_and_right,exists_or,eq_comm]

def shrink (xs : List Nat) (x : Nat) := xs.filter (· != x)

theorem shorter (h : x ∈ xs) : (shrink xs x).length < xs.length := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      simpa [shrink] using Nat.lt_succ_of_le (List.length_filter_le (fun z => z != x) ys)
    · have t := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      simpa [shrink,e] using t

theorem walkOK (u : a.simple) (g : Region a b i vs) (v : vs.Nodup)
    (ac : Acyclic b) (l : Covers b xs) (le : xs.length ≤ n) :
    View b i (walk a n i vs) := by
  induction n generalizing b i vs xs with
  | zero =>
    refine .leaf g.live ?_
    intro x r
    have z := l _ g.live x r
    have : xs = [] := by simpa using le
    simp [this] at z
  | succ n ih =>
    cases vs with
    | nil => exact .leaf g.live (fun x r => List.not_mem_nil ((g.root x).mp r))
    | cons x vs =>
      have r := (g.root x).mpr (List.mem_cons_self ..)
      obtain ⟨p,s⟩ := ac x
      have len := shorter (l i g.live x r)
      have down (j) : Acyclic (b.below p x j) :=
        (ac.take x).sub (fun _ t => ⟨t.1,fun _ => Iff.rfl⟩)
      have cov (j) : Covers (b.below p x j) (shrink xs x) := fun m h y q =>
        List.mem_filter.mpr ⟨l m h.1 y q.1,by simpa using q.2⟩
      obtain ⟨no,tail⟩ := List.nodup_cons.mp v
      rw [walk]
      refine .more (fun j => walk a n j ((a.vars j).filter (· != x))) g.live r s (ih (g.below r s g.live r vs ?_) tail
        (down i) (cov i) (by omega)) ?_ ?_
      · intro z
        rw [g.root,List.mem_cons]
        by_cases e : z = x
        · simp [e,no]
        · simp [e]
      · intro j h
        have eq := g.full j h.1 h.2.2
        have reg := g.below r s h.1 h.2.1 ((a.vars j).filter (· != x)) (by
          intro z; rw [eq]; simp [Data.board])
        exact ih reg ((u j (g.sub j h.1).1).filter _) (down j) (cov j) (by omega)
      · intro h
        rw [hasChildren]
        have mem (j) : j ∈ kids a i x ↔ Other b i x j := by
          simp only [kids,List.mem_filter,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem]
          constructor
          · rintro ⟨m,ne,t⟩
            exact ⟨(g.closed i x j g.live r m t).1,(g.closed i x j g.live r m t).2,ne⟩
          · exact fun o => ⟨(g.sub j o.1).1,o.2.2,(g.sub j o.1).2 x o.2.1⟩
        simp only [mem]

theorem Data.covers (a : Data) : Covers a.board a.labels :=
  fun i l _ r => List.mem_flatMap.mpr ⟨i,l,r⟩

theorem presentation (u : a.simple) (ac : Acyclic a.board) : Presents a.board a.roots := by
  have view (i) (l : a.board.live i) : View a.board i (walk a a.n i (a.vars i)) :=
    walkOK u ⟨l,fun _ => Iff.rfl,fun _ h => ⟨h,fun _ e => e⟩,
      fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ h e => ⟨h,e⟩⟩ (u i l) ac a.covers (Nat.le_refl _)
  constructor
  · exact fun i l => ⟨_,List.mem_map.mpr ⟨i,l,rfl⟩,view i l⟩
  · intro h m
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp m
    exact ⟨i,view i l⟩

theorem Win.mono {k : Nat} (h : Win b k) (l : k ≤ n) : Win b n := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.wait

theorem Win.limit {k : Nat} (h : Win b k) (c : Covers b xs) : Win b xs.length := by
  induction k generalizing b xs with
  | zero => exact h.mono (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨x,w⟩ := h
    by_cases m : x ∈ xs
    · have s := shorter m
      suffices e : Win b ((shrink xs x).length+1) from e.mono s
      refine ⟨x,fun y => ih (w y) ?_⟩
      exact fun i l z r => List.mem_filter.mpr ⟨c i l.1 z r.1,by simpa using r.2⟩
    · have e : Win b k := by
        refine (w x).lift fun i l => ⟨l.1,fun z => ⟨fun w => w.1,fun r => ⟨r,?_⟩⟩⟩
        rintro rfl
        exact m (c i l.1 _ r)
      exact ih e c

def solve (a : Data) (moves : Nat) : Bool :=
  match moves with
  | 0 => false
  | k+1 => test a.roots (min k a.n)

theorem solveOK (u : a.simple) (z : Positive a.board) (ac : Acyclic a.board)
    (moves : Nat) : solve a moves = true ↔ Win a.board moves := by
  cases moves with
  | zero =>
    refine ⟨fun h => Bool.noConfusion h,?_⟩
    rintro ⟨i,l,e⟩
    obtain ⟨x,r⟩ := z i l
    exact (e x r).elim
  | succ k =>
    rw [solve,answer _ _ _ z ac (presentation u ac)]
    constructor
    · exact fun h => h.mono (by omega)
    · intro h
      by_cases e : k ≤ a.n
      · rw [Nat.min_eq_left e]; exact h
      · rw [Nat.min_eq_right (by omega : a.n ≤ k)]
        exact (h.limit a.covers).wait

end Forest
