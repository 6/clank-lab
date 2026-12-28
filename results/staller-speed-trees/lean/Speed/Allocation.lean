import Speed.Branch

theorem exchange (s : Split k m a b) :
    ∀ {x y}, Split k a x y → ∃ c, Split k m c y ∧ Split k c x b := by
  induction s with
  | nil =>
    intro x y t; cases t; exact ⟨_,.nil,.nil⟩
  | @skip k m a b s ih =>
    intro x y t
    have := Split.bounds s
    cases t with
    | skip t =>
      obtain ⟨c,p,q⟩ := ih t
      exact ⟨_,.skip p,.skip q⟩
    | left t | right t => omega
  | @left k m a b s ih =>
    intro x y t
    generalize e : 2^k + a = u at t
    cases t with
    | skip t => have := Split.bounds t; omega
    | left t =>
      have g := Nat.add_left_cancel e
      subst_vars
      obtain ⟨c,p,q⟩ := ih t
      exact ⟨_,.left p,.left q⟩
    | right t =>
      have g := Nat.add_left_cancel e
      subst_vars
      obtain ⟨c,p,q⟩ := ih t
      exact ⟨_,.right p,.skip q⟩
  | @right k m a b s ih =>
    intro x y t
    have := Split.bounds s
    cases t with
    | skip t =>
      obtain ⟨c,p,q⟩ := ih t
      exact ⟨_,.left p,.right q⟩
    | left t | right t => omega

theorem Pack.permute {ds es : List Nat} (p : ds.Perm es) :
    ∀ {m}, Pack k m ds → Pack k m es := by
  induction p with
  | nil => exact fun h => h
  | cons x p ih =>
    intro m h
    cases h with
    | cons s q l => exact .cons s (ih q) l
  | swap x y ds =>
    intro m h
    cases h with
    | cons s q l =>
      cases q with
      | cons t r u =>
        obtain ⟨c,p,v⟩ := exchange s t
        exact .cons p (.cons v r l) u
  | trans p q ih jh => exact fun h => jh (ih h)

theorem Pack.lower (h : Pack k m (x::ds)) (e : y ≤ x) : Pack k m (y::ds) := by
  cases h with
  | cons s p l => exact .cons s p (Nat.le_trans e l)

theorem Pack.bound (h : Pack k m ds) : m < 2^k := by
  cases h with
  | nil l => exact l
  | cons s _ _ => exact (Split.bounds s).1

theorem Pack.head (h : Pack k m (d::ds)) : d < 2^k := by
  cases h with
  | cons s p l => have := Split.bounds s; omega

theorem below (hm : m < 2^k) (ds : List Nat) :
    Pack (k+1) m ds ↔ Pack k m ds := by
  induction ds generalizing m with
  | nil => exact ⟨fun _ => .nil hm, fun _ => .nil (by rw [Nat.pow_succ]; omega)⟩
  | cons d ds ih =>
    constructor
    · intro p
      cases p with
      | cons s q l =>
        cases s with
        | skip t =>
          have := Split.bounds t
          exact .cons t ((ih (by omega)).mp q) l
        | left t | right t => omega
    · intro p
      cases p with
      | cons s q l => exact .cons (.skip s) ((ih q.bound).mpr q) l

inductive Spend (h : Nat) : List Nat → List Nat → Prop where
  | noop : Spend h ds ds
  | use : Spend h (d::ds) ((d-h)::ds)
  | pass : Spend h ds es → Spend h (x::ds) (x::es)

theorem above (hm : m < 2^k) (ds : List Nat) :
    Pack (k+1) (2^k+m) ds ↔ ∃ es, Spend (2^k) ds es ∧ Pack k m es := by
  induction ds generalizing m with
  | nil =>
    exact ⟨fun _ => ⟨_,.noop,.nil hm⟩, fun _ => .nil (by rw [Nat.pow_succ]; omega)⟩
  | cons d ds ih =>
    constructor
    · intro p
      generalize e : 2^k + m = u at p
      cases p with
      | cons s q l =>
        cases s with
        | skip t => have := Split.bounds t; omega
        | left t =>
          have eq := Nat.add_left_cancel e
          subst_vars
          have := Split.bounds t
          obtain ⟨es,z,r⟩ := (ih (by omega)).mp q
          exact ⟨_,.pass z,.cons t r l⟩
        | right t =>
          have eq := Nat.add_left_cancel e
          subst_vars
          have := Split.bounds t
          exact ⟨_,.use,.cons t ((below (by omega) _).mp q) (by omega)⟩
    · rintro ⟨es,z,r⟩
      cases z with
      | noop =>
        cases r with
        | cons s q l =>
          exact .cons (.right s) ((below q.bound _).mpr q) (by omega)
      | use =>
        cases r with
        | cons s q l =>
          exact .cons (.right s) ((below q.bound _).mpr q) (by omega)
      | pass z =>
        cases r with
        | cons s q l =>
          exact .cons (.left s) ((ih q.bound).mpr ⟨_,z,q⟩) l

theorem reassign (z : Spend (2^k) ds es) (l : ∀ d ∈ ds, d ≤ x) :
    ∀ {m}, Pack k m (x::es) → Pack k m ((x-2^k)::ds) := by
  induction z with
  | noop => exact fun p => p.lower (Nat.sub_le _ _)
  | @use d ds =>
    intro m p
    have u := l d (by simp)
    have v := p.head
    rw [Nat.sub_eq_zero_of_le (by omega : x ≤ 2^k)]
    have q : Pack k m (d::(d-2^k)::ds) := p.lower u
    exact (Pack.permute (.swap _ _ _) q).lower (Nat.zero_le _)
  | @pass ds es y z ih =>
    intro m p
    have q := Pack.permute (.swap _ _ _) p
    cases q with
    | cons s r u =>
      have t := ih (fun d hd => l d (by simp [hd])) r
      exact Pack.permute (.swap _ _ _) (.cons s t u)

theorem largestOK (ds : List Nat) (ne : ds ≠ []) :
    ds.Perm ((largest ds).1 :: (largest ds).2) ∧
    ∀ d ∈ ds, d ≤ (largest ds).1 := by
  induction ds with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · subst xs; simp [largest]
    obtain ⟨p,u⟩ := ih e
    simp only [largest]
    split
    · rename_i l
      refine ⟨.refl _, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (u _ h) l
    · rename_i l
      refine ⟨(List.Perm.cons a p).trans (.swap _ _ _), ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact Nat.le_of_lt (Nat.lt_of_not_ge l)
      · exact u _ h

theorem serve (hm : m < 2^k) (ds : List Nat) :
    Pack (k+1) (2^k+m) ds ↔ Pack k m (pay (2^k) ds) := by
  by_cases e : ds = []
  · subst ds
    exact ⟨fun _ => .cons (zeroSplit hm) (.nil hm) (by simp),
      fun _ => .nil (by rw [Nat.pow_succ]; omega)⟩
  obtain ⟨p,u⟩ := largestOK ds e
  have l : ∀ d ∈ (largest ds).2, d ≤ (largest ds).1 :=
    fun d hd => u d (p.mem_iff.mpr (by simp [hd]))
  constructor
  · intro h
    obtain ⟨es,z,r⟩ := (above hm _).mp (Pack.permute p h)
    cases z with
    | noop => exact r.lower (Nat.sub_le _ _)
    | use => exact r
    | pass z => exact reassign z l r
  · intro r
    exact Pack.permute p.symm ((above hm _).mpr ⟨_,.use,r⟩)

theorem basePack (ds : List Nat) :
    Pack 0 0 ds ↔ ds.all (· == 0) = true := by
  induction ds with
  | nil => exact ⟨fun _ => rfl,fun _ => .nil (by decide)⟩
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro p
      cases p with
      | cons s r l =>
        cases s
        exact ⟨by omega,ih.mp r⟩
    · rintro ⟨rfl,h⟩
      exact .cons .nil (ih.mpr h) (by decide)

theorem completeGreedy (k : Nat) (ds : List Nat) :
    greedy k ds = true ↔ ∃ m, Pack k m ds := by
  induction k generalizing ds with
  | zero =>
    rw [greedy, ← basePack]
    constructor
    · exact fun p => ⟨_,p⟩
    · rintro ⟨m,p⟩
      have := p.bound
      have e : m = 0 := by simpa using this
      subst m; exact p
  | succ k ih =>
    rw [greedy, ih]
    constructor
    · rintro ⟨m,p⟩
      exact ⟨_,(serve p.bound _).mpr p⟩
    · rintro ⟨m,p⟩
      have := p.bound
      rw [Nat.pow_succ] at this
      by_cases e : m < 2^k
      · have q := (below e _).mp p
        exact ⟨m,(serve e ds).mp ((above e ds).mpr ⟨_,.noop,q⟩)⟩
      · rw [show m = 2^k + (m-2^k) by omega] at p
        exact ⟨_,(serve (by omega) ds).mp p⟩

theorem lowOK (k : Nat) (ds : List Nat) (g : greedy k ds = true) :
    Pack k (low k ds) ds ∧ ∀ m, Pack k m ds → low k ds ≤ m := by
  induction k generalizing ds with
  | zero => exact ⟨(basePack _).mpr g, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [low]
    split
    · rename_i e
      obtain ⟨q,u⟩ := ih ds e
      refine ⟨(below q.bound _).mpr q, ?_⟩
      intro m p
      by_cases l : m < 2^k
      · exact u m ((below l _).mp p)
      · have := q.bound; omega
    · rename_i e
      rw [greedy] at g
      obtain ⟨q,u⟩ := ih _ g
      refine ⟨(serve q.bound _).mpr q, ?_⟩
      intro m p
      have := p.bound
      rw [Nat.pow_succ] at this
      by_cases l : m < 2^k
      · exact (e ((completeGreedy _ _).mpr ⟨_,(below l _).mp p⟩)).elim
      · have r : Pack (k+1) (2^k + (m-2^k)) ds := by
          rwa [show 2^k+(m-2^k) = m by omega]
        have v := u _ ((serve (by omega) ds).mp r)
        omega

theorem allocationOK : Allocation := by
  intro k ds
  unfold price
  split
  · rename_i e
    obtain ⟨q,u⟩ := lowOK k ds e
    exact ⟨fun m p => ⟨_,rfl,u m p⟩,fun n hn => by cases hn; exact q⟩
  · rename_i e
    exact ⟨fun m p => (e ((completeGreedy _ _).mpr ⟨m,p⟩)).elim,fun n hn => by cases hn⟩

