import Speed.Branch
open T

def Possible (k : Nat) (h : Host) (m : Nat) :=
  ∃ t, Keeps h t ∧ Fits k t m

def Prepared (k : Nat) (h : Host) :=
  ∀ m, Possible k h m ↔ ∃ ds, demands k h = some ds ∧ Pack k m ds

theorem fromPrep (hp : Prepared k h) (al : Allocation) :
    Opt (Possible k h) ((demands k h).bind (price k)) := by
  constructor
  · intro m hm
    obtain ⟨ds,e,p⟩ := (hp m).mp hm
    rw [e]; exact (al k ds).1 m p
  · intro n hn
    apply (hp n).mpr
    cases e : demands k h with
    | none => simp [e] at hn
    | some ds => exact ⟨ds,rfl,(al k ds).2 _ (by simpa [e] using hn)⟩

theorem cheap {p q : Nat → Prop} {x y : Option Nat}
    (a : Opt p x) (b : Opt q y) : Opt (fun n => p n ∨ q n) (cheaper x y) := by
  constructor
  · rintro m (hm | hm)
    · obtain ⟨n,rfl,l⟩ := a.1 m hm
      cases y <;> simp [cheaper] <;> omega
    · obtain ⟨n,rfl,l⟩ := b.1 m hm
      cases x <;> simp [cheaper] <;> omega
  · intro n hn
    cases x with
    | none => exact .inr (b.2 _ hn)
    | some i =>
      cases y with
      | none => exact .inl (a.2 _ hn)
      | some j =>
        by_cases e : i ≤ j
        · exact .inl (a.2 _ (by simpa [cheaper, Nat.min_eq_left e] using hn))
        · exact .inr (b.2 _ (by simpa [cheaper, Nat.min_eq_right (by omega : j ≤ i)] using hn))

def Good (k : Nat) (bs : Choices) :=
  Opt (fun m => ∃ t, Picks bs t ∧ Fits k t m) (best k bs)

theorem leafMask {k m} (hm : m < 2^k) : Fits k tip m := by
  induction k generalizing m with
  | zero => have : m = 0 := by simpa using hm
            subst m; exact .tip
  | succ k ih =>
    rw [Nat.pow_succ] at hm
    by_cases h : m < 2^k
    · exact .skip (ih h)
    · rw [show m = 2^k + (m-2^k) by omega]
      exact .spare (ih (by omega))

theorem prepare (br : Branch) (al : Allocation) (k : Nat) (h : Host) : Prepared k h := by
  induction h using Host.rec (motive_2 := Good k) with
  | leaf =>
    intro m
    constructor
    · rintro ⟨t,u,f⟩
      cases u
      exact ⟨[],rfl,.nil f.bound⟩
    · rintro ⟨ds,e,p⟩
      simp [demands] at e
      subst ds
      cases p with
      | nil h => exact ⟨tip,.leaf,leafMask h⟩
  | more a bs ia ib =>
    intro m
    constructor
    · rintro ⟨t,u,f⟩
      cases u with
      | @more _ x _ y hx hy =>
        obtain ⟨r,s,z,sp,fx,fy,l⟩ := (br k x y m).mp f
        obtain ⟨ds,ed,p⟩ := (ia r).mp ⟨x,hx,fx⟩
        obtain ⟨b,eb,lb⟩ := ib.1 z ⟨y,hy,fy⟩
        exact ⟨(b+1)::ds,by simp [demands,ed,eb],.cons sp p (by omega)⟩
    · rintro ⟨ds,e,p⟩
      cases ed : demands k a with
      | none => simp [demands,ed] at e
      | some rs =>
        cases eb : best k bs with
        | none => simp [demands,ed,eb] at e
        | some b =>
          simp [demands,ed,eb] at e
          subst ds
          cases p with
          | cons sp pk lb =>
            obtain ⟨x,hx,fx⟩ := (ia _).mpr ⟨rs,ed,pk⟩
            obtain ⟨y,hy,fy⟩ := ib.2 b eb
            exact ⟨_,.more hx hy,(br k x y m).mpr ⟨_,_,_,sp,fx,fy,lb⟩⟩
  | nil =>
    constructor
    · rintro m ⟨t,h,_⟩; cases h
    · simp [best]
  | cons a bs ia ib =>
    have e : (fun m => ∃ t, Picks (.cons a bs) t ∧ Fits k t m) =
        (fun m => Possible k a m ∨ ∃ t, Picks bs t ∧ Fits k t m) := by
      funext m
      apply propext
      constructor
      · rintro ⟨t,h,f⟩
        cases h with
        | first h => exact .inl ⟨_,h,f⟩
        | later h => exact .inr ⟨_,h,f⟩
      · rintro (⟨t,h,f⟩ | ⟨t,h,f⟩)
        · exact ⟨_,.first h,f⟩
        · exact ⟨_,.later h,f⟩
    unfold Good
    rw [e,best]
    exact cheap (fromPrep ia al) ib

theorem optimizeOK : Optimize := fun br al k h => fromPrep (prepare br al k h) al

theorem forcedOK (t : T) : ∀ y, Keeps (sub t) y ↔ y = t := by
  induction t with
  | tip =>
    intro y
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .leaf
  | add a b ia ib =>
    intro y
    rw [sub]
    constructor
    · intro h
      cases h with
      | more hx hy =>
        cases hy with
        | first hy => rw [(ia _).mp hx,(ib _).mp hy]
        | later hy => cases hy
    · rintro rfl; exact .more ((ia a).mpr rfl) (.first ((ib b).mpr rfl))

