import Speed.Reroot
open T
namespace Forest

/- true requires exactly one private child variable at this target.
   false means that private variable has already been accounted for. -/
mutual
inductive Keep : Host → Bool → T → Prop where
  | leaf : Keep .leaf false tip
  | drop : Keep a false x → Keep (.more a bs) true x
  | more : Keep a f x → Pick bs y → Keep (.more a bs) f (add x y)
inductive Pick : Choices → T → Prop where
  | first : Keep a true x → Pick (.cons a bs) x
  | later : Pick bs x → Pick (.cons a bs) x
end

abbrev Lists := List (List Nat)

def minPrice (k : Nat) : Lists → Option Nat
  | [] => none
  | d :: ds => cheaper (price k d) (minPrice k ds)

def put (o : Option Nat) (ds : Lists) : Lists :=
  match o with
  | none => []
  | some n => ds.map ((n+1)::·)

-- Both entries are computed together. First entry has length at most one.
mutual
def choices (k : Nat) : Host → Lists × Lists
  | .leaf => ([[]],[])
  | .more a bs =>
    let (u,v) := choices k a
    let b := choose k bs
    (put b u, u ++ put b v)
def choose (k : Nat) : Choices → Option Nat
  | .nil => none
  | .cons a bs => cheaper (minPrice k (choices k a).2) (choose k bs)
end

def lists (k : Nat) (h : Host) (f : Bool) :=
  if f then (choices k h).2 else (choices k h).1

theorem listsMore (k : Nat) (a : Host) (bs : Choices) (f : Bool) (ds : List Nat) :
    ds ∈ lists k (.more a bs) f ↔
      (f = true ∧ ds ∈ lists k a false) ∨
      ∃ b rs, choose k bs = some b ∧ rs ∈ lists k a f ∧ ds = (b+1)::rs := by
  cases f <;> cases e : choose k bs <;>
    simp [lists,choices,e,put,eq_comm]

theorem minOK (k : Nat) (ds : Lists) :
    Opt (fun m => ∃ d ∈ ds, Pack k m d) (minPrice k ds) := by
  induction ds with
  | nil => simp [Opt,minPrice]
  | cons d ds ih =>
    have e : (fun m => ∃ x ∈ d::ds, Pack k m x) =
        (fun m => Pack k m d ∨ ∃ x ∈ ds, Pack k m x) := by
      funext m
      simp [or_and_right,exists_or]
    rw [e,minPrice]
    exact cheap (allocationOK k d) ih

def Prepared (k : Nat) (a : Host) :=
  ∀ f m, (∃ t, Keep a f t ∧ Fits k t m) ↔ ∃ ds ∈ lists k a f, Pack k m ds

def Good (k : Nat) (bs : Choices) :=
  Opt (fun m => ∃ t, Pick bs t ∧ Fits k t m) (choose k bs)

theorem priceOK {k a} (h : Prepared k a) :
    Opt (fun m => ∃ t, Keep a true t ∧ Fits k t m) (minPrice k (choices k a).2) := by
  rw [show (fun m => ∃ t, Keep a true t ∧ Fits k t m) =
      (fun m => ∃ d ∈ lists k a true, Pack k m d) from funext fun m => propext (h true m)]
  exact minOK k _

theorem prep (k : Nat) (a : Host) : Prepared k a := by
  induction a using Host.rec (motive_2 := Good k) with
  | leaf =>
    intro f m
    constructor
    · rintro ⟨t,h,e⟩
      cases h
      exact ⟨[],by simp [lists,choices],.nil e.bound⟩
    · rintro ⟨d,v,w⟩
      cases f <;> simp [lists,choices] at v
      subst d
      exact ⟨tip,.leaf,leafMask w.bound⟩
  | more a bs ia ib =>
    intro f m
    constructor
    · rintro ⟨t,h,e⟩
      cases h with
      | drop h =>
        obtain ⟨ds,v,w⟩ := (ia false m).mp ⟨_,h,e⟩
        exact ⟨ds,(listsMore ..).mpr (.inl ⟨rfl,v⟩),w⟩
      | @more _ _ x _ y l r =>
        obtain ⟨i,j,z,s,g,t,u⟩ := (branchOK k x y m).mp e
        obtain ⟨ds,v,w⟩ := (ia f i).mp ⟨x,l,g⟩
        obtain ⟨b,p,q⟩ := ib.1 z ⟨y,r,t⟩
        exact ⟨_,(listsMore ..).mpr (.inr ⟨b,ds,p,v,rfl⟩),.cons s w (by omega)⟩
    · rintro ⟨d,v,w⟩
      rcases (listsMore ..).mp v with ⟨rfl,u⟩|⟨b,ds,p,r,rfl⟩
      · obtain ⟨t,h,e⟩ := (ia false m).mpr ⟨d,u,w⟩
        exact ⟨t,.drop h,e⟩
      · cases w with
        | cons s p' l =>
          obtain ⟨x,h,e⟩ := (ia f _).mpr ⟨ds,r,p'⟩
          obtain ⟨y,g,t⟩ := ib.2 b p
          exact ⟨_,.more h g,(branchOK ..).mpr ⟨_,_,_,s,e,t,l⟩⟩
  | nil =>
    constructor
    · rintro m ⟨_,h,_⟩; cases h
    · simp [choose]
  | cons a bs ia ib =>
    have e : (fun m => ∃ t, Pick (.cons a bs) t ∧ Fits k t m) =
        (fun m => (∃ t, Keep a true t ∧ Fits k t m) ∨ ∃ t, Pick bs t ∧ Fits k t m) := by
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
    rw [e,choose]
    exact cheap (priceOK ia) ib

def test (roots : List Host) (k : Nat) : Bool :=
  roots.any fun h => (minPrice k (choices k h).2).isSome

theorem optimize (roots : List Host) (k : Nat) :
    test roots k = true ↔ ∃ h ∈ roots, ∃ t, Keep h true t ∧ Built k t := by
  simp only [test,List.any_eq_true,Option.isSome_iff_exists]
  constructor
  · rintro ⟨h,l,n,p⟩
    obtain ⟨t,g,f⟩ := (priceOK (prep k h)).2 n p
    exact ⟨h,l,t,g,f.built⟩
  · rintro ⟨h,l,t,g,f⟩
    obtain ⟨n,p,_⟩ := (priceOK (prep k h)).1 _ ⟨t,g,f.full⟩
    exact ⟨h,l,n,p⟩

end Forest
