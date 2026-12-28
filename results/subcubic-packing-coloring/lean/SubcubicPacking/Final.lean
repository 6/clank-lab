-- A minimal counterexample contradicts the density theorem for critical graphs.
import SubcubicPacking.Counts
import SubcubicPacking.NoSix

namespace SubcubicPacking
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}

theorem sumKeep (l : List V) (P : V → Prop) (f : V → Int) :
    S l (fun x => ind P x * f x) = S (l.filter fun x => decide (P x)) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have a : ∀ (g : V → Int) (y : V) (m : List V), S (y :: m) g = g y + S m g := fun g y m => by simp [S]
    by_cases q : P x
    · rw [a,ih,List.filter_cons_of_pos (by simpa using q),a,Crit.ind_true q,Int.one_mul]
    · rw [a,ih,List.filter_cons_of_neg (by simpa using q),Crit.ind_false q]; omega

/-- A sum over the whole graph, weighted by a set given as a list. -/
theorem sumList {l K : List V} (nl : l.Nodup) (all : ∀ x, x ∈ l) (nk : K.Nodup) (f : V → Int) :
    S l (fun x => ind (· ∈ K) x * f x) = S K f := by
  rw [sumKeep]
  have p : (l.filter fun x => decide (x ∈ K)).Perm K :=
    (List.perm_ext_iff_of_nodup (nl.filter _) nk).mpr fun x => by simp [all x]
  unfold S
  convert (p.map f).sum_eq

variable [Fintype V] {G : SimpleGraph V} (h : Least G)
include h

theorem Least.degree {K : List V} (nk : K.Nodup) (x : V) : deg h.X (· ∈ K) x = (Critical.deg h.H K x : Int) := by
  have e : (fun y => bit (near h.X x y) * ind (· ∈ K) y) = fun y => ind (· ∈ K) y * bit (near h.X x y) := by
    funext y; exact Int.mul_comm _ _
  unfold deg
  rw [e,sumList h.nodup h.vs nk,← length_filter]
  rfl

theorem Least.size {K : List V} (nk : K.Nodup) : count h.X (· ∈ K) = (K.length : Int) := by
  have e : ind (V := V) (· ∈ K) = fun x => ind (· ∈ K) x * 1 := by funext x; omega
  unfold count
  rw [e,sumList h.nodup h.vs nk]
  unfold S
  simp

theorem Least.deficit {K : List V} (nk : K.Nodup) (up : ∀ x ∈ K, Critical.deg h.H K x ≤ 6) :
    d h.X (· ∈ K) = (Critical.deficit h.H K : Int) := by
  unfold d wt
  rw [h.size nk,sumList h.nodup h.vs nk]
  have e : S K (deg h.X (· ∈ K)) = S K fun x => (Critical.deg h.H K x : Int) := by
    congr 1; funext x; exact h.degree nk x
  rw [e]
  unfold Critical.deficit S
  have key : ∀ W : List V, (∀ x ∈ W, Critical.deg h.H K x ≤ 6) →
      6 * (W.length : Int) - (W.map fun x => (Critical.deg h.H K x : Int)).sum = ((W.map fun x => 6 - Critical.deg h.H K x).sum : ℕ) := by
    intro W
    induction W with
    | nil => intro _; rfl
    | cons x W ih =>
      intro u
      have a := ih fun y m => u y (List.mem_cons_of_mem _ m)
      have b := u x List.mem_cons_self
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      push_cast [Nat.cast_sub b] at a ⊢
      omega
  exact key K up

theorem Least.core {i : V → Int} (val : h.X.Valid i) (opt : h.X.Optimal i) {K : List V} (nk : K.Nodup)
    (sub : ∀ x ∈ K, i x = 0) (low : ∀ x ∈ K, 5 ≤ Critical.deg h.H K x) : Core h.X i (· ∈ K) :=
  ⟨h.geo,val,leading opt,sub,fun x m => by rw [h.degree nk]; exact_mod_cast low x m⟩

namespace Least

theorem noClique {i : V → Int} (val : h.X.Valid i) (opt : h.X.Optimal i) {L : List V}
    (sub : ∀ x ∈ L, i x = 0) : Critical.NoK6 h.H L := by
  intro W wl nw len cl
  obtain ⟨T,ts,tl⟩ : ∃ T, T.Sublist W ∧ T.length = 6 := ⟨W.take 6,List.take_sublist _ _,by simp [len]⟩
  have nt := nw.sublist ts
  have near' : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → near h.X x y := fun x hx y hy n => h.H_iff.mp (cl x (ts.subset hx) y (ts.subset hy) n)
  have low : ∀ x ∈ T, 5 ≤ Critical.deg h.H T x := by
    intro x m
    unfold Critical.deg
    have : (T.erase x).Subperm (T.filter (h.H.adj x)) := List.subperm_of_subset (nt.erase x) fun y my => by
      have q := (nt.mem_erase_iff).mp my
      exact List.mem_filter.mpr ⟨q.2,h.H_iff.mpr (near' x m y q.2 q.1.symm)⟩
    have := this.length_le
    rw [List.length_erase_of_mem m,tl] at this
    exact this
  refine h.noSix (i := i) (K := (· ∈ T)) ⟨h.core val opt nt (fun x m => sub x (wl (ts.subset m))) low,?_,?_,fun x y a b n => near' x a y b n⟩
  · intro a b c d e
    by_contra no
    push Not at no
    have s : T ⊆ [a,b,c,d,e] := by
      intro x m
      have := no x m
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      by_contra q
      push Not at q
      exact q.2.2.2.2 (this q.1 q.2.1 q.2.2.1 q.2.2.2.1)
    have := (List.subperm_of_subset nt s).length_le
    rw [tl] at this
    simp at this
  · intro a b c d e f ha hb hc hd he hf six x hx
    have n6 : [a,b,c,d,e,f].Nodup := by
      unfold Shape.six at six
      simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
      tauto
    have s : [a,b,c,d,e,f] ⊆ T := by
      intro y m
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have p := (List.subperm_of_subset n6 s).perm_of_length_le (by rw [tl]; simp)
    simpa using p.mem_iff.mpr hx

end Least

/-- There is no minimal counterexample. -/
theorem Least.false (ky : Critical.KostochkaYanceyThm6 V) : False := by
  obtain ⟨i,val,opt⟩ := existsOptimal h.geo
  let L := h.X.vs.filter fun x => decide (i x = 0)
  have mL : ∀ x, x ∈ L ↔ i x = 0 := fun x => by simp [L,h.vs x]
  have nL : L.Nodup := h.nodup.filter _
  have eL : (fun x => x ∈ L) = fun x => i x = 0 := funext fun x => propext (mL x)
  obtain ⟨K,kl,nk,bad,min,dg,n9,den,_⟩ := Critical.main_of_inputs (H := h.H) (V := L) ⟨ky,nL,
    h.noClique val opt fun x m => (mL x).mp m,fun x m => by
      have a := (degreeF h.geo val ((mL x).mp m)).1
      have b := h.degree nL x
      rw [eL] at b
      rw [b] at a
      have := ovnn h.X (fnn val) x
      have := bn h.geo i x
      omega,fun c => h.finish val L (fun x m => (mL x).mpr m) c⟩
  have up := fun x m => (dg x m).2
  have core := h.core val opt nk (fun x m => (mL x).mp (kl m)) fun x m => (dg x m).1
  have crit : Lists.Critical h.X (· ∈ K) := by
    refine ⟨fun f p => bad ⟨fun x => (f x).val,fun x _ => (f x).isLt,fun x hx y hy a e => ?_⟩,fun x hx => ?_⟩
    · have q := h.H_iff.mp a
      exact p x y ⟨hx,hy,q.1,q.2⟩ (by simp) (by simp) (Fin.ext e)
    · obtain ⟨f,lt,ne⟩ := min (K.erase x) List.erase_subset ⟨x,hx,fun m => (nk.mem_erase_iff.mp m).1 rfl⟩
      refine ⟨fun y => ⟨f y % 5,Nat.mod_lt _ (by decide)⟩,fun u v e hu hv q => ?_⟩
      have mu := nk.mem_erase_iff.mpr ⟨fun q : u = x => hu (by simp [q]),e.1⟩
      have mv := nk.mem_erase_iff.mpr ⟨fun q : v = x => hv (by simp [q]),e.2.1⟩
      apply ne u mu v mv (h.H_iff.mpr ⟨e.2.2.1,e.2.2.2⟩)
      have q := congrArg Fin.val q
      dsimp only at q
      rwa [Nat.mod_eq_of_lt (lt u mu),Nat.mod_eq_of_lt (lt v mv)] at q
  refine Crit.none ⟨core,opt,crit⟩ h.nodup ?_ ?_
  · rw [h.size nk]; exact_mod_cast n9
  · rw [h.size nk,h.deficit nk up]; exact_mod_cast den

omit h [Fintype V] G in
theorem below (ky : ∀ W : Type, Critical.KostochkaYanceyThm6 W) : ∀ n, Below n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ H lt con sub other
    by_contra bad
    exact Least.false (G := H) ⟨con,sub,other,bad,ih _ lt⟩ (ky W)

end SubcubicPacking
