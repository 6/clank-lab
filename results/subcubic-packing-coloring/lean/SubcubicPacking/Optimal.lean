-- An independent set that is best for the three criteria exists.
import SubcubicPacking.Exchange

namespace Exchange.Graph
open Classical
variable {V : Type} {G : Graph V}

theorem peak {α : Type} (D : α → Prop) (f : α → Int) (upper : Int)
    (bound : ∀ i, D i → f i ≤ upper) (ne : ∃ i, D i) :
    ∃ i, D i ∧ ∀ j, D j → f j ≤ f i := by
  have aux : ∀ n : Nat, ∀ i, D i → upper - f i ≤ n →
      ∃ k, D k ∧ ∀ j, D j → f j ≤ f k := by
    intro n
    induction n with
    | zero =>
      intro i hi lo
      exact ⟨i,hi,fun j hj => by have := bound j hj; omega⟩
    | succ n ih =>
      intro i hi lo
      by_cases h : ∃ j, D j ∧ f i < f j
      · obtain ⟨j,hj,gt⟩ := h
        exact ih j hj (by omega)
      exact ⟨i,hi,fun j hj => by
        have ng : ¬ f i < f j := fun gt => h ⟨j,hj,gt⟩
        omega⟩
  obtain ⟨i,hi⟩ := ne
  exact aux (upper - f i).toNat i hi (by omega)

theorem cap (l : List V) (f : V → Int) (c : Int) (h : ∀ x, f x ≤ c) :
    S l f ≤ S l (fun _ => c) := by
  induction l with
  | nil => simp [S]
  | cons x xs ih =>
    unfold S at *
    simp only [List.map_cons,List.sum_cons]
    have := h x
    omega

def Indep (G : Graph V) (i : V → Int) :=
  Flag i ∧ ∀ x y, G.A x y = 1 → i x = 1 → i y = 0

theorem existsValid (geo : G.Geometry) : ∃ i, G.Valid i := by
  have nil : G.Indep (fun _ => 0) := ⟨by intro; simp, by intros; rfl⟩
  obtain ⟨i,⟨hi,ind⟩,best⟩ := peak G.Indep (S G.vs) (S G.vs (fun _ => 1))
    (fun j hj => cap _ _ _ (fun x => by have := hj.1 x; omega)) ⟨_,nil⟩
  refine ⟨i,?_⟩
  intro x
  obtain ⟨a,b,c,t⟩ := geo.three x
  rcases hi x with h|h
  · right
    have := hi a
    have := hi b
    have := hi c
    rw [t.eval]
    by_cases m : i a + i b + i c ≥ 1
    · omega
    have zero : ∀ y, G.A x y = 1 → i y = 0 := by
      intro y e
      rcases t.casesOf e with rfl|rfl|rfl <;> omega
    let j := fun y => i y + δ x y
    have ok : G.Indep j := by
      constructor
      · intro y
        have := hi y
        by_cases yx : y = x <;> simp [j, δ, bit, yx, h] <;> omega
      intro y z e
      have := adjNe e
      have := ind y z e
      have := zero y
      have := zero z
      have := rev e
      unfold j δ bit
      grind
    have large := best j ok
    unfold j at large
    rw [plus, G.unit] at large
    omega
  exact .inl ⟨h, by rw [t.eval, ind x _ t.xa h, ind x _ t.xb h, ind x _ t.xc h]; rfl⟩

theorem existsOptimal (geo : G.Geometry) : ∃ i, G.Valid i ∧ G.Optimal i := by
  let e := fun i => endpoints G (G.paint i)
  let s := S G.vs
  let p := fun i => pp G (G.paint i)
  obtain ⟨a,va,be⟩ := peak G.Valid e (s (fun _ => 1))
    (fun _ _ => cap _ _ _ (fun x => by unfold E bit; omega)) (existsValid geo)
  obtain ⟨b,⟨vb,eb⟩,bs⟩ := peak (fun i => G.Valid i ∧ e i = e a) s (s (fun _ => 1))
    (fun i hi => cap _ _ _ (fun x => by have := flags hi.1 x; omega)) ⟨a,va,rfl⟩
  have bound : ∀ i, p i ≤ s (fun _ => 3) := by
    intro i
    apply cap
    intro x
    obtain ⟨u,v,w,t⟩ := geo.three x
    rw [t.eval]
    have h := pFlag (G.paint i)
    have := h u
    have := h v
    have := h w
    rcases h x with eq|eq <;> rw [eq] <;> omega
  obtain ⟨c,⟨vc,ec,sc⟩,bp⟩ := peak (fun i => G.Valid i ∧ e i = e a ∧ s i = s b) p
    _ (fun i _ => bound i) ⟨b,vb,eb,rfl⟩
  refine ⟨c,vc,?_⟩
  intro i vi
  change e i < e c ∨ e i = e c ∧ (s i < s c ∨ s i = s c ∧ p i ≤ p c)
  rw [ec,sc]
  have := be i vi
  by_cases he : e i = e a
  · have := bs i ⟨vi,he⟩
    by_cases hs : s i = s b
    · exact .inr ⟨he,.inr ⟨hs,bp i ⟨vi,he,hs⟩⟩⟩
    omega
  omega

end Exchange.Graph
