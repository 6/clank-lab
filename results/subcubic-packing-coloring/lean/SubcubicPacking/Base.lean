-- A minimal counterexample as a graph with integer adjacency.
import SubcubicPacking.NoSquare
import SubcubicPacking.Optimal
import SubcubicPacking.Deficits
import SubcubicPacking.Critical

namespace SubcubicPacking
open Classical
open Exchange (S)
set_option linter.all false
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem sum_univ (f : V → Int) : S (Finset.univ.toList) f = ∑ x, f x := by
  unfold S
  exact Finset.sum_map_toList _ _

noncomputable def bitA (G : SimpleGraph V) (x y : V) : Int := if G.Adj x y then 1 else 0

theorem Nbrs.sum {x a b c : V} (n : Nbrs G x a b c) (f : V → Int) :
    ∑ y, bitA G x y * f y = f a + f b + f c := by
  have e : ∀ y, bitA G x y * f y = if y ∈ ({a,b,c} : Finset V) then f y else 0 := by
    intro y
    unfold bitA
    by_cases h : G.Adj x y
    · have := n.only y h
      simp [h,this]
    · have : ¬ (y = a ∨ y = b ∨ y = c) := by
        rintro (rfl|rfl|rfl)
        · exact h n.xa
        · exact h n.xb
        · exact h n.xc
      simp [h,this]
  rw [Finset.sum_congr rfl fun y _ => e y,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_insert (by simp [n.ab,n.ac]),Finset.sum_insert (by simp [n.bc]),Finset.sum_singleton]
  ring

/-- The integer model of the graph. -/
noncomputable def Least.X (h : Least G) : Exchange.Graph V where
  vs := Finset.univ.toList
  A := bitA G
  sym x y := by unfold bitA; simp only [G.adj_comm]
  binary x y := by unfold bitA; split <;> simp
  diag x := by simp [bitA]
  cubic x := by
    obtain ⟨a,b,c,n⟩ := h.nbrs x
    rw [sum_univ]
    simpa using n.sum (fun _ => 1)
  point x f := by rw [sum_univ]; simp

theorem Least.A_iff (h : Least G) {x y : V} : h.X.A x y = 1 ↔ G.Adj x y := by
  change bitA G x y = 1 ↔ _
  unfold bitA; split <;> simp [*]
theorem Least.A_zero (h : Least G) {x y : V} : h.X.A x y = 0 ↔ ¬ G.Adj x y := by
  change bitA G x y = 0 ↔ _
  unfold bitA; split <;> simp [*]

theorem Least.triple (h : Least G) {x a b c : V} (n : Nbrs G x a b c) : h.X.Triple x a b c :=
  ⟨n.ab,n.ac,n.bc,h.A_iff.mpr n.xa,h.A_iff.mpr n.xb,h.A_iff.mpr n.xc,fun f => by
    unfold Exchange.Graph.N
    exact (sum_univ _).trans (n.sum f)⟩

theorem Least.geo (h : Least G) : h.X.Geometry := by
  refine ⟨fun x => ?_,fun x y a b n xa xb ya yb => ?_⟩
  · obtain ⟨a,b,c,n⟩ := h.nbrs x
    exact ⟨a,b,c,h.triple n⟩
  · exact h.square x y a b n (h.A_iff.mp xa) (h.A_iff.mp xb) (h.A_iff.mp ya) (h.A_iff.mp yb)

theorem Least.vs (h : Least G) (x : V) : x ∈ h.X.vs := by simp [Least.X]
theorem Least.nodup (h : Least G) : h.X.vs.Nodup := Finset.nodup_toList _

/-- The conflict graph at distance at most two. -/
noncomputable def Least.H (h : Least G) : Critical.Graph V where
  adj x y := decide (Deficits.near h.X x y)
  sym x y := by
    have : ∀ x y, Deficits.near h.X x y → Deficits.near h.X y x := fun x y k =>
      ⟨k.1.symm,k.2.imp (fun e => (h.X.sym y x).trans e) fun ⟨a,p,q⟩ => ⟨a,q,p⟩⟩
    exact decide_eq_decide.mpr ⟨this x y,this y x⟩
  irr x := by simp [Deficits.near]

theorem Least.H_iff (h : Least G) {x y : V} : h.H.adj x y = true ↔ Deficits.near h.X x y := by
  simp [Least.H]

theorem near_iff (h : Least G) {x y : V} :
    Deficits.near h.X x y ↔ x ≠ y ∧ (G.Adj x y ∨ ∃ a, G.Adj x a ∧ G.Adj y a) := by
  simp only [Deficits.near,h.A_iff]

/-- Five colors for the conflicts among nonwhite vertices give the packing coloring. -/
theorem Least.finish (h : Least G) {i : V → Int} (val : h.X.Valid i) (L : List V)
    (all : ∀ x, i x = 0 → x ∈ L) (c : Critical.Color h.H L 5) : False := by
  obtain ⟨f,lt,ne⟩ := c
  let k : V → Fin 6 := fun x => if hx : i x = 0 then ⟨f x + 1,by have := lt x (all x hx); omega⟩ else 0
  have kz : ∀ x, i x ≠ 0 → k x = 0 := fun x hx => dif_neg hx
  have kv : ∀ x, i x = 0 → (k x).val = f x + 1 := fun x hx => by simp [k,hx]
  have white : ∀ x y, G.Adj x y → i x = 1 → i y = 0 := by
    intro x y e ix
    rcases val x with ⟨_,n⟩|⟨z,_⟩
    · have := (Exchange.Graph.lower h.geo (Exchange.Graph.flags val) (h.A_iff.mpr e)).1
      rcases Exchange.Graph.flags val y with q|q
      · exact q
      · omega
    · omega
  have far : ∀ x y, x ≠ y → (G.Adj x y ∨ ∃ a, G.Adj x a ∧ G.Adj y a) → k x ≠ 0 → k x ≠ k y := by
    intro x y n e hx eq
    have ix : i x = 0 := by by_contra q; exact hx (kz x q)
    have iy : i y = 0 := by by_contra q; exact hx (eq.trans (kz y q))
    apply ne x (all x ix) y (all y iy) (h.H_iff.mpr ((near_iff h).mpr ⟨n,e⟩))
    have := congrArg Fin.val eq
    rw [kv x ix,kv y iy] at this
    omega
  refine h.bad ⟨k,?_,?_⟩
  · intro x y e
    by_cases ix : i x = 0
    · exact far x y e.ne (.inl e) (fun q => by have := kv x ix; simp [q] at this)
    · have iy := white x y e ((Exchange.Graph.flags val x).resolve_left ix)
      exact fun q => far y x e.ne.symm (.inl e.symm)
        (fun q => by have := kv y iy; simp [q] at this) q.symm
  · exact fun x y z n e e' hx => far x z n (.inr ⟨y,e,e'.symm⟩) hx

end SubcubicPacking
