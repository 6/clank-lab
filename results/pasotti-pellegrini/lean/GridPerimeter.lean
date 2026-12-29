import GridCells

/-!
# The four edges of a reservation

Use pair index zero on both chosen axes. The three canonical cells have
supports {i}, {j}, {i,j}. Two edges change each coordinate and the central
vertex of the 3 by 3 subgrid does not occur.
-/

namespace GridParity
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I] {b : I → ℕ} [∀ i, NeZero (b i)]

def base (b : I → ℕ) [∀ i, NeZero (b i)] (s : Finset I) : Cell b :=
  fun i => if i ∈ s then some 0 else none

@[simp] lemma support_base (s : Finset I) : support (base b s) = s := by
  ext k
  by_cases hk : k ∈ s <;> simp [support, base, hk]

lemma perimeter {i j : I} (h : i ≠ j) :
    Matching axis (vertices (base b {i}) + (vertices (base b {j}) + vertices (base b {i,j})))
      (({j} + {i}) + ({j} + ({i} : Multiset I))) := by
  have h₀ : axis j (vertex (base b {i}) ∅) (vertex (base b {i,j}) ∅) := by
    intro k hk
    simp [vertex, base, hk]
  have h₁ : axis i (vertex (base b {j}) ∅) (vertex (base b {i,j}) {i}) := by
    intro k hk
    simp [vertex, base, hk]
  have h₂ : axis j (vertex (base b {i}) {i}) (vertex (base b {i,j}) {i,j}) := by
    intro k hk
    simp [vertex, base, hk]
  have h₃ : axis i (vertex (base b {j}) {j}) (vertex (base b {i,j}) {j}) := by
    intro k hk
    simp [vertex, base, hk]
  simp only [vertices, support_base, power_one, power_two h, Multiset.map_add,
    Multiset.map_singleton]
  convert ((Matching.edge h₀).add (.edge h₁)).add ((Matching.edge h₂).add (.edge h₃)) using 1
  ac_rfl

def Available (p : Multiset (Cell b)) (O : Finset I) : Prop :=
  (∀ i ∈ O, base b {i} ∈ p) ∧
  (∀ i ∈ O, ∀ j ∈ O, i ≠ j → base b {i,j} ∈ p)

lemma remove_three {p : Multiset (Cell b)} {O : Finset I} (ha : Available p O)
    {i j : I} (hi : i ∈ O) (hj : j ∈ O) (h : i ≠ j) :
    ∃ q, p = base b {i} ::ₘ base b {j} ::ₘ base b {i,j} ::ₘ q ∧
      Available q ((O.erase i).erase j) := by
  have inj : Function.Injective (base b) := Function.LeftInverse.injective (g := support)
    (fun s => support_base s)
  obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem (ha.1 i hi)
  have hj' := ha.1 j hj
  simp only [Multiset.mem_cons, inj.eq_iff, singleton_inj] at hj'
  obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem (hj'.resolve_left h.symm)
  have hij := ha.2 i hi j hj h
  have key {k : I} : ({i,j} : Finset I) ≠ {k} := by
    intro he
    have := congrArg Finset.card he
    simp [h] at this
  simp only [Multiset.mem_cons, inj.eq_iff, key, false_or] at hij
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hij
  refine ⟨q, rfl, ?_⟩
  have remain {x : I} (hx : x ∈ (O.erase i).erase j) {s : Finset I} (hs : x ∈ s)
      (hm : base b s ∈ base b {i} ::ₘ base b {j} ::ₘ base b {i,j} ::ₘ q) : base b s ∈ q := by
    obtain ⟨hxj, hx'⟩ := mem_erase.mp hx
    have hxi := (mem_erase.mp hx').1
    simp only [Multiset.mem_cons, inj.eq_iff] at hm
    rcases hm with rfl | rfl | rfl | hq
    · simp [hxi] at hs
    · simp [hxj] at hs
    · simp [hxi, hxj] at hs
    · exact hq
  have old : (O.erase i).erase j ⊆ O := (erase_subset _ _).trans (erase_subset _ _)
  exact ⟨fun x hx => remain hx (by simp) (ha.1 x (old hx)),
    fun x hx y hy hxy => remain hx (by simp) (ha.2 x (old hx) y (old hy) hxy)⟩

theorem materialize (binary : Binary I) {O : Finset I} {m : Multiset I}
    {u : Multiset (Finset I)} (r : Resolved O m u)
    (p : Multiset (Cell b)) (ha : Available p O)
    (hne : ∀ c ∈ p, (support c).Nonempty) (hs : stock p = u) :
    Matching axis (p.bind vertices) (credits p + m) := by
  induction r generalizing p with
  | even alloc =>
    rw [← hs] at alloc
    exact fill_even binary p hne _ alloc
  | @pair O i j m u hi hj h _ ih =>
    obtain ⟨q, rfl, hq⟩ := remove_three ha hi hj h
    have sq : stock q = u := by
      simpa [stock, units, h, Multiset.replicate_one] using hs
    have hq' := ih q hq (fun c hc => hne c (by simp [hc])) sq
    have hper := perimeter (b := b) h
    have hcr : credits (base b {i} ::ₘ base b {j} ::ₘ base b {i,j} ::ₘ q) =
        {i} + ({j} + credits q) := by simp [credits, credit, h]
    rw [hcr, Multiset.cons_bind, Multiset.cons_bind, Multiset.cons_bind,
      ← Multiset.singleton_add i, ← Multiset.singleton_add j]
    convert hper.add hq' using 1 <;> ac_rfl

#print axioms materialize
end GridParity
