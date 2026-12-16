import BondLaw
import SpinLattice

/- The relation of linked vertices at a meet may
   be strictly smaller than the intersection on a multigraph. -/
namespace Potts.FK
open Potts.Transfer
open scoped Classical
variable {d q N r : Nat} {ps qs : List (V d)}

private theorem count_mono {X : Type} (z : Fin q) (fs : List (X → Fin q))
    {P Q : X → Prop} {A B : X → X → Prop} (hp : ∀ i, Q i → P i)
    (ha : ∀ i j, B i j → A i j) :
    count z fs P A ≤ count z fs Q B := by
  unfold count compatibleSpins
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hi : Compatible z P A f → Compatible z Q B f :=
      fun ⟨h,k⟩ => ⟨fun i hi => h i (hp i hi),fun i j hj => k i j (ha i j hj)⟩
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

private abbrev colours (d q N : Nat) := vectors (List.finRange q) (cube d N).length

private theorem all_colours (z : Fin q) (f : Vertex d N → Fin q) :
    f ∈ colours d q N ↔ ∀ x, x ∉ List.finRange (cube d N).length → f x = z :=
  ⟨fun _ _ h => False.elim (h (List.mem_finRange _)),
    fun _ => vectorsMem _ (fun _ => List.mem_finRange _)⟩

private theorem mult_eq (hq : 0 < q) (b : Edge d → Bool) (ps : List (V d)) :
    spinMultiplicity b (fixes (q := q) N ps) =
      count ⟨0,hq⟩ (colours d q N) (fixed N ps) (linked N b) := by
  unfold spinMultiplicity count compatibleSpins colours
  congr 1
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [fix_iff ⟨0,hq⟩ rfl, comp_iff, Compatible, Vertex]

theorem mult_lattice (hq : 0 < q) (hp : ∀ i ∈ ps, i ∈ qs)
    (a b : Edge d → Bool) :
    spinMultiplicity a (fixes (q := q) N ps) * spinMultiplicity b (fixes (q := q) N qs) ≤
      spinMultiplicity (fun i => a i && b i) (fixes (q := q) N ps) *
      spinMultiplicity (fun i => a i || b i) (fixes (q := q) N qs) := by
  simp only [mult_eq hq]
  rw [Nat.mul_comm]
  have hh : ∀ i, fixed N ps i → fixed N qs i := by
    rintro i ⟨x,hx,h⟩
    exact ⟨x,hp x hx,h⟩
  apply Nat.le_trans (spinLattice ⟨0,hq⟩ (colours d q N)
    (vectorsNodup (List.nodup_finRange q) _) _ (all_colours _) _ _ hh (linked N b) (linked N a))
  apply Nat.mul_le_mul (count_mono _ _ (fun _ h => h) _) (count_mono _ _ (fun _ h => h) _)
  · rintro i j ⟨e,he,h,hx,hy⟩
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨⟨e,he,hb,hx,hy⟩,⟨e,he,ha,hx,hy⟩⟩
  · rintro i j ⟨e,he,h,hx,hy⟩
    rcases Bool.or_eq_true_iff.mp h with ha|hb
    · exact Or.inr ⟨e,he,ha,hx,hy⟩
    · exact Or.inl ⟨e,he,hb,hx,hy⟩

theorem law_lattice (hq : 0 < q) (t : Odds) (hp : ∀ i ∈ ps, i ∈ qs) :
    Lattice (law q N t ps) (law q N t qs) := by
  intro a b
  unfold law
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (factors _ _ (fun i => a i && b i))]
  apply Nat.mul_le_mul _ (mult_lattice hq hp a b)
  unfold factors
  induction edgeKeys d N with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm _ _ (if (a i || b i) then _ else _)]
    apply Nat.mul_le_mul _ ih
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;> rcases Bool.eq_false_or_eq_true (b i) with hb | hb <;> simp [ha, hb, Nat.mul_comm]

theorem law_sub (hq : 0 < q) (t : Odds) (a : Edge d → Bool) :
    law q N t ps a ≤ law q N t [] a := by
  unfold law
  simp only [mult_eq hq]
  apply Nat.mul_le_mul_left
  apply count_mono _ _ _ (fun _ _ h => h)
  simp [fixed]

theorem cost_pins (hq : 0 < q) (t : Odds) (ps : List (V d)) :
    total (edgeKeys d N) (law q N t []) ≤
      q^ps.length * total (edgeKeys d N) (law q N t ps) := by
  unfold total
  rw [← SliceFinite.sum_mul]
  apply total_le
  intro a
  unfold law
  simp only [mult_eq hq]
  rw [Nat.mul_left_comm (q^ps.length)]
  apply Nat.mul_le_mul_left
  have hu := count_le_pinList ⟨0,hq⟩ (colours d q N) (vectorsNodup (List.nodup_finRange q) _)
    _ (all_colours _) (fixed N []) (linked N a) (ps.map (vertexIndex N))
  have he : (fun y => fixed N [] y ∨ y ∈ ps.map (vertexIndex N)) = fixed N ps := by
    funext y
    simp [fixed, List.mem_map]
  rwa [he, List.length_map] at hu

theorem raise_pins (hq : 0 < q) (t : Odds) (x : V d) (hp : ∀ i ∈ ps, i ∈ qs) :
    mass d q t N (fun f => pins ps f ∧ arm x r f) * mass d q t N (pins qs) ≤
    mass d q t N (pins ps) * mass d q t N (fun f => pins qs f ∧ arm x r f) := by
  rw [pins_arm hq, pins_mass hq, pins_mass hq, pins_arm hq]
  exact holley _ _ _ (law_lattice hq t hp) _ (test_inc x)

end Potts.FK
