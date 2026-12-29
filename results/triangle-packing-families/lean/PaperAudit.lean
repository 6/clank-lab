import Arc
import Blocks
import Certificates
import Explicit

/-! Axiom checks for the numbered results. -/

namespace TrianglePacking.Slit

/-- Both parts of Lemma 3. The indices (j,r) are the differences of the
lattice indices of a site of Y and a site of X, in that order. -/
theorem edge {η e : ℝ} (hη : 0 ≤ η) (hη' : η < 1/4) (hs : unitSep (1-η) e) :
    (∀ j r : ℤ, 0 ≤ e → 1 ≤ j+r → unitSep (j + (r : ℝ)/2 - η) (r * H + e)) ∧
    (∀ j r : ℤ, e ≤ 0 → 1 ≤ j → unitSep (j + (r : ℝ)/2 - η) (r * H + e)) :=
  ⟨fun j r he => edge_a hη hη' he hs j r, fun j r he => edge_b hη hη' he hs j r⟩

end TrianglePacking.Slit

/-- info: 'TrianglePacking.Slit.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.edge

/-- info: 'TrianglePacking.Slit.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.wide

/-- info: 'TrianglePacking.tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.tight

/-- info: 'TrianglePacking.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.fixed

/-- info: 'TrianglePacking.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.full

/-- info: 'TrianglePacking.one_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.one_disk

/-- info: 'TrianglePacking.oler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.oler

/-- info: 'TrianglePacking.Slit.edge_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.edge_a

/-- info: 'TrianglePacking.Slit.edge_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.edge_b

/-- info: 'TrianglePacking.Slit.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.chain

/-- info: 'TrianglePacking.Slit.nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.nest

/-- info: 'TrianglePacking.Slit.Block.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.Block.separated

/-- info: 'TrianglePacking.Slit.v_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.v_concave

/-- info: 'TrianglePacking.Slit.v_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.v_right

/-- info: 'TrianglePacking.Slit.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Slit.uniform

/-- info: 'TrianglePacking.uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.uniform_bound

/-- info: 'TrianglePacking.all_q_packings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.all_q_packings

/-- info: 'TrianglePacking.stretch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.stretch_le

/-- info: 'TrianglePacking.Pattern.prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.Pattern.prop

/-- info: 'TrianglePacking.z_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.z_lemma

/-- info: 'TrianglePacking.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.single

/-- info: 'TrianglePacking.single_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.single_packing

/-- info: 'TrianglePacking.certified_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.certified_of_row

/-- info: 'TrianglePacking.table1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.table1_ok

/-- info: 'TrianglePacking.table2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.table2_ok

/-- info: 'TrianglePacking.certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.certificates

/-- info: 'TrianglePacking.even_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.even_packing

/-- info: 'TrianglePacking.odd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.odd_ok

/-- info: 'TrianglePacking.KernelOdd.rip_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.KernelOdd.rip_of_checked

/-- info: 'TrianglePacking.odd_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.odd_packing

/-- info: 'TrianglePacking.two_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.two_packing

/-- info: 'TrianglePacking.CagePattern.need' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.CagePattern.need

/-- info: 'TrianglePacking.CagePattern.excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.CagePattern.excess

/-- info: 'TrianglePacking.odd_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.odd_excess

/-- info: 'TrianglePacking.RealLayer.stretch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.RealLayer.stretch

/-- info: 'TrianglePacking.RealLayer.of_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.RealLayer.of_integer

/-- info: 'TrianglePacking.table_parameters' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.table_parameters

/-- info: 'TrianglePacking.table_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.table_layers

namespace TrianglePacking

/-- The three comparisons in Theorem 2, with feasibility supplying nonnegative excess. -/
theorem explicit_packings :
    (∀ k : ℕ, 734 ≤ k → ∀ (s : ℝ) (u w e : ℕ → ℝ),
      Fits (T (2*k)+1) (2*k-1+s) → Pattern k 1 s u w e →
      L (T (2*k)+1) < 2*k-1+s) ∧
    (∀ k : ℕ, 734 ≤ k → ∀ (s : ℝ) (u w e : ℕ → ℝ)
        (A3 A5 A6 A7 A8 A10 : ℝ × ℝ) (a4 a9 a11 : ℝ),
      Fits (T (2*k+1)+1) (2*k+s) →
      CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e →
      L (T (2*k+1)+1) < 2*k+s) ∧
    (∀ k : ℕ, 759 ≤ k → ∀ (s : ℝ) (u w e : ℕ → ℝ),
      Fits (T (3*k+1)+2) (3*k+s) → Pattern k 2 s u w e →
      L (T (3*k+1)+2) < 3*k+s) :=
  ⟨@even_packing, @odd_packing, @two_packing⟩

end TrianglePacking

/-- info: 'TrianglePacking.explicit_packings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.explicit_packings
