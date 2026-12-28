import NearStrip
import PinPeak

/-! Reindex pairs by affected site first, then by the emitting
site within the same block. Costs may have either sign. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule DyadLaw Margins
open scoped Classical
variable {d : Data} {w : DyadLaw.Sample} {i j : Fin d.g.m}

def closeSites (d : Data) (w : DyadLaw.Sample) (i j : Fin d.g.m) :=
  d.C.D ≤ i.val ∧ block d.C.D (k d.N w.1) i = block d.C.D (k d.N w.1) j ∧
    i.val ≤ j.val + d.q w.1 ∧ j.val ≤ i.val + d.q w.1

theorem closeSites.of_lt (hi : d.C.D ≤ i.val)
    (hb : block d.C.D (k d.N w.1) i = block d.C.D (k d.N w.1) j)
    (hl : j < i) (ht : ((i.val-j.val:ℕ):ℝ) < d.η * k d.N w.1) : d.closeSites w i j := by
  have hq : i.val-j.val ≤ d.q w.1 := by exact_mod_cast ht.le.trans (Nat.le_ceil _)
  rw [Fin.lt_def] at hl
  exact ⟨hi,hb,by omega,by omega⟩

theorem closeSites.swap (h : d.closeSites w i j) (hj : d.C.D ≤ j.val) :
    d.closeSites w j i := ⟨hj,h.2.1.symm,h.2.2.2,h.2.2.1⟩

variable (d : Data) (w : DyadLaw.Sample)
local notation "N" => k d.N (Sigma.fst w)

def nearPairs (G : Fin d.g.m → Fin d.g.m → ℝ) :=
  ∑ B ∈ range (2^w.1), ∑ u ∈ range (N),
    ∑ l ∈ nearSlots (N) (d.q w.1) u, G (d.atSlot (N) B u) (d.atSlot (N) B l)

theorem near_order (hw : w ∈ d.Q.S) (G : Fin d.g.m → Fin d.g.m → ℝ)
    (hg : ∀ i, ∀ j ∈ d.sites, G i j ≠ 0 → d.closeSites w i j) :
    (∑ i, ∑ j ∈ d.sites, G i j) = d.nearPairs w G := by
  have hs : w.1 ≤ d.N := (mem.mp hw).1
  have he : (∑ i ∈ d.sites, ∑ j ∈ d.sites, G i j) = ∑ i, ∑ j ∈ d.sites, G i j := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hn
    refine sum_eq_zero fun j hj => ?_
    exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,(hg i j hj h).1⟩)
  rw [← he,d.sum_blocks hs,nearPairs]
  refine sum_congr rfl fun B hB => sum_congr rfl fun u hu => ?_
  have hb := block_fit (d := d) hs (mem_range.mp hB)
  have hu' := mem_range.mp hu
  let e := d.atSlot (N) B
  let S := nearSlots (N) (d.q w.1) u
  have hmem (l : ℕ) (hl : l ∈ S) : l < (N) := mem_range.mp (mem_filter.mp hl).1
  have hr : S.image e ⊆ d.sites := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(hb.read (hmem l hl)).1.1⟩
  have hin : Set.InjOn e S := by
    intro l hl m hm hm'
    have hh := congrArg (fun i : Fin d.g.m => slot d.C.D (N) i) hm'
    exact ((hb.read (hmem l hl)).2.symm.trans hh).trans (hb.read (hmem m hm)).2
  have hh : ∑ j ∈ S.image e, G (e u) j = ∑ j ∈ d.sites, G (e u) j := by
    refine sum_subset hr ?_
    intro j hj hn
    by_contra hne
    obtain ⟨_,heq,h₁,h₂⟩ := hg _ _ hj hne
    have hj' : d.inBlock (N) B j :=
      ⟨(mem_filter.mp hj).2,heq.symm.trans (hb.read hu').1.2⟩
    let l := slot d.C.D (N) j
    have hl : l < (N) := Nat.mod_lt _ (k_pos ..)
    have hel : e l = j := hb.write (k_pos ..) hj'
    apply hn
    refine mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,?_⟩,hel⟩
    have hjv : j.val = d.C.D+(N)*B+l := (congrArg Fin.val hel.symm).trans (hb.val hl)
    have huv : (e u).val = d.C.D+(N)*B+u := hb.val hu'
    omega
  rw [sum_image hin] at hh
  exact hh.symm

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.near_order
