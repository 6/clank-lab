import KeyMass

/-! Index each full block in increasing order, and partition the
suffix sum over these lists. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset DyadLaw Margins
variable (d : Data) (k B : ℕ)

def fits := d.C.D + k * (B+1) ≤ d.g.m
def atSlot (l : ℕ) : Fin d.g.m :=
  if h : d.C.D + k*B + l < d.g.m then ⟨_,h⟩ else ⟨0,d.g.phases⟩

variable {d k B} {l : ℕ} {i : Fin d.g.m}

theorem fits.val (h : d.fits k B) (hl : l < k) :
    (d.atSlot k B l).val = d.C.D + k*B + l := by
  unfold fits at h
  rw [Nat.mul_succ] at h
  rw [atSlot,dite_eq_left (by omega)]

theorem fits.suffix (h : d.fits k B) (l : ℕ) (hl : l < k) :
    d.T.D ≤ (d.atSlot k B l).val := by
  rw [h.val hl]
  change d.C.D ≤ _
  omega

theorem fits.order (h : d.fits k B) (a b : ℕ) (hab : a < b) (hb : b < k) :
    d.atSlot k B a < d.atSlot k B b := by
  rw [Fin.lt_def,h.val hb,h.val (hab.trans hb)]
  omega

theorem fits.read (h : d.fits k B) (hl : l < k) :
    d.inBlock k B (d.atSlot k B l) ∧ slot d.C.D k (d.atSlot k B l) = l := by
  have hk : 0 < k := by omega
  have h₁ := h.val hl
  have he : (d.atSlot k B l).val - d.C.D = l + k * B := by omega
  refine ⟨⟨h.suffix _ hl,?_⟩,?_⟩
  · rw [block,he,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hl,zero_add]
  · rw [slot,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

theorem fits.write (h : d.fits k B) (hk : 0 < k) (hi : d.inBlock k B i) :
    d.atSlot k B (slot d.C.D k i) = i := by
  have he : k * B + slot d.C.D k i = i.val - d.C.D := by
    rw [← hi.2]
    exact Nat.div_add_mod _ _
  apply Fin.ext
  rw [h.val (show slot d.C.D k i < k from Nat.mod_lt _ hk)]
  have := hi.1
  omega

theorem block_fit {s : ℕ} (hs : s ≤ d.N) (hb : B < 2^s) : d.fits (DyadLaw.k d.N s) B := by
  change d.T.D + _ ≤ d.T.D + n d.N
  rw [← blocks hs,mul_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _

theorem sum_blocks (d : Data) {s : ℕ} (hs : s ≤ d.N) (f : Fin d.g.m → ℝ) :
    (∑ i ∈ d.sites, f i) = ∑ B ∈ range (2^s), ∑ l ∈ range (DyadLaw.k d.N s), f (d.atSlot (DyadLaw.k d.N s) B l) := by
  let u := DyadLaw.k d.N s
  have hk := k_pos d.N s
  have hB (p : ℕ × ℕ) (hp : p ∈ range (2^s) ×ˢ range u) :
      d.inBlock u p.1 (d.atSlot u p.1 p.2) ∧ slot d.C.D u (d.atSlot u p.1 p.2) = p.2 :=
    (block_fit (d := d) hs (mem_range.mp (mem_product.mp hp).1)).read
      (mem_range.mp (mem_product.mp hp).2)
  symm
  rw [← sum_product']
  apply sum_bij (fun p _ => d.atSlot u p.1 p.2)
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _, (hB p hp).1.1⟩
  · intro p hp q hq he
    have h := hB p hp
    rw [he] at h
    exact Prod.ext (h.1.2.symm.trans (hB q hq).1.2) (h.2.symm.trans (hB q hq).2)
  · intro i hi
    have hd := (mem_filter.mp hi).2
    have hb : block d.C.D u i < 2^s := by
      have hm : i.val < d.C.D + 2^s*u := by rw [show 2^s*u = n d.N from blocks hs]; exact i.isLt
      rw [block,Nat.div_lt_iff_lt_mul hk]
      exact (tsub_lt_iff_left hd).mpr hm
    exact ⟨(_,slot d.C.D u i),mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr
      (Nat.mod_lt _ hk)⟩,(block_fit hs hb).write hk ⟨hd,rfl⟩⟩
  · exact fun _ _ => rfl

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.order
#print axioms Traffic.V2.Dyadic.Data.sum_blocks
