import LevelSize

/-! At the local time of an anchor, the forward site has reached
an interior level if its offset is in the specified range. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule
open scoped Classical
noncomputable section
variable (d : Data) (x : Fin d.g.m → ℕ) (j : ℕ) {a b : Keys.Label d.g.m}

def localTime (i : Fin d.g.m) (b : Keys.Label d.g.m) :=
  keyTime d.C x j b - (j*d.C.ν)*i.val

theorem local_upper (hb : b ∈ E d.C x) {i : Fin d.g.m} (hi : b.1 ≤ i) :
    d.localTime x j i b ≤ h d.C := by
  have hν := d.sizes.hν
  apply sub_le_iff_le_add.mpr
  exact add_le_add ((memE ..).mp hb).2 (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi) (by positivity))

theorem forward_admitted (hb : b ∈ E d.C x) (hi : b.1 < a.1)
    (hl : a.2 ∈ Icc 2 d.C.L) (ht : keyTime d.C x j a < keyTime d.C x j b) :
    a ∈ E d.C x := by
  refine (memE ..).mpr ⟨⟨((memE ..).mp hb).1.1.trans hi.le, mem_Icc.mp hl⟩,?_⟩
  exact (lt_sub_iff_add_lt.mpr ht).le.trans (d.local_upper x j hb hi.le)

theorem forward_level {X T : ℝ}
    (hx : h d.C - log d.T.U ≤ X) (ht : T ≤ h d.C)
    (hmin : X + log (4*d.C.τ / d.δ^2) + d.C.ν < T) :
    ∃ l : ℕ, 2 ≤ l ∧ l < d.C.L ∧ 2*d.C.τ ≤ l*d.C.τ*d.δ^2 ∧
      X + Band.roundedLog d.C.ν (l*d.C.τ) < T ∧
      T ≤ X + Band.roundedLog d.C.ν (↑(l+1)*d.C.τ) := by
  have htau := d.sizes.ht
  have hν := d.sizes.hν
  have hd := d.hd
  have hs : d.δ^2 ≤ 1 := by nlinarith [d.hs]
  let f (l : ℕ) := X + Band.roundedLog d.C.ν (l*d.C.τ)
  have early {l : ℕ} (hl : 0 < l) (hm : l*d.C.τ*d.δ^2 ≤ 4*d.C.τ) : f l < T := by
    have he := Real.log_le_log (by positivity) ((le_div_iff₀ (sq_pos_of_pos hd)).mpr hm)
    unfold f
    linarith [(Band.roundedLog_bounds hν (l*d.C.τ)).2]
  have late : T ≤ f d.C.L := by
    have hcap : (d.C.L:ℝ)*d.C.τ = d.T.U := d.T.cap
    unfold f
    rw [hcap]
    linarith [(Band.roundedLog_bounds hν d.T.U).1]
  have hL : 2 ≤ d.C.L := by
    change 2 ≤ 4*d.T.H*d.T.U
    have hu := d.T.unit
    have hh := d.T.refinement
    nlinarith
  let S := (Icc 2 d.C.L).filter fun l => f l < T
  have hS : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hL⟩,
    early (by decide) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hs htau.le])⟩
  have hne : S.Nonempty := ⟨_,hS⟩
  let l := S.max' hne
  have hl := max'_mem S hne
  obtain ⟨hll,hlT⟩ := mem_filter.mp hl
  obtain ⟨hl₂,hlL⟩ := mem_Icc.mp hll
  have hlt : l < d.C.L := lt_of_le_of_ne hlL (fun e => hlT.not_ge (by change T ≤ f l; rw [e]; exact late))
  have hnext : T ≤ f (l+1) := by
    by_contra! ht'
    have h := le_max' S (l+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hlt⟩, ht'⟩)
    exact (Nat.lt_succ_self l).not_ge h
  refine ⟨l,hl₂,hlt,?_,hlT,hnext⟩
  by_contra! hlt'
  apply hnext.not_gt
  apply early (by omega)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hs htau.le]

theorem forward_index {i : Fin d.g.m} {A : ℝ} (hi : b.1 < i) (hb : b ∈ E d.C x)
    (ho : h d.C - log d.T.U ≤ d.C.X (x i))
    (hc : |d.C.X (x i)| ≤ A)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν < d.localTime x j i b) :
    ∃ l : ℕ, 2 ≤ l ∧ l < d.C.L ∧ 2*d.C.τ ≤ l*d.C.τ*d.δ^2 ∧
      (x i:ℤ) ∈ Ico (d.tie x j (i,l) b - d.width l) (d.tie x j (i,l) b) := by
  have hmin : d.C.X (x i) + log (4*d.C.τ / d.δ^2) + d.C.ν < d.localTime x j i b :=
    lt_of_le_of_lt (by gcongr; exact (abs_le.mp hc).2) ht
  obtain ⟨l,h₁,h₂,h₃,h₄,h₅⟩ := d.forward_level ho (d.local_upper x j hb hi.le) hmin
  refine ⟨l,h₁,h₂,h₃,(d.level_band x j (i,l) b hi.ne' (x i)).mp ?_⟩
  dsimp only
  rw [Function.update_eq_self]
  exact ⟨lt_sub_iff_add_lt.mp h₄,sub_le_iff_le_add.mp h₅⟩

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.local_upper
#print axioms Traffic.V2.Dyadic.Data.forward_admitted
#print axioms Traffic.V2.Dyadic.Data.forward_level
#print axioms Traffic.V2.Dyadic.Data.forward_index
