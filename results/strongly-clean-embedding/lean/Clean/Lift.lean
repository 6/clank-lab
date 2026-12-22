import Clean.Defs

namespace Clean
open Module LinearMap
noncomputable section
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

lemma factor (D : U →ₗ[K] V) (L : Dual K U) (h : ∀ x, D x = 0 → L x = 0) :
    ∃ g : Dual K V, ∀ x, g (D x) = L x := by
  let F := (D.ker.liftQ L (show D.ker ≤ L.ker from fun x => h x)).comp
    D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := F.exists_extend
  refine ⟨g, fun x => ?_⟩
  have e := LinearMap.congr_fun hg (D.rangeRestrict x)
  change g (D x) = (D.ker.liftQ L (fun x => h x)) (D.quotKerEquivRange.symm ⟨D x, D.mem_range_self x⟩) at e
  rw [quotKerEquivRange_symm_apply_image] at e
  exact e

def rank (f : Dual K U) : V →ₗ[K] (U →ₗ[K] V) where
  toFun := f.smulRight
  map_add' x y := by ext; simp [smul_add]
  map_smul' a x := by ext u; exact smul_comm (f u) a x

lemma traceForm (K U : Type*) [Field K] [AddCommGroup U] [Module K U] :
    ∃ τ : Dual K (End K U), ∀ (f : Dual K U) (x : U), τ (f.smulRight x) = f x := by
  classical
  let ι := Free.ChooseBasisIndex K U
  let b : Basis ι K U := Free.chooseBasis K U
  let diag : End K U →ₗ[K] (ι → K) :=
    { toFun := fun A i => b.repr (A (b i)) i
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let sum : Dual K (ι →₀ K) := Finsupp.lsum K (fun _ => LinearMap.id)
  obtain ⟨s,hs⟩ := factor (Finsupp.lcoeFun : (ι →₀ K) →ₗ[K] (ι → K)) sum
    (by intro a ha; have : a = 0 := by ext i; exact congrFun ha i
        rw [this, map_zero])
  refine ⟨s.comp diag, fun f x => ?_⟩
  suffices h : (s.comp diag).comp (rank f) = f from LinearMap.congr_fun h x
  apply b.ext
  intro i
  have hd : diag (f.smulRight (b i)) =
      Finsupp.lcoeFun (R := K) (Finsupp.single i (f (b i))) := by
    ext j
    change b.repr (f (b j) • b i) j = Finsupp.single i (f (b i)) j
    by_cases e : i = j
    · subst j; simp
    · simp [e]
  change s (diag (f.smulRight (b i))) = _
  rw [hd, hs]
  exact Finsupp.lsum_single K (fun _ : ι => (LinearMap.id : K →ₗ[K] K)) i _

def LocalNil (A : End K U) := ∀ x, ∃ n : ℕ, (A ^ n) x = 0

/-- The invariant section of restriction. No topological dual is used. -/
theorem sectionDual (T : End K V) (A : End K U) (i : U →ₗ[K] V)
    (hi : Function.Injective i) (ht : ∀ x, T (i x) = i (A x))
    (pre : ∀ x, T x ∈ i.range → x ∈ i.range) (nil : LocalNil A) :
    ∃ s : Dual K U →ₗ[K] Dual K V, (∀ f, i.dualMap (s f) = f) ∧
      ∀ f, T.dualMap (s f) = s (A.dualMap f) := by
  obtain ⟨p,hp'⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  have hp (x) : p (i x) = x := LinearMap.congr_fun hp' x
  let q : End K V := LinearMap.id - i.comp p
  let d : V →ₗ[K] U := A.comp p - p.comp T
  have hq (x) : q (i x) = 0 := by simp [q,hp]
  have hd (x) : d (i x) = 0 := by simp [d,hp,ht]
  obtain ⟨τ,hτ⟩ := traceForm K U
  let D : (U →ₗ[K] V) →ₗ[K] (U →ₗ[K] V) :=
    { toFun := fun G => q.comp (T.comp G - G.comp A)
      map_add' := by intros; ext; simp [add_sub_add_comm]
      map_smul' := by intros; ext; simp [smul_sub] }
  let L : Dual K (U →ₗ[K] V) := τ.comp (llcomp K U V U d)
  have hker (G : (U →ₗ[K] V)) (hG : D G = 0) : L G = 0 := by
    have mem (n : ℕ) (x : U) (hx : (A^n) x = 0) : G x ∈ i.range := by
      induction n generalizing x with
      | zero =>
        rw [pow_zero, End.one_apply] at hx
        rw [hx, map_zero]; exact zero_mem _
      | succ n ih =>
        rw [pow_succ, End.mul_apply] at hx
        have e := LinearMap.congr_fun hG x
        change T (G x) - G (A x) - i (p (T (G x) - G (A x))) = 0 at e
        apply pre
        exact (sub_add_cancel (T (G x)) (G (A x))) ▸
          (i.range.add_mem (show T (G x) - G (A x) ∈ i.range from
            ⟨_, (sub_eq_zero.mp e).symm⟩) (ih _ hx))
    have vanish : d.comp G = 0 := by
      ext x
      obtain ⟨n,hn⟩ := nil x
      obtain ⟨y,hy⟩ := mem n x hn
      change d (G x) = 0
      rw [← hy, hd]
    change τ (d.comp G) = 0
    rw [vanish,map_zero]
  obtain ⟨h,hh⟩ := factor D L hker
  let w : Dual K (U →ₗ[K] V) := h.comp (llcomp K U V V q)
  let s : Dual K U →ₗ[K] Dual K V :=
    { toFun := fun f => f.comp p + w.comp (rank f)
      map_add' := by
        intro f g; ext v
        have e : rank (f+g) v = rank f v + rank g v := by ext; simp [rank,add_smul]
        simp only [add_apply,comp_apply,e,map_add,add_add_add_comm]
      map_smul' := by
        intro a f; ext v
        have e : rank (a • f) v = a • rank f v := by ext; simp [rank,mul_smul]
        simp only [add_apply,comp_apply,e,map_smul,smul_apply,RingHom.id_apply,smul_add] }
  refine ⟨s, fun f => ?_, fun f => ?_⟩
  · ext x
    change f (p (i x)) + h (q.comp (f.smulRight (i x))) = f x
    have e : q.comp (f.smulRight (i x)) = 0 := by ext; simp [hq]
    rw [hp,e,map_zero,add_zero]
  · ext v
    have e : D (f.smulRight v) =
        q.comp (f.smulRight (T v)) - q.comp ((A.dualMap f).smulRight v) := by
      ext; simp [D]
    have e' : d.comp (f.smulRight v) = f.smulRight (d v) := by ext; simp
    have a := hh (f.smulRight v)
    change h (D _) = τ (d.comp (f.smulRight v)) at a
    rw [e, map_sub, e', hτ] at a
    change _ = f (A (p v) - p (T v)) at a
    rw [map_sub] at a
    change f (p (T v)) + h (q.comp (f.smulRight (T v))) =
      f (A (p v)) + h (q.comp ((A.dualMap f).smulRight v))
    exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp a)
end
end Clean
