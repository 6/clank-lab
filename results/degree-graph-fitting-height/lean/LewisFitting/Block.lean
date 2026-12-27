import LewisFitting.Little
import Mathlib.Algebra.Module.ZMod

/- A detecting simple block for the elementary
abelian subgroup, built inside a coprime difference space. -/
namespace Lewis
variable {G M E : Type} [Group G] [AddCommGroup M] [AddCommGroup E]
  {r : ℕ} {α : Multiplicative E →* AutA M} {W : AddSubgroup M}

theorem simpleInside [Finite M] (s : Stable α W) (ne : W ≠ ⊥) :
    ∃ L ≤ W, Atom α L := by
  let S := {L : AddSubgroup M | L ≤ W ∧ Stable α L ∧ L ≠ ⊥}
  obtain ⟨L,⟨le,sl,nl⟩,minL⟩ := Set.Finite.exists_minimal (Set.toFinite S)
    (show S.Nonempty from ⟨W,le_rfl,s,ne⟩)
  refine ⟨L,le,nl,sl,fun D h sd => ?_⟩
  by_cases b : D = ⊥
  · exact .inl b
  exact .inr (le_antisymm h (minL ⟨h.trans le,sd,b⟩ h))

theorem actsCommute (α : Multiplicative E →* AutA M) (a b : Multiplicative E) (v : M) :
    α a (α b v) = α b (α a v) := by
  rw [← LinearEquiv.mul_apply,← map_mul,mul_comm,map_mul,LinearEquiv.mul_apply]

theorem Atom.uniform (s : Atom α W) (a : Multiplicative E)
    {v : M} (hv : v ∈ W) (nv : v ≠ 0) (fix : α a v = v) :
    ∀ w ∈ W, α a w = w := by
  let D := W ⊓ fixedBy α (Subgroup.zpowers a)
  have st : Stable α D := fun g _ h => ⟨s.2.1 g _ h.1, fixedStable _ _ g _ h.2⟩
  have m : v ∈ D := ⟨hv,fun _ h => (Subgroup.zpowers_le.mpr
    (show a ∈ stab α v from fix)) h⟩
  have top := (s.2.2 _ inf_le_left st).resolve_left
    (fun h => nv (show v ∈ (⊥ : AddSubgroup M) by rw [← h]; exact m))
  exact fun w hw => (show w ∈ D by rw [show D = W from top]; exact hw).2 a (Subgroup.mem_zpowers a)

theorem detectBlock [Finite M] (d : ModuleData G M)
    {R : Subgroup (up G)} [R.Normal] (pr : r.Prime) (pR : IsPGroup r R)
    (ι : Multiplicative E →* up G) (δ : Multiplicative E)
    (mem : ι δ ∈ R) (ne : ι δ ≠ 1) (ord : δ^r = 1) :
    ∃ W, Atom (d.ρ.comp ι) W ∧ ∀ w ∈ W, w ≠ (0:M) →
      d.ρ (ι δ) w ≠ w ∧ r • w ≠ 0 := by
  obtain ⟨L,s,x,hx,mv⟩ := d.separates ne
  obtain ⟨p,pp,exp⟩ := s.prime
  have cop : r.Coprime p := (Nat.coprime_primes pr pp).mpr (by
    intro e
    subst p
    exact mv (s.unipotent pr exp pR x hx _ mem))
  have inject (w : M) (hw : w ∈ L) (nz : w ≠ 0) : r • w ≠ 0 := by
    intro h
    have u := (cop.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero h)).eq_one_of_dvd
      (addOrderOf_dvd_of_nsmul_eq_zero (show p • w = 0 from congrArg Subtype.val (exp ⟨w,hw⟩)))
    exact nz (by simpa [u] using addOrderOf_nsmul_eq_zero w)
  let α := d.ρ.comp ι
  let f : M →+ M := (α δ).toLinearMap.toAddMonoidHom - AddMonoidHom.id M
  have st : Stable α (L.map f) := by
    rintro a _ ⟨v,hv,rfl⟩
    refine ⟨α a v,s.2.1 _ _ hv,?_⟩
    change α δ (α a v) - α a v = α a (α δ v - v)
    rw [map_sub,actsCommute]
  have nz : L.map f ≠ ⊥ := fun e => mv (sub_eq_zero.mp (show f x ∈ (⊥ : AddSubgroup M)
    by rw [← e]; exact ⟨x,hx,rfl⟩))
  obtain ⟨W,le,atW⟩ := simpleInside st nz
  refine ⟨W,atW,fun w hw nw => ?_⟩
  obtain ⟨v,hv,eq⟩ := AddSubgroup.mem_map.mp (le hw)
  change α δ v - v = w at eq
  have nr := inject w (eq ▸ L.sub_mem (s.2.1 _ v hv) hv) nw
  refine ⟨fun fix => nr ?_,nr⟩
  have step (j : ℕ) : α (δ^j) v = j • w + v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',map_mul,LinearEquiv.mul_apply,ih,map_add,map_nsmul,
        show α δ w = w from fix,sub_eq_iff_eq_add.mp eq,add_smul,one_smul,add_assoc]
  have u := step r
  rw [ord,map_one] at u
  exact add_right_cancel (u.symm.trans (zero_add v).symm)

variable [Fact r.Prime] [Module (ZMod r) E] {δ : E} {v : M}
local notation "ι" => Multiplicative.ofAdd
def traceLine (r : ℕ) [Fact r.Prime] [Module (ZMod r) E]
    (α : Multiplicative E →* AutA M) (v : M) (a : E) : M :=
  ∑ c : ZMod r, α (ι (c • a)) v

theorem traceZero (s : Atom α W) (hv : v ∈ W) {a : E} (mv : α (ι a) v ≠ v) :
    traceLine r α v a = 0 := by
  have fix : α (ι a) (traceLine r α v a) = traceLine r α v a := by
    unfold traceLine
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (g := fun c : ZMod r =>
      α (ι (((Equiv.addLeft 1) c) • a)) v) (fun c _ => ?_))
      (Equiv.sum_comp (Equiv.addLeft (1 : ZMod r)) (fun u => α (ι (u • a)) v))
    rw [← LinearEquiv.mul_apply,← map_mul,Equiv.coe_addLeft,add_smul,one_smul]
    rfl
  by_contra ne
  exact mv (s.uniform _ (W.sum_mem (fun i _ => s.2.1 _ _ hv)) ne fix _ hv)

theorem cosets (s : Atom α W) (hv : v ∈ W) (mv : α (ι δ) v ≠ v) (nr : r • v ≠ 0)
    (a : E) : ∃ c : ZMod r, α (ι (a + c • δ)) v = v := by
  by_contra! none
  have u : (∑ c : ZMod r, traceLine r α v (a + c • δ)) = 0 :=
    Finset.sum_eq_zero (fun c _ => traceZero s hv (none c))
  have e (j : ZMod r) : (∑ c : ZMod r, α (ι (j • (a + c • δ))) v) =
      if j = 0 then r • v else 0 := by
    by_cases zj : j = 0
    · subst j; simp [ZMod.card]
    rw [ite_eq_right_of_eq_false _ _ (eq_false zj)]
    have z : (∑ c : ZMod r, α (ι ((j*c) • δ)) v) = 0 :=
      (Equiv.sum_comp (Equiv.mulLeft₀ j zj) (fun u => α (ι (u • δ)) v)).trans (traceZero s hv mv)
    rw [← map_zero (α (ι (j • a))),← z,map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [smul_add,← mul_smul,← LinearEquiv.mul_apply,← map_mul]
    rfl
  unfold traceLine at u
  rw [Finset.sum_comm] at u
  simp_rw [e] at u
  exact nr (by simpa using u)

def Block (α : Multiplicative E →* AutA M) (x : Functional (ZMod r) E) (W : AddSubgroup M) :=
  Stable α W ∧ ∀ v ∈ W, v ≠ (0:M) → ∀ a : E, α (ι a) v = v ↔ x a = 0

theorem kernelBlock (s : Atom α W) (hv : v ∈ W) (mv : α (ι δ) v ≠ v) (nr : r • v ≠ 0) :
    ∃ x : Functional (ZMod r) E, x δ ≠ 0 ∧ Block α x W := by
  let C : Submodule (ZMod r) E := AddSubgroup.toZModSubmodule r (stab α v).toAddSubgroup
  have out : δ ∉ C := mv
  choose c hc using cosets s hv mv nr
  have h (a : E) : a + c a • δ ∈ C := hc a
  have uniq (a : E) (b : ZMod r) (k : a + b • δ ∈ C) : c a = b := by
    have u := C.sub_mem (h a) k
    rw [add_sub_add_left_eq_sub,← sub_smul] at u
    by_contra bad
    exact out (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr bad)] using C.smul_mem (c a-b)⁻¹ u)
  let l : E →+ ZMod r := {
    toFun := c
    map_zero' := uniq 0 0 (by simp)
    map_add' := fun a b => uniq _ _ (by rw [add_smul,add_add_add_comm]; exact C.add_mem (h a) (h b))
  }
  have ker (a : E) : a ∈ C ↔ c a = 0 :=
    ⟨fun ha => uniq _ 0 (by simpa using ha),fun e => by simpa [e] using h a⟩
  refine ⟨l.toZModLinearMap r,mt (ker δ).mpr out,s.2.1,fun w hw nw a => ?_⟩
  have nv : v ≠ 0 := fun e => nr (by rw [e,smul_zero])
  exact Iff.trans (show α (ι a) w = w ↔ α (ι a) v = v from
    ⟨fun f => s.uniform _ hw nw f _ hv,fun f => s.uniform _ hv nv f _ hw⟩) (ker a)

end Lewis
