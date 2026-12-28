import MannCounts.Star

/-! # The rank bound: `log |W : W^p[W,F]| ≤ d + (d-1) log |F : W|` for every normal `W`

This one statement gives the upper bound of the theorem, and it is also what the lower
bound needs from above. -/

namespace Mann

open Subgroup
open scoped commutatorElement

variable {F : Type*} [Group F] {p : ℕ}

theorem finite_quot {W : Subgroup F} {N : ℕ} (hp : p.Prime) (h : W.index = p ^ N) :
    Finite (F ⧸ W) :=
  Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.ne_zero))

/-- A proper normal subgroup of `p`-power index has a normal subgroup just above it. -/
theorem exists_upper (hp : p.Prime) {W : Subgroup F} [W.Normal] {N : ℕ}
    (h : W.index = p ^ (N + 1)) :
    ∃ U : Subgroup F, U.Normal ∧ W ≤ U ∧ U.index = p ^ N ∧ W.relIndex U = p ∧ star p U ≤ W := by
  have := finite_quot hp h
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (F ⧸ W) = p ^ (N + 1) := h
  have : Nontrivial (F ⧸ W) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have hG : IsPGroup p (F ⧸ W) := IsPGroup.of_card hc
  have := hG.center_nontrivial
  obtain ⟨k, hk0, hk⟩ := (hG.to_subgroup (center (F ⧸ W))).nontrivial_iff_card.1 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center (F ⧸ W)) p
    (hk ▸ dvd_pow_self p hk0.ne')
  have hz' : orderOf (z : F ⧸ W) = p := by rw [Subgroup.orderOf_coe]; exact hz
  let U := (zpowers (z : F ⧸ W)).comap (QuotientGroup.mk' W)
  have hWU : W ≤ U := fun w hw => by
    change (w : F ⧸ W) ∈ zpowers (z : F ⧸ W)
    rw [(QuotientGroup.eq_one_iff w).2 hw]; exact one_mem _
  have hstar : star p U ≤ W := by
    refine star_le (commutator_le.2 fun u hu x _ => ?_) fun u hu => ?_
    · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (show (u : F ⧸ W) ∈ zpowers (z : F ⧸ W) from hu)
      rw [← QuotientGroup.eq_one_iff]
      change ⁅(u : F ⧸ W), (x : F ⧸ W)⁆ = 1
      rw [commutatorElement_eq_one_iff_mul_comm, ← hk]
      exact (mem_center_iff.1 ((center (F ⧸ W)).zpow_mem z.2 k) _).symm
    · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (show (u : F ⧸ W) ∈ zpowers (z : F ⧸ W) from hu)
      rw [← QuotientGroup.eq_one_iff]
      rw [QuotientGroup.mk_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hz',
        pow_orderOf_eq_one, one_zpow]
  have hrel : W.relIndex U = p := by
    conv_lhs => rw [← QuotientGroup.ker_mk' W]
    rw [relIndex_ker, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective W),
      Nat.card_zpowers, hz']
  refine ⟨U, normal_of_comm_le le_rfl ((comm_le_star p U).trans (hstar.trans hWU)), hWU, ?_, hrel,
    hstar⟩
  have := relIndex_mul_index hWU
  rw [hrel, h, pow_succ'] at this
  exact Nat.eq_of_mul_eq_mul_left hp.pos this

/-- The lower `p`-central series, starting at `0`. -/
def lps (F : Type*) [Group F] (p : ℕ) : ℕ → Subgroup F
  | 0 => ⊤
  | j + 1 => star p (lps F p j)

instance lps_normal (j : ℕ) : (lps F p j).Normal := by
  induction j with
  | zero => exact (inferInstance : (⊤ : Subgroup F).Normal)
  | succ j ih => exact star_normal p _

theorem lps_le (hp : p.Prime) (N : ℕ) : ∀ (W : Subgroup F) [W.Normal], W.index = p ^ N →
    lps F p N ≤ W := by
  induction N with
  | zero => intro W _ h; simp only [pow_zero, index_eq_one] at h; simp [h]
  | succ N ih =>
    intro W _ h
    obtain ⟨U, hU, _, hi, _, hs⟩ := exists_upper hp h
    exact (star_mono (ih U hi)).trans hs

theorem comm_pow_mem {T : Subgroup F} [T.Normal] {v x : F} (hc : ⁅v, x⁆ ∈ T) (hv : v ^ p ∈ T) :
    ⁅v, x⁆ ^ p ∈ ⁅T, (⊤ : Subgroup F)⁆ := by
  let N := ⁅T, (⊤ : Subgroup F)⁆
  have cen : ∀ t ∈ T, ∀ y : F, Commute (t : F ⧸ N) (y : F ⧸ N) := fun t ht y => by
    rw [← commutatorElement_eq_one_iff_commute]
    exact (QuotientGroup.eq_one_iff _).2 (comm_mem ht y)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  set c : F ⧸ N := ((⁅v, x⁆ : F) : F ⧸ N) with hcdef
  have e1 : c * ((x : F ⧸ N) * v * (x : F ⧸ N)⁻¹) = v := by
    simp only [hcdef, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
    congr 1; simp [commutatorElement_def, mul_assoc]
  have c1 : Commute c ((x : F ⧸ N) * v * (x : F ⧸ N)⁻¹) := cen _ hc (x * v * x⁻¹)
  have e2 := congrArg (· ^ p) e1
  simp only [c1.mul_pow, conj_pow] at e2
  have c2 : (x : F ⧸ N) * (v : F ⧸ N) ^ p * (x : F ⧸ N)⁻¹ = (v : F ⧸ N) ^ p := by
    have := (cen _ hv x).eq
    rw [QuotientGroup.mk_pow] at this
    rw [← this, mul_inv_cancel_right]
  rw [c2] at e2
  simpa using e2

variable {d : ℕ} {x : Fin d → F}

/-- Generators of the lower `p`-central series modulo the next term. -/
theorem lps_gen (hx : closure (Set.range x) = ⊤) (j : ℕ) :
    lps F p j ≤ closure (Set.range fun i => x i ^ p ^ j) ⊔
      closure {c | ∃ v y, ⁅v, y⁆ = c ∧ v ^ p ∈ lps F p j ∧ ⁅v, y⁆ ∈ lps F p j} ⊔
        lps F p (j + 1) := by
  induction j with
  | zero => simp [hx, lps]
  | succ j ih =>
    set M := closure (Set.range fun i => x i ^ p ^ (j + 1)) ⊔
      closure {c | ∃ v y, ⁅v, y⁆ = c ∧ v ^ p ∈ lps F p (j+1) ∧ ⁅v, y⁆ ∈ lps F p (j+1)} ⊔
        lps F p (j + 1 + 1) with hM
    have h1 : ⁅lps F p j, (⊤ : Subgroup F)⁆ ≤ M := by
      rw [commutator_le]
      intro v hv y _
      exact mem_sup_left (mem_sup_right (subset_closure
        ⟨v, y, rfl, pow_mem_star hv, comm_mem_star hv y⟩))
    have hxj : ∀ i j, x i ^ p ^ j ∈ lps F p j := by
      intro i j
      induction j with
      | zero => exact mem_top _
      | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_star ih
    refine star_le h1 fun t ht => ?_
    suffices lps F p j ≤ powInto p (lps F p j) M h1 from (this ht).2
    refine ih.trans (sup_le (sup_le ?_ ?_) ?_)
    · rw [closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨hxj i j, mem_sup_left (mem_sup_left (subset_closure ⟨i, ?_⟩))⟩
      simp only [pow_succ, pow_mul]
    · rw [closure_le]
      rintro _ ⟨v, y, rfl, h2, h3⟩
      exact ⟨h3, h1 (comm_pow_mem h3 h2)⟩
    · intro s hs
      exact ⟨star_le_self p _ hs, mem_sup_right (pow_mem_star hs)⟩

/-- One step of the descent, in the case where a power of a generator survives modulo `W`. -/
theorem step_power (hp : p.Prime) (hx : closure (Set.range x) = ⊤) {W : Subgroup F} [W.Normal]
    {q : ℕ} {i : Fin d} (hc : ∀ y, ⁅x i ^ q, y⁆ ∈ W) (hpw : (x i ^ q) ^ p ∈ W)
    (hu : x i ^ q ∉ W) :
    ∃ T : Subgroup F, T.Normal ∧ W ≤ T ∧ W.relIndex T = p ∧
      (star p W).relIndex (star p T) ≠ 0 ∧ (star p W).relIndex (star p T) ≤ p ^ d := by
  set u := x i ^ q with hudef
  have : Fact p.Prime := ⟨hp⟩
  let T := W ⊔ zpowers u
  have hWT : W ≤ T := le_sup_left
  have hT : ∀ t ∈ T, ∃ w ∈ W, ∃ k : ℤ, w * u ^ k = t := by
    intro t ht
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup_of_normal_left.1 ht
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hz
    exact ⟨w, hw, k, rfl⟩
  have huc : ∀ (k : ℤ) (y : F), Commute ((u ^ k : F) : F ⧸ W) (y : F ⧸ W) := fun k y => by
    rw [QuotientGroup.mk_zpow]
    refine Commute.zpow_left ?_ k
    rw [← commutatorElement_eq_one_iff_commute]
    exact (QuotientGroup.eq_one_iff _).2 (hc y)
  have hstar : star p T ≤ W := by
    refine star_le (commutator_le.2 fun t ht y _ => ?_) fun t ht => ?_
    · obtain ⟨w, hw, k, rfl⟩ := hT t ht
      rw [← QuotientGroup.eq_one_iff]
      change ⁅((w * u ^ k : F) : F ⧸ W), (y : F ⧸ W)⁆ = 1
      rw [commutatorElement_eq_one_iff_commute, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff w).2 hw, one_mul]
      exact huc k y
    · obtain ⟨w, hw, k, rfl⟩ := hT t ht
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff w).2 hw, one_mul, ← QuotientGroup.mk_pow,
        QuotientGroup.eq_one_iff, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact W.zpow_mem hpw k
  have hTn : T.Normal := normal_of_comm_le le_rfl ((comm_le_star p T).trans (hstar.trans hWT))
  have hrel : W.relIndex T = p := by
    conv_lhs => rw [← QuotientGroup.ker_mk' W]
    have : T.map (QuotientGroup.mk' W) = zpowers (u : F ⧸ W) := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, (map_eq_bot_iff W).2 (by simp), bot_sup_eq]; rfl
    rw [relIndex_ker, this, Nat.card_zpowers]
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hpw
    · exact fun h => hu ((QuotientGroup.eq_one_iff _).1 h)
  -- work modulo `star p W`
  let Z := star p W
  have hWc : ∀ w ∈ W, ∀ y : F, Commute (w : F ⧸ Z) (y : F ⧸ Z) := fun w hw y => by
    rw [← commutatorElement_eq_one_iff_commute]
    exact (QuotientGroup.eq_one_iff _).2 (comm_mem_star hw y)
  have hTT : ∀ s ∈ T, ∀ t ∈ T, Commute (s : F ⧸ Z) (t : F ⧸ Z) := by
    intro s hs t ht
    obtain ⟨w, hw, k, rfl⟩ := hT s hs
    obtain ⟨w', hw', l, rfl⟩ := hT t ht
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]
    have h1 : Commute (w : F ⧸ Z) ((w' : F ⧸ Z) * (u : F ⧸ Z) ^ l) := hWc w hw (w' * u ^ l)
    have h2 : Commute (w' : F ⧸ Z) ((u : F ⧸ Z) ^ k) := hWc w' hw' (u ^ k)
    refine Commute.mul_left h1 (Commute.mul_right h2.symm ?_)
    exact ((Commute.refl (u : F ⧸ Z)).zpow_left k).zpow_right l
  have hcen : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z :=
    (commutator_mono ((comm_le_star p T).trans hstar) le_rfl).trans (comm_le_star p W)
  let pw : T →* center (F ⧸ Z) :=
    { toFun := fun t => ⟨(((t : F) ^ p : F) : F ⧸ Z), by
        rw [mem_center_iff]
        intro g
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
        exact (hWc _ (hstar (pow_mem_star t.2)) g).eq.symm⟩
      map_one' := by ext; simp
      map_mul' := fun s t => by
        ext
        simp only [Subgroup.coe_mul, QuotientGroup.mk_pow, QuotientGroup.mk_mul]
        exact (hTT s s.2 t t.2).mul_pow p }
  let γ : Fin d → T →* center (F ⧸ Z) := fun k => if k = i then pw else comL T Z hcen (x k)
  obtain ⟨R, hRf, hRc, hR⟩ := exists_small (C := center (F ⧸ Z)) (W.subgroupOf T)
    (by change W.relIndex T ≠ 0; rw [hrel]; exact hp.ne_zero) γ (by
      intro k w hw
      rw [MonoidHom.mem_ker]
      ext
      by_cases hk : k = i
      · simp only [γ, hk, ite_true]
        exact (QuotientGroup.eq_one_iff _).2 (pow_mem_star (T := W) (t := (w : F)) hw)
      · simp only [γ, hk, ite_false]
        exact (QuotientGroup.eq_one_iff _).2 (comm_mem_star (T := W) (t := (w : F)) hw (x k)))
  have hpull : star p T ≤ pull Z R := by
    refine star_le (comm_le_pull hcen hx fun t k => ?_) fun t ht => ?_
    · by_cases hk : k = i
      · subst hk
        convert R.one_mem
        ext
        change ⁅((t : F) : F ⧸ Z), (x k : F ⧸ Z)⁆ = 1
        obtain ⟨w, hw, l, hl⟩ := hT t t.2
        rw [commutatorElement_eq_one_iff_commute, ← hl]
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, hudef, QuotientGroup.mk_pow]
        refine Commute.mul_left (hWc w hw _) ?_
        exact ((Commute.refl (x k : F ⧸ Z)).pow_left q).zpow_left l
      · have := hR k t
        simpa only [γ, hk, ite_false] using this
    · have := hR i ⟨t, ht⟩
      simp only [γ, ite_true] at this
      exact mem_pull.2 ⟨_, this, rfl⟩
  have := relIndex_le_of_map (Z := Z) (R := R) (fun y hy => mem_pull.1 (hpull hy))
  refine ⟨T, hTn, hWT, hrel, this.1, this.2.trans (hRc.trans (le_of_eq ?_))⟩
  change (W.relIndex T) ^ d = _
  rw [hrel]

/-- One step of the descent. -/
theorem rank_step (hp : p.Prime) (hx : closure (Set.range x) = ⊤) {W : Subgroup F} [W.Normal]
    {N : ℕ} (hW : W.index = p ^ (N + 1)) :
    ∃ T : Subgroup F, T.Normal ∧ W ≤ T ∧ W.relIndex T ≠ 1 ∧
      (star p W).relIndex (star p T) ≠ 0 ∧
      (star p W).relIndex (star p T) ≤ W.relIndex T ^ d := by
  classical
  have hex : ∃ j, lps F p (j + 1) ≤ W := ⟨N, lps_le hp _ W hW⟩
  let j := Nat.find hex
  have hj1 : lps F p (j + 1) ≤ W := Nat.find_spec hex
  have hj0 : ¬ lps F p j ≤ W := by
    rcases hj : j with _ | k
    · intro h
      have : W = ⊤ := top_le_iff.1 h
      rw [this, index_top] at hW
      exact absurd hW (Nat.one_lt_pow (by omega) hp.one_lt).ne
    · exact Nat.find_min hex (show k < j by omega)
  have hxj : ∀ i j, x i ^ p ^ j ∈ lps F p j := by
    intro i j
    induction j with
    | zero => exact mem_top _
    | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_star ih
  by_cases hcase : ∃ i, x i ^ p ^ j ∉ W
  · obtain ⟨i, hi⟩ := hcase
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := step_power hp hx (W := W) (q := p ^ j) (i := i)
      (fun y => hj1 (comm_mem_star (hxj i j) y)) (hj1 (pow_mem_star (hxj i j))) hi
    exact ⟨T, h1, h2, by rw [h3]; exact hp.ne_one, h4, by rwa [h3]⟩
  · push Not at hcase
    let T := lps F p j ⊔ W
    have hTn : T.Normal := sup_normal _ _
    have hWT : W ≤ T := le_sup_right
    have hidx : W.relIndex T ≠ 0 := by
      intro h
      have := relIndex_mul_index hWT
      rw [h, zero_mul, hW] at this
      exact pow_ne_zero _ hp.ne_zero this.symm
    have hcomm : ⁅T, (⊤ : Subgroup F)⁆ ≤ W := by
      rw [commutator_le]
      intro t ht y _
      obtain ⟨a, ha, w, hw, rfl⟩ := mem_sup_of_normal_left.1 ht
      rw [← QuotientGroup.eq_one_iff]
      change ⁅((a * w : F) : F ⧸ W), (y : F ⧸ W)⁆ = 1
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).2 hw, mul_one]
      exact (QuotientGroup.eq_one_iff _).2 (hj1 (comm_mem_star ha y))
    have hM : ⁅T, (⊤ : Subgroup F)⁆ ≤ ⁅T, (⊤ : Subgroup F)⁆ ⊔ star p W := le_sup_left
    have hstar : star p T ≤ ⁅T, (⊤ : Subgroup F)⁆ ⊔ star p W := by
      refine star_le hM fun t ht => ?_
      suffices T ≤ powInto p T _ hM from (this ht).2
      have hWp : W ≤ powInto p T _ hM := fun w hw => ⟨hWT hw, mem_sup_right (pow_mem_star hw)⟩
      refine sup_le ((lps_gen hx j).trans (sup_le (sup_le ?_ ?_) (hj1.trans hWp))) hWp
      · rw [closure_le]
        rintro _ ⟨i, rfl⟩
        exact hWp (hcase i)
      · rw [closure_le]
        rintro _ ⟨v, y, rfl, h2, h3⟩
        exact ⟨mem_sup_left h3, hM (comm_pow_mem (mem_sup_left h3) (mem_sup_left h2))⟩
    have hcount := comm_count hx hcomm (comm_le_star p W) hidx
    have hle : (star p W).relIndex (star p T) ≤
        (star p W).relIndex (⁅T, (⊤ : Subgroup F)⁆ ⊔ star p W) :=
      relIndex_le_of_le_right hstar hcount.1
    refine ⟨T, hTn, hWT, ?_, ?_, hle.trans hcount.2⟩
    · rw [Ne, relIndex_eq_one]
      exact fun h => hj0 (le_sup_left.trans h)
    · exact fun h => hcount.1 (relIndex_eq_zero_of_le_right hstar h)

theorem rank_top (hp : p.Prime) (hx : closure (Set.range x) = ⊤) :
    (star p (⊤ : Subgroup F)).relIndex ⊤ ≠ 0 ∧ (star p (⊤ : Subgroup F)).relIndex ⊤ ≤ p ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  let Z := star p (⊤ : Subgroup F)
  have hc : ∀ a b : F ⧸ Z, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← commutatorElement_eq_one_iff_mul_comm]
    exact (QuotientGroup.eq_one_iff _).2 (comm_mem_star (mem_top a) b)
  have hpw : ∀ a : F ⧸ Z, a ^ p = 1 := by
    intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff _).2 (pow_mem_star (mem_top a))
  have hcen : ∀ a : F ⧸ Z, a ∈ center (F ⧸ Z) := fun a => mem_center_iff.2 fun b => hc b a
  let γ : Fin d → Multiplicative ℤ →* center (F ⧸ Z) := fun k =>
    zpowersHom _ ⟨(x k : F ⧸ Z), hcen _⟩
  have hi : (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (p : ℤ))).index = p := by
    simp
  obtain ⟨R, hRf, hRc, hR⟩ := exists_small (C := center (F ⧸ Z))
    (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (p : ℤ))) (by rw [hi]; exact hp.ne_zero) γ (by
      intro k a ha
      obtain ⟨m, hm⟩ := ha
      rw [MonoidHom.mem_ker]
      ext
      have : a = Multiplicative.ofAdd (m * (p : ℤ)) := by
        apply Multiplicative.toAdd.injective
        rw [← hm]; simp [mul_comm]
      rw [this]
      simp only [γ, zpowersHom_apply, toAdd_ofAdd]
      rw [mul_comm, zpow_mul, zpow_natCast]
      simp [hpw])
  have hle : (⊤ : Subgroup F) ≤ pull Z R := by
    refine hx.symm.le.trans ((closure_le _).2 ?_)
    rintro _ ⟨k, rfl⟩
    have := hR k (Multiplicative.ofAdd 1)
    refine mem_pull.2 ⟨_, this, ?_⟩
    simp [γ]
  have := relIndex_le_of_map (Z := Z) (R := R) (fun y hy => mem_pull.1 (hle hy))
  exact ⟨this.1, this.2.trans (hRc.trans (by rw [hi]))⟩

/-- **The rank bound.** -/
theorem rank_bound (hp : p.Prime) (hd : 1 ≤ d) (hx : closure (Set.range x) = ⊤) (N : ℕ) :
    ∀ (W : Subgroup F) [W.Normal], W.index = p ^ N →
      (star p W).relIndex W ≠ 0 ∧ (star p W).relIndex W ≤ p ^ (d + (d - 1) * N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W _ hW
    rcases N with _ | N
    · simp only [pow_zero, index_eq_one] at hW
      subst hW
      simp only [mul_zero, add_zero]
      exact rank_top hp hx
    · obtain ⟨T, hTn, hWT, h1, h2, h3⟩ := rank_step hp hx hW
      have hmul := relIndex_mul_index hWT
      obtain ⟨a, ha, hWa⟩ := (Nat.dvd_prime_pow hp).1 (hW ▸ Dvd.intro _ hmul)
      obtain ⟨b, hb, hTb⟩ := (Nat.dvd_prime_pow hp).1 (hW ▸ Dvd.intro_left _ hmul)
      have ha0 : a ≠ 0 := by rintro rfl; exact h1 (by simpa using hWa)
      have hab : a + b = N + 1 := by
        rw [hWa, hTb, hW, ← pow_add] at hmul
        exact Nat.pow_right_injective hp.two_le hmul
      obtain ⟨i1, i2⟩ := ih b (by omega) T hTb
      have e1 := relIndex_mul_relIndex _ _ _ (star_le_self p W) hWT
      have e2 := relIndex_mul_relIndex _ _ _ (star_mono hWT) (star_le_self p T)
      have e3 : (star p W).relIndex W * p ^ a ≤ p ^ (d + (d - 1) * (N + 1)) * p ^ a := by
        rw [← hWa, e1, ← e2]
        refine (Nat.mul_le_mul h3 i2).trans (le_of_eq ?_)
        rw [hWa, ← pow_mul, ← pow_add, ← pow_add, ← hab]
        congr 1
        obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      refine ⟨fun h => ?_, Nat.le_of_mul_le_mul_right e3 (pow_pos hp.pos a)⟩
      rw [h, zero_mul, ← e2] at e1
      exact mul_ne_zero h2 i1 e1.symm

end Mann
