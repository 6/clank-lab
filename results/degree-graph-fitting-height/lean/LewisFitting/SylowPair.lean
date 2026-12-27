import LewisFitting.Weights

/- Lift the scalar prime through the Fitting subgroup. -/
namespace Lewis
variable {K : Type} [Group K] [Finite K] {y z : ℕ}

theorem preimageCard (Z : Subgroup (up K)) :
    Nat.card (Z.comap (proj K)) = Nat.card Z * Nat.card (fit K) := by
  have e := (Z.comap (proj K)).index_mul_card
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective (fit K))] at e
  have p : 0 < Z.index := Nat.pos_of_dvd_of_pos Z.index_dvd_card Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left p
  rw [e,← mul_assoc,Z.index_mul_card]
  exact (fit K).index_mul_card.symm

theorem primeSylow {N : Subgroup K} (p : z.Prime) (e : Nat.card N = z * Nat.card (fit K))
    (no : ¬ z ∣ Nat.card (fit K)) (P : Sylow z N) :
    Nat.card ((P : Subgroup N).map N.subtype) = z := by
  let : Fact z.Prime := ⟨p⟩
  rw [Subgroup.card_map_of_injective N.subtype_injective]
  have d := P.dvd_card_of_dvd_card (show z ∣ Nat.card N by rw [e]; exact dvd_mul_right _ _)
  obtain ⟨n,h⟩ := IsPGroup.iff_card.mp P.isPGroup'
  rw [h] at d ⊢
  cases n with
  | zero => exact (p.not_dvd_one d).elim
  | succ n =>
    have k := (P : Subgroup N).card_subgroup_dvd_card
    rw [e,h,pow_succ'] at k
    have j := Nat.dvd_of_mul_dvd_mul_left p.pos k
    cases n with
    | zero => simp
    | succ n => exact (no (dvd_trans (dvd_pow_self z (Nat.succ_ne_zero _)) j)).elim

theorem frattiniLift (p : z.Prime) (b : y.Prime) {N : Subgroup K} [N.Normal]
    (yp : ¬ y ∣ Nat.card N) (P : Sylow z N) :
    ∃ Y : Sylow y K, (Y : Subgroup K) ≤
      Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set K) := by
  let : Fact z.Prime := ⟨p⟩
  let : Fact y.Prime := ⟨b⟩
  let C := Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set K)
  have top : N ⊔ C = ⊤ := (sup_comm _ _).trans P.normalizer_sup_eq_top
  have k := cardSup N C
  rw [top,Subgroup.card_top,← C.index_mul_card,mul_comm (Nat.card C)] at k
  have nd : ¬ y ∣ C.index := fun h => yp (dvd_trans h (Nat.dvd_of_mul_dvd_mul_right Nat.card_pos k))
  obtain ⟨Y,e⟩ := liftSylow (Classical.arbitrary (Sylow y C)) nd
  exact ⟨Y,by rw [e]; exact Subgroup.map_subtype_le _⟩

theorem natGenerator (S : Subgroup K) [IsCyclic S] :
    ∃ h : K, S = Subgroup.zpowers h ∧ ∀ x ∈ S, ∃ n : ℕ, h^n = x := by
  obtain ⟨h,gen⟩ := IsCyclic.exists_monoid_generator (α := S)
  have all (x : K) (hx : x ∈ S) : ∃ n : ℕ, h.val ^ n = x := by
    obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (gen ⟨x,hx⟩)
    exact ⟨n,congrArg Subtype.val hn⟩
  refine ⟨h.val,le_antisymm ?_ (Subgroup.zpowers_le.mpr h.property),all⟩
  intro x hx
  obtain ⟨n,rfl⟩ := all x hx
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

structure Upper (K : Type) [Group K] (y z : ℕ) where
  Z : Subgroup (up K)
  normal : Z.Normal
  card : Nat.card Z = z
  moves : ∀ Y : Sylow y K, ∀ a ∈ Z, a ≠ 1 → ∃ k ∈ Y, a * proj K k ≠ proj K k * a
  faithful : ∀ Y : Sylow y (up K), ∀ k ∈ Y, k ≠ 1 → ∃ a ∈ Z, a * k ≠ k * a

variable (d : Upper K y z)
instance : d.Z.Normal := d.normal

/-- The pair for a chosen Sylow subgroup of the preimage of `Z`. -/
theorem Upper.pairAt (p : z.Prime) (b : y.Prime) (ne : z ≠ y)
    (out : ¬ z ∣ Nat.card (fit K)) (yo : ¬ y ∣ Nat.card (fit K)) (P : Sylow z (d.Z.comap (proj K))) :
    ∃ a : YQ K y z, a.Q = (P : Subgroup (d.Z.comap (proj K))).map (d.Z.comap (proj K)).subtype ∧
      a.Q ≤ d.Z.comap (proj K) ∧ proj K a.q ≠ 1 := by
  let N := d.Z.comap (proj K)
  have card : Nat.card N = z * Nat.card (fit K) := by rw [preimageCard,d.card]
  have no : ¬ y ∣ Nat.card N := by
    rw [card,b.dvd_mul,Nat.prime_dvd_prime_iff_eq b p]
    exact fun h => ne (h.resolve_right yo).symm
  let Q := (P : Subgroup N).map N.subtype
  have sub : Q ≤ N := Subgroup.map_subtype_le _
  have hz := primeSylow p card out P
  let : Fact z.Prime := ⟨p⟩
  let : IsCyclic Q := isCyclic_of_prime_card hz
  obtain ⟨Y,norm⟩ := frattiniLift p b no P
  obtain ⟨q,hq,gq⟩ := natGenerator Q
  have qq : q ∈ Q := by rw [hq]; exact Subgroup.mem_zpowers _
  have nq : proj K q ≠ 1 := by
    intro eq
    have k : Q ≤ (proj K).ker := by rw [hq]; exact Subgroup.zpowers_le.mpr eq
    have h : Q ≤ fit K := by simpa [proj] using k
    exact out (hz ▸ Subgroup.card_dvd_of_le h)
  obtain ⟨h,hh,hne⟩ := d.moves Y _ (sub qq) nq
  obtain ⟨i,hi⟩ := gq _ ((Subgroup.mem_normalizer_iff''.mp (norm hh) q).mp qq)
  have nc : q*h ≠ h*q := by
    intro eq
    exact hne (by rw [← map_mul,← map_mul,eq])
  exact ⟨⟨Y,h,Q,q,hh,hz,hq,i,by rw [hi,← mul_assoc, mul_inv_cancel_left],nc⟩,rfl,sub,nq⟩

theorem Upper.pair (p : z.Prime) (b : y.Prime) (ne : z ≠ y)
    (out : ¬ z ∣ Nat.card (fit K)) (yo : ¬ y ∣ Nat.card (fit K)) :
    ∃ a : YQ K y z, a.Q ≤ d.Z.comap (proj K) ∧ proj K a.q ≠ 1 := by
  obtain ⟨a,_,h⟩ := d.pairAt p b ne out yo (Classical.arbitrary _)
  exact ⟨a,h⟩

end Lewis
