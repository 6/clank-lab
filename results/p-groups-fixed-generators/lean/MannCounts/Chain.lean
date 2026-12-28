import MannCounts.Growth
import MannCounts.Upper
import MannCounts.Subspace

/-! # The lower bound: descending chains that are determined by their last term -/

namespace Mann

open Subgroup
open scoped commutatorElement

section general
variable {F : Type*} [Group F]

theorem absorb {X E C : Subgroup F} (h : C ≤ X) : X ⊔ (E ⊔ C) = X ⊔ E := by
  rw [sup_comm E, ← sup_assoc, sup_eq_left.2 h]

/-- `{t | [t, F] ≤ M}` is a subgroup. -/
theorem comm_sup_le {A B M : Subgroup F} [M.Normal] (hA : ⁅A, (⊤ : Subgroup F)⁆ ≤ M)
    (hB : ⁅B, (⊤ : Subgroup F)⁆ ≤ M) : ⁅A ⊔ B, (⊤ : Subgroup F)⁆ ≤ M := by
  have key : ∀ T : Subgroup F, ⁅T, (⊤ : Subgroup F)⁆ ≤ M ↔
      T ≤ (center (F ⧸ M)).comap (QuotientGroup.mk' M) := by
    intro T
    rw [commutator_le]
    constructor
    · intro h t ht
      refine mem_center_iff.2 fun g => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      have : ⁅(t : F ⧸ M), (g : F ⧸ M)⁆ = 1 := (QuotientGroup.eq_one_iff _).2 (h t ht g trivial)
      exact (commutatorElement_eq_one_iff_mul_comm.1 this).symm
    · intro h t ht g _
      refine (QuotientGroup.eq_one_iff _).1 ?_
      change ⁅(t : F ⧸ M), (g : F ⧸ M)⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (h ht) (g : F ⧸ M)).symm
  rw [key] at *
  exact sup_le hA hB

/-- Counting the supplements of `E` of index `p^s` between `C` and `W`. -/
theorem step_count {p : ℕ} (hp : p.Prime) {C W E : Subgroup F} [C.Normal] (hC : star p W ≤ C)
    (hEW : E ≤ W) (hCE : C ≤ E) {r s : ℕ} (hr : C.relIndex W = p ^ r)
    (hs : p ^ s ≤ C.relIndex E) (hfin : Finite {X : Subgroup F // C ≤ X ∧ X ≤ W ∧
      X.relIndex W = p ^ s ∧ X ⊔ E = W}) :
    p ^ (s * (r - s)) ≤ Nat.card {X : Subgroup F // C ≤ X ∧ X ≤ W ∧ X.relIndex W = p ^ s ∧
      X ⊔ E = W} := by
  let N := C.subgroupOf W
  have hcomm : ∀ a b : W ⧸ N, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← commutatorElement_eq_one_iff_mul_comm]
    exact (QuotientGroup.eq_one_iff ⁅a, b⁆).2 (hC (comm_mem_star (T := W) (t := (a : F)) a.2 b))
  let _ : CommGroup (W ⧸ N) :=
    { (inferInstance : Group (W ⧸ N)) with mul_comm := hcomm }
  have hcard : Nat.card (W ⧸ N) = p ^ r := hr
  have : Finite (W ⧸ N) := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ hp.ne_zero))
  have hpow : ∀ a : W ⧸ N, a ^ p = 1 := by
    intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff (a ^ p)).2 (hC (pow_mem_star (T := W) (t := (a : F)) a.2))
  let π : W →* W ⧸ N := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let Ē := (E.subgroupOf W).map π
  have hE : C.relIndex E = Nat.card Ē := by
    have h1 : π.ker.relIndex (E.subgroupOf W) = Nat.card Ē := relIndex_ker _ _
    rw [QuotientGroup.ker_mk'] at h1
    rw [← h1]
    exact (relIndex_subgroupOf hEW).symm
  have hcount := card_supplements_group hp hpow hcard Ē (hs.trans hE.le)
  refine hcount.trans (Nat.card_le_card_of_injective
    (fun X => ⟨(X.1.comap π).map W.subtype, ?_, map_subtype_le _, ?_, ?_⟩) ?_)
  · intro c hc
    have hcW : c ∈ W := hEW (hCE hc)
    refine ⟨⟨c, hcW⟩, ?_, rfl⟩
    change π ⟨c, hcW⟩ ∈ X.1
    have : π ⟨c, hcW⟩ = 1 := (QuotientGroup.eq_one_iff (⟨c, hcW⟩ : W)).2 hc
    rw [this]; exact one_mem _
  · have e : ((X.1.comap π).map W.subtype).subgroupOf W = X.1.comap π :=
      comap_map_eq_self_of_injective W.subtype_injective _
    change (((X.1.comap π).map W.subtype).subgroupOf W).index = p ^ s
    rw [e, index_comap_of_surjective _ hπ, X.2.1]
  · refine le_antisymm (sup_le (map_subtype_le _) hEW) fun w hw => ?_
    have h1 : π ⟨w, hw⟩ ∈ X.1 ⊔ Ē := by rw [X.2.2]; trivial
    obtain ⟨a, ha, b, ⟨e, he, rfl⟩, hab⟩ := mem_sup_of_normal_left.1 h1
    have h2 : (⟨w, hw⟩ : W) * e⁻¹ ∈ X.1.comap π := by
      change π (⟨w, hw⟩ * e⁻¹) ∈ X.1
      rw [map_mul, ← hab, map_inv, mul_inv_cancel_right]; exact ha
    have h3 : w = ((⟨w, hw⟩ : W) * e⁻¹ : W) * (e : F) := by simp
    rw [h3]
    exact mul_mem (mem_sup_left ⟨_, h2, rfl⟩) (mem_sup_right he)
  · intro X Y h
    have h1 := map_injective W.subtype_injective (congrArg Subtype.val h)
    exact Subtype.ext (comap_injective hπ h1)

end general

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

theorem D_anti : Antitone (D p d) := dimS_anti (spansF (ZMod p) d)

theorem D_comm (n : ℕ) : ⁅D p d n, (⊤ : Subgroup (FreeGroup (Fin d)))⁆ ≤ D p d (n + 1) :=
  dimS_commutator _ n

/-- `[W,F] D_{j}`. -/
noncomputable def circ (j : ℕ) (W : Subgroup (FreeGroup (Fin d))) :
    Subgroup (FreeGroup (Fin d)) := ⁅W, (⊤ : Subgroup (FreeGroup (Fin d)))⁆ ⊔ D p d j

instance (j : ℕ) (W : Subgroup (FreeGroup (Fin d))) [W.Normal] : (circ p d j W).Normal :=
  sup_normal _ _

variable {p d}

theorem index_of_D_le {j : ℕ} {W : Subgroup (FreeGroup (Fin d))} (h : D p d j ≤ W) :
    ∃ N, W.index = p ^ N := by
  have := index_dvd_of_le h
  rw [S_spec] at this
  obtain ⟨N, _, hN⟩ := (Nat.dvd_prime_pow Fact.out).1 this
  exact ⟨N, hN⟩

theorem relIndex_pow {U W : Subgroup (FreeGroup (Fin d))} {M N : ℕ} (h : U ≤ W)
    (hU : U.index = p ^ M) (hW : W.index = p ^ N) : N ≤ M ∧ U.relIndex W = p ^ (M - N) := by
  have hp : p.Prime := Fact.out
  have h1 := relIndex_mul_index h
  have h2 := index_dvd_of_le h
  rw [hU, hW] at h2
  have h3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2
  refine ⟨h3, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos N) ?_⟩
  rw [← pow_add, Nat.sub_add_cancel h3, ← hU, ← hW, h1]

/-- **Lower rank bound.** `log|F:[W,F]D_{n+i+1}| ≥ d log|F:W| + S_{n+i+1} - d S_{n+i}`. -/
theorem rank_lower {n i : ℕ} {W : Subgroup (FreeGroup (Fin d))} [W.Normal] (h1 : D p d (n + i) ≤ W)
    (h2 : W ≤ D p d n) {M N : ℕ} (hN : W.index = p ^ N)
    (hM : (circ p d (n + i + 1) W).index = p ^ M) :
    S p d (n + i + 1) + d * N ≤ M + d * S p d (n + i) := by
  have hp : p.Prime := Fact.out
  let U : ℕ → Subgroup (FreeGroup (Fin d)) := fun j => W ⊓ D p d (n + j)
  let Z : ℕ → Subgroup (FreeGroup (Fin d)) := fun j => circ p d (n + i + 1) (U j)
  have hUn : ∀ j, (U j).Normal := fun j => (inferInstance : (W ⊓ D p d (n + j)).Normal)
  have hUi : ∀ j ≤ i, D p d (n + i) ≤ U j := fun j hj => le_inf h1 (D_anti p d (by omega))
  have hZi : ∀ j, D p d (n + i + 1) ≤ Z j := fun j => le_sup_right
  have hstep : ∀ j, ⁅U j, (⊤ : Subgroup (FreeGroup (Fin d)))⁆ ≤ U (j + 1) := fun j =>
    le_inf ((commutator_mono inf_le_left le_rfl).trans (comm_le_self W))
      ((commutator_mono inf_le_right le_rfl).trans (D_comm p d _))
  have hUa : ∀ j, U (j + 1) ≤ U j := fun j => inf_le_inf_left _ (D_anti p d (by omega))
  have key : ∀ j ≤ i, ∀ u z, (U j).index = p ^ u → (Z j).index = p ^ z → z + d * N ≤ M + d * u := by
    intro j
    induction j with
    | zero =>
      intro _ u z hu hz
      have e : U 0 = W := inf_eq_left.2 (by simpa using h2)
      have e' : Z 0 = circ p d (n + i + 1) W := by rw [← e]
      rw [e, hN] at hu
      rw [e', hM] at hz
      rw [Nat.pow_right_injective hp.two_le hu, Nat.pow_right_injective hp.two_le hz]
    | succ j ih =>
      intro hj u z hu hz
      obtain ⟨u', hu'⟩ := index_of_D_le (hUi j (by omega))
      obtain ⟨z', hz'⟩ := index_of_D_le (hZi j)
      have h3 := ih (by omega) u' z' hu' hz'
      obtain ⟨a1, a2⟩ := relIndex_pow (hUa j) hu hu'
      have hZa : Z (j + 1) ≤ Z j := sup_le_sup_right (commutator_mono (hUa j) le_rfl) _
      obtain ⟨b1, b2⟩ := relIndex_pow hZa hz hz'
      have hcc := (comm_count (closure_of d) (Z := Z (j + 1)) (hstep j) le_sup_left
        (by rw [a2]; exact pow_ne_zero _ hp.ne_zero)).2
      have e : ⁅U j, (⊤ : Subgroup (FreeGroup (Fin d)))⁆ ⊔ Z (j + 1) = Z j := by
        refine le_antisymm (sup_le le_sup_left hZa) (sup_le le_sup_left ?_)
        exact (hZi (j + 1)).trans le_sup_right
      rw [e, a2, b2, ← pow_mul] at hcc
      have h4 := (Nat.pow_le_pow_iff_right hp.one_lt).1 hcc
      have h5 : d * u = d * (u - u') + d * u' := by rw [← mul_add, Nat.sub_add_cancel a1]
      rw [mul_comm] at h4
      omega
  have eU : U i = D p d (n + i) := inf_eq_right.2 h1
  have eZ : Z i = D p d (n + i + 1) := by
    change ⁅U i, _⁆ ⊔ _ = _
    rw [eU]; exact sup_eq_right.2 (D_comm p d _)
  exact key i le_rfl _ _ (by rw [eU]; exact S_spec p d _) (by rw [eZ]; exact S_spec p d _)

theorem star_le_circ {n j : ℕ} {W : Subgroup (FreeGroup (Fin d))} (h2 : W ≤ D p d n)
    (hj : j ≤ p * n) : star p W ≤ circ p d j W :=
  star_le le_sup_left fun _ ht => mem_sup_right (D_anti p d hj (dimS_pow _ p (h2 ht)))

/-- **Upper rank bound.** -/
theorem rank_upper (hd : 1 ≤ d) {n j : ℕ} {W : Subgroup (FreeGroup (Fin d))} [W.Normal]
    (h2 : W ≤ D p d n) (hj : j ≤ p * n) (hjW : D p d j ≤ W) {M N : ℕ} (hN : W.index = p ^ N)
    (hM : (circ p d j W).index = p ^ M) : M ≤ d + d * N := by
  have hp : p.Prime := Fact.out
  have h3 := rank_bound hp hd (closure_of d) N W hN
  have h4 := relIndex_le_of_le_left (star_le_circ h2 hj) h3.1
  have hcW : circ p d j W ≤ W := sup_le (comm_le_self W) hjW
  obtain ⟨a, b⟩ := relIndex_pow hcW hM hN
  rw [b] at h4
  have h5 := (Nat.pow_le_pow_iff_right hp.one_lt).1 (h4.trans h3.2)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h5
  have : (e + 1) * N = e * N + N := by ring
  omega

/-! ### Chains -/

variable (p d) in
/-- `Good n s i W`: `W` is the `i`-th term of a chain from `D_n` with steps `s`. -/
def Good (n : ℕ) (s : ℕ → ℕ) : ℕ → Subgroup (FreeGroup (Fin d)) → Prop
  | 0, W => W = D p d n
  | i + 1, X => ∃ W, Good n s i W ∧ circ p d (n + i + 1) W ≤ X ∧ X ≤ W ∧
      X.relIndex W = p ^ s i ∧ X ⊔ D p d (n + i) = W

variable (p d) in
/-- The logarithm of the index of the `i`-th term. -/
noncomputable def Nn (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ := S p d n + ∑ j ∈ Finset.range i, s j

theorem Good.facts {n : ℕ} {s : ℕ → ℕ} {i : ℕ} : ∀ {W}, Good p d n s i W →
    W.Normal ∧ D p d (n + i) ≤ W ∧ W ≤ D p d n ∧ W.index = p ^ Nn p d n s i := by
  induction i with
  | zero =>
    rintro W rfl
    exact ⟨inferInstance, le_rfl, le_rfl, by rw [S_spec]; simp [Nn]⟩
  | succ i ih =>
    rintro X ⟨W, hW, h1, h2, h3, h4⟩
    obtain ⟨_, a2, a3, a4⟩ := ih hW
    refine ⟨normal_of_comm_le le_rfl ((commutator_mono h2 le_rfl).trans (le_sup_left.trans h1)),
      le_sup_right.trans h1, h2.trans a3, ?_⟩
    rw [← relIndex_mul_index h2, h3, a4, ← pow_add, Nn, Nn, Finset.sum_range_succ]
    congr 1; ring

theorem finite_good (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : Finite {W // Good p d n s i W} := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ Nn p d n s i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Finite.of_injective (β := NormalOfIndex (p ^ Nn p d n s i) d)
    (fun W => ⟨W.1, W.2.facts.1, W.2.facts.2.2.2⟩)
    fun W W' h => Subtype.ext (congrArg (fun z : NormalOfIndex _ d => z.1) h)

/-- `D_{n+i}` covers a part of `W / [W,F]D_{n+i+1}` of dimension at least `s i`. -/
theorem supply (hd : 1 ≤ d) {n K : ℕ} (hn : K + 1 ≤ n) {s : ℕ → ℕ}
    (h0 : S p d n + s 0 ≤ S p d (n + 1))
    (hs : ∀ i, i + 1 < K → s (i + 1) + d * S p d (n + i + 1) + d ≤ d * s i + S p d (n + i + 2))
    {i : ℕ} (hi : i < K) {W : Subgroup (FreeGroup (Fin d))} (hW : Good p d n s i W) :
    p ^ s i ≤ (circ p d (n + i + 1) W).relIndex (D p d (n + i) ⊔ circ p d (n + i + 1) W) := by
  have hp : p.Prime := Fact.out
  have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp.two_le
  rcases i with _ | i
  · have hW' : W = D p d n := hW
    subst hW'
    have e1 : circ p d (n + 0 + 1) (D p d n) = D p d (n + 1) := sup_eq_right.2 (D_comm p d n)
    rw [e1, add_zero, sup_eq_left.2 (D_anti p d (Nat.le_succ n)), D_relIndex]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · have hf := hW.facts
    obtain ⟨V, hV, h1, h2, h3, h4⟩ := hW
    have hg := hV.facts
    have := hf.1
    have := hg.1
    have e1 : D p d (n + (i + 1)) ⊔ circ p d (n + (i + 1) + 1) W = circ p d (n + i + 1) V := by
      apply le_antisymm
      · exact sup_le le_sup_right (sup_le ((commutator_mono h2 le_rfl).trans le_sup_left)
          ((D_anti p d (by omega)).trans le_sup_right))
      · refine sup_le ?_ le_sup_left
        conv_lhs => rw [← h4]
        exact comm_sup_le (le_sup_left.trans le_sup_right) ((D_comm p d _).trans le_sup_left)
    rw [e1]
    have hle : circ p d (n + (i + 1) + 1) W ≤ circ p d (n + i + 1) V := e1 ▸ le_sup_right
    obtain ⟨M', hM'⟩ := index_of_D_le (le_sup_right : _ ≤ circ p d (n + (i + 1) + 1) W)
    obtain ⟨M, hM⟩ := index_of_D_le (le_sup_right : _ ≤ circ p d (n + i + 1) V)
    rw [(relIndex_pow hle hM' hM).2]
    refine Nat.pow_le_pow_right hp.pos ?_
    have a1 := rank_lower hf.2.1 hf.2.2.1 hf.2.2.2 hM'
    have a2 := rank_upper hd hg.2.2.1 (by omega)
      ((D_anti p d (Nat.le_succ _)).trans hg.2.1) hg.2.2.2 hM
    have a3 := hs i hi
    have a4 : Nn p d n s (i + 1) = Nn p d n s i + s i := by
      rw [Nn, Nn, Finset.sum_range_succ]; ring
    rw [a4, mul_add] at a1
    have e2 : n + (i + 1) + 1 = n + i + 2 := by ring
    have e3 : n + (i + 1) = n + i + 1 := by ring
    rw [e2, e3] at a1
    omega

/-- **Counting chains.** -/
theorem chain_step (hd : 1 ≤ d) {n K : ℕ} (hn : K + 1 ≤ n) {s : ℕ → ℕ}
    (h0 : S p d n + s 0 ≤ S p d (n + 1))
    (hs : ∀ i, i + 1 < K → s (i + 1) + d * S p d (n + i + 1) + d ≤ d * s i + S p d (n + i + 2))
    {i : ℕ} (hi : i < K) {c : ℕ}
    (hc : c + s i * (s i + d * S p d (n + i)) ≤
      s i * ((d - 1) * Nn p d n s i + S p d (n + i + 1))) :
    Nat.card {W // Good p d n s i W} * p ^ c ≤ Nat.card {W // Good p d n s (i + 1) W} := by
  have hp : p.Prime := Fact.out
  have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp.two_le
  have := finite_good (p := p) (d := d) n s i
  have := finite_good (p := p) (d := d) n s (i + 1)
  let Fib : {W // Good p d n s i W} → Type := fun W =>
    {X : Subgroup (FreeGroup (Fin d)) // circ p d (n + i + 1) W.1 ≤ X ∧ X ≤ W.1 ∧
      X.relIndex W.1 = p ^ s i ∧ X ⊔ (D p d (n + i) ⊔ circ p d (n + i + 1) W.1) = W.1}
  let inc : (Σ W, Fib W) → {W // Good p d n s (i + 1) W} := fun q =>
    ⟨q.2.1, q.1.1, q.1.2, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, by
      have h1 := q.2.2.2.2.2
      exact (absorb q.2.2.1).symm.trans h1⟩
  have hinc : Function.Injective inc := by
    rintro ⟨⟨W, hW⟩, ⟨X, a1, a2, a3, a4⟩⟩ ⟨⟨W', hW'⟩, ⟨X', b1, b2, b3, b4⟩⟩ h
    have hX : X = X' := congrArg Subtype.val h
    subst hX
    have hWW : W = W' := by
      rw [absorb a1] at a4
      rw [absorb b1] at b4
      exact a4.symm.trans b4
    subst hWW
    rfl
  have hfinS : Finite (Σ W, Fib W) := Finite.of_injective _ hinc
  have hfinF : ∀ W, Finite (Fib W) := fun W =>
    Finite.of_injective (fun X => (⟨W, X⟩ : Σ W, Fib W)) sigma_mk_injective
  have hfib : ∀ W, p ^ c ≤ Nat.card (Fib W) := by
    intro W
    have hf := W.2.facts
    have := hf.1
    obtain ⟨M, hM⟩ := index_of_D_le (le_sup_right : _ ≤ circ p d (n + i + 1) W.1)
    have hcW : circ p d (n + i + 1) W.1 ≤ W.1 :=
      sup_le (comm_le_self _) ((D_anti p d (Nat.le_succ _)).trans hf.2.1)
    obtain ⟨r1, r2⟩ := relIndex_pow hcW hM hf.2.2.2
    have hsup := supply hd hn h0 hs hi W.2
    have hEW : D p d (n + i) ⊔ circ p d (n + i + 1) W.1 ≤ W.1 := sup_le hf.2.1 hcW
    have := step_count hp (star_le_circ hf.2.2.1 (by omega)) hEW le_sup_right r2 hsup (hfinF W)
    refine le_trans (Nat.pow_le_pow_right hp.pos ?_) this
    have a1 := rank_lower hf.2.1 hf.2.2.1 hf.2.2.2 hM
    set N := Nn p d n s i
    set Sa := S p d (n + i)
    set Sb := S p d (n + i + 1)
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have a2 : e * N + Sb ≤ (M - N) + d * Sa := by
      have : d * N = e * N + N := by rw [he]; ring
      omega
    have a3 : c + s i * (s i + d * Sa) ≤ s i * (M - N + d * Sa) := by
      refine hc.trans (Nat.mul_le_mul_left _ ?_)
      rw [he, Nat.add_sub_cancel, ← he]; exact a2
    rw [Nat.mul_sub]
    rw [mul_add, mul_add] at a3
    omega
  have := Fintype.ofFinite {W // Good p d n s i W}
  refine le_trans ?_ (Nat.card_le_card_of_injective inc hinc)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun W _ => hfib W

/-- **The lower bound, in finite form.** -/
theorem chain_count (hd : 1 ≤ d) {n K : ℕ} (hn : K + 1 ≤ n) {s c : ℕ → ℕ}
    (h0 : S p d n + s 0 ≤ S p d (n + 1))
    (hs : ∀ i, i + 1 < K → s (i + 1) + d * S p d (n + i + 1) + d ≤ d * s i + S p d (n + i + 2))
    (hc : ∀ i < K, c i + s i * (s i + d * S p d (n + i)) ≤
      s i * ((d - 1) * Nn p d n s i + S p d (n + i + 1))) :
    p ^ (∑ i ∈ Finset.range K, c i) ≤ numNormal (p ^ Nn p d n s K) d := by
  have hp : p.Prime := Fact.out
  have key : ∀ i ≤ K, p ^ (∑ j ∈ Finset.range i, c j) ≤ Nat.card {W // Good p d n s i W} := by
    intro i
    induction i with
    | zero =>
      intro _
      have : Nat.card {W // Good p d n s 0 W} = 1 := by
        have : Unique {W // Good p d n s 0 W} := ⟨⟨⟨_, rfl⟩⟩, fun W => Subtype.ext W.2⟩
        exact Nat.card_unique
      simp [this]
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ, pow_add]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans
        (chain_step hd hn h0 hs hi (hc i hi))
  refine (key K le_rfl).trans ?_
  have : NeZero (p ^ Nn p d n s K) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Nat.card_le_card_of_injective (β := NormalOfIndex (p ^ Nn p d n s K) d)
    (fun W => ⟨W.1, W.2.facts.1, W.2.facts.2.2.2⟩)
    fun W W' h => Subtype.ext (congrArg (fun z : NormalOfIndex _ d => z.1) h)

end Mann
