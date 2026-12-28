import MannCounts.Filtration

/-! # Jennings' basis theorem, by a counting argument -/

namespace Mann

open Submodule
open scoped commutatorElement

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {F : Type*} [Group F]
variable {ψ : F →* R} (h : Spans k ψ)

/-- Span of the basis elements of weight at least `n`. -/
def level (k : Type*) [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ι : Type*} (b : ι → R)
    (wt : ι → ℕ) (n : ℕ) : Submodule k R :=
  span k (b '' {i | n ≤ wt i})

theorem level_anti {ι : Type*} (b : ι → R) (wt : ι → ℕ) : Antitone (level k b wt) :=
  fun _ _ hmn => span_mono (Set.image_mono fun _ hi => le_trans hmn hi)

theorem mem_level {ι : Type*} {b : ι → R} {wt : ι → ℕ} {n : ℕ} {i : ι} (hi : n ≤ wt i) :
    b i ∈ level k b wt n := subset_span ⟨i, hi, rfl⟩

/-- A weighted family adapted to the subgroup `H`. -/
structure Adapted {ι : Type*} (H : Subgroup F) (b : ι → R) (wt : ι → ℕ) : Prop where
  one : (1 : R) ∈ level k b wt 0
  mul : ∀ m n, ∀ a ∈ level k b wt m, ∀ c ∈ level k b wt n, a * c ∈ level k b wt (m + n)
  grp : ∀ v, ∀ x ∈ H, x ∈ dimS h v → ψ x - 1 ∈ level k b wt v
  conj : ∀ u, 1 ≤ u → ∀ x ∈ dimS h u, ∀ n, ∀ a ∈ level k b wt n,
    ψ x⁻¹ * a * ψ x - a ∈ level k b wt (n + u)
  sub : ∀ i, b i ∈ filt k ψ (wt i)

theorem adapted_bot {H : Subgroup F} (hH : ∀ x ∈ H, ψ x = 1) :
    Adapted h H (fun _ : Unit => (1 : R)) (fun _ => 0) where
  one := mem_level (i := ()) le_rfl
  mul m n a ha c hc := by
    rcases m with _ | m
    · rcases n with _ | n
      · have e : level k (fun _ : Unit => (1 : R)) (fun _ => 0) 0 = 1 := by
          rw [level, one_eq_span]; congr 1; ext; simp [eq_comm]
        rw [e] at ha hc ⊢
        have := mul_mem_mul ha hc
        rwa [one_mul] at this
      · simp [level] at hc; simp [hc, zero_mem]
    · simp [level] at ha; simp [ha, zero_mem]
  grp v x hx _ := by rw [hH x hx, sub_self]; exact zero_mem _
  conj u _ x _ n a ha := by
    suffices ψ x⁻¹ * a * ψ x - a = 0 by rw [this]; exact zero_mem _
    refine span_induction (p := fun a _ => ψ x⁻¹ * a * ψ x - a = 0) ?_ (by simp) ?_ ?_ ha
    · rintro _ ⟨i, _, rfl⟩
      rw [mul_one, ← map_mul]; simp
    · intro a b _ _ h1 h2
      have : ψ x⁻¹ * (a + b) * ψ x - (a + b) = (ψ x⁻¹ * a * ψ x - a) + (ψ x⁻¹ * b * ψ x - b) := by
        noncomm_ring
      rw [this, h1, h2, add_zero]
    · intro c a _ h1
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1, smul_zero]
  sub _ := (trivial : _ ∈ (⊤ : Submodule k R))

section step
variable {p : ℕ} [Fact p.Prime] [CharP R p] {ι : Type*} {H H' : Subgroup F} {b : ι → R}
  {wt : ι → ℕ} {g : F} {w : ℕ}

/-- The enlarged family. -/
def nextB (ψ : F →* R) (g : F) (p : ℕ) (b : ι → R) : ι × Fin p → R :=
  fun q => (ψ g - 1) ^ (q.2 : ℕ) * b q.1

def nextW (w p : ℕ) (wt : ι → ℕ) : ι × Fin p → ℕ := fun q => wt q.1 + q.2 * w

variable (ad : Adapted h H' b wt) (hg : g ∈ dimS h w) (hgp : g ^ p ∈ H')

local notation "E'" => level k b wt
local notation "E" => level k (nextB ψ g p b) (nextW w p wt)
local notation "γ" => (ψ g - 1)

include ad hg hgp

theorem step_pow (e : ℕ) : ∀ m, ∀ a ∈ E' m, γ ^ e * a ∈ E (m + e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro m a ha
    by_cases hep : e < p
    · refine span_induction (p := fun a _ => γ ^ e * a ∈ E (m + e * w)) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, hi, rfl⟩
        exact mem_level (b := nextB ψ g p b) (i := (i, ⟨e, hep⟩))
          (Nat.add_le_add_right hi _)
      · rw [mul_zero]; exact zero_mem _
      · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact smul_mem _ _ hx
    · have hp : 0 < p := (Fact.out : p.Prime).pos
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hep)
      have h1 : γ ^ p * a ∈ E' (p * w + m) := by
        rw [sub_one_pow]
        exact ad.mul _ _ _ (ad.grp _ _ hgp (dimS_pow h p hg)) _ ha
      have h2 := ih f (by omega) _ _ h1
      rw [← mul_assoc, ← pow_add, add_comm f p] at h2
      convert h2 using 2; ring

theorem step_le (m : ℕ) : E' m ≤ E m := fun a ha => by
  simpa using step_pow h ad hg hgp 0 m a ha

theorem step_left (n : ℕ) : ∀ a ∈ E n, γ * a ∈ E (n + w) := by
  intro a ha
  refine span_induction (p := fun a _ => γ * a ∈ E (n + w)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨i, e⟩, hi, rfl⟩
    have := step_pow h ad hg hgp (e + 1) (wt i) (b i) (mem_level le_rfl)
    rw [pow_succ', mul_assoc] at this
    refine level_anti _ _ ?_ this
    have : n ≤ wt i + e * w := hi
    linarith
  · rw [mul_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact smul_mem _ _ hx

theorem step_left_pow (e n : ℕ) : ∀ a ∈ E n, γ ^ e * a ∈ E (n + e * w) := by
  induction e with
  | zero => intro a ha; simpa using ha
  | succ e ih =>
    intro a ha
    have := step_left h ad hg hgp _ _ (ih a ha)
    rw [← mul_assoc, ← pow_succ'] at this
    convert this using 2; ring

theorem step_cross (hw : 1 ≤ w) (e : ℕ) : ∀ v m, ∀ c ∈ E' v, ∀ a ∈ E' m,
    c * (γ ^ e * a) ∈ E (v + e * w + m) := by
  induction e with
  | zero =>
    intro v m c hc a ha
    simpa using step_le h ad hg hgp _ (ad.mul _ _ _ hc _ ha)
  | succ e ih =>
    intro v m c hc a ha
    set c' := ψ g⁻¹ * c * ψ g with hc'
    have h1 : c' - c ∈ E' (v + w) := ad.conj w hw g hg v c hc
    have h2 : c' ∈ E' v := by
      have := add_mem (level_anti b wt (Nat.le_add_right v w) h1) hc
      rwa [sub_add_cancel] at this
    have h3 : c * γ = γ * c' + (c' - c) := by
      have : ψ g * c' = c * ψ g := by
        rw [hc', ← mul_assoc, ← mul_assoc, ← map_mul]; simp
      rw [sub_mul, this]; noncomm_ring
    have h4 : c * (γ ^ (e + 1) * a) = γ * (c' * (γ ^ e * a)) + (c' - c) * (γ ^ e * a) := by
      rw [pow_succ', mul_assoc, ← mul_assoc c, h3]; noncomm_ring
    rw [h4]
    refine add_mem ?_ ?_
    · convert step_left h ad hg hgp _ _ (ih v m c' h2 a ha) using 2; ring
    · convert ih (v + w) m _ h1 a ha using 2; ring

theorem step_mul (hw : 1 ≤ w) (m n : ℕ) : ∀ a ∈ E m, ∀ c ∈ E n, a * c ∈ E (m + n) := by
  intro a ha c hc
  have := mul_mem_mul ha hc
  refine (show E m * E n ≤ E (m + n) from ?_) this
  rw [level, level, span_mul_span, span_le]
  rintro _ ⟨_, ⟨⟨i, e⟩, hi, rfl⟩, _, ⟨⟨j, f⟩, hj, rfl⟩, rfl⟩
  have h1 := step_cross h ad hg hgp hw f _ _ (b i) (mem_level le_rfl) (b j) (mem_level le_rfl)
  have h2 := step_left_pow h ad hg hgp e _ _ h1
  rw [← mul_assoc] at h2
  refine level_anti _ _ ?_ h2
  have hi' : m ≤ wt i + e * w := hi
  have hj' : n ≤ wt j + f * w := hj
  linarith

/-- One step of the basis construction. -/
theorem Adapted.step (hw : 1 ≤ w)
    (hH : ∀ x ∈ H, ∃ c : ℕ, ∃ y ∈ H', x = g ^ c * y)
    (hlow : dimS h (w + 1) ≤ H') :
    Adapted h H (nextB ψ g p b) (nextW w p wt) := by
  have hone : (1 : R) ∈ E 0 := step_le h ad hg hgp 0 ad.one
  have hγ : γ ∈ E w := by simpa using step_left h ad hg hgp 0 1 hone
  have hψg : ψ g ∈ E 0 := by
    have := add_mem (level_anti _ _ (Nat.zero_le w) hγ) hone
    rwa [sub_add_cancel] at this
  have hmul := step_mul h ad hg hgp hw
  have hgpow : ∀ c : ℕ, ψ (g ^ c) - 1 ∈ E w := by
    intro c
    induction c with
    | zero => simp [zero_mem]
    | succ c ih =>
      have : ψ (g ^ (c + 1)) - 1 = (ψ (g ^ c) - 1) * ψ g + γ := by
        rw [pow_succ, map_mul]; noncomm_ring
      rw [this]
      exact add_mem (hmul w 0 _ ih _ hψg) hγ
  refine ⟨hone, hmul, ?_, ?_, ?_⟩
  · intro v x hx hxv
    by_cases hv : v ≤ w
    · obtain ⟨c, y, hy, rfl⟩ := hH x hx
      have hgv : g ^ c ∈ dimS h v := pow_mem (dimS_anti h hv hg) c
      have hyv : y ∈ dimS h v := ((dimS h v).mul_mem_cancel_left hgv).1 hxv
      have h1 := step_le h ad hg hgp _ (ad.grp v y hy hyv)
      have h2 := step_le h ad hg hgp _ (ad.grp 0 y hy (by rw [dimS_zero]; trivial))
      have h3 := hmul w 0 _ (hgpow c) _ (add_mem h2 hone)
      have : ψ (g ^ c * y) - 1 = (ψ (g ^ c) - 1) * (ψ y - 1 + 1) + (ψ y - 1) := by
        rw [map_mul]; noncomm_ring
      rw [this]
      exact add_mem (level_anti _ _ hv h3) h1
    · exact step_le h ad hg hgp _ (ad.grp v x (hlow (dimS_anti h (by omega) hxv)) hxv)
  · intro u hu x hx
    have hΔγ : ψ x⁻¹ * γ * ψ x - γ ∈ E (w + u) := by
      have hc := dimS_comm h (inv_mem hg) (inv_mem hx)
      have h1 := step_le h ad hg hgp _ (ad.grp _ _ (hlow (dimS_anti h (by omega) hc)) hc)
      have : ψ x⁻¹ * γ * ψ x - γ = ψ g * (ψ ⁅g⁻¹, x⁻¹⁆ - 1) := by
        have e1 : g * ⁅g⁻¹, x⁻¹⁆ = x⁻¹ * g * x := by simp [commutatorElement_def, mul_assoc]
        have e2 : ψ x⁻¹ * ψ x = 1 := by rw [← map_mul]; simp
        rw [mul_sub (ψ g), ← map_mul ψ g, e1, map_mul, map_mul, mul_sub, sub_mul, mul_one,
          mul_one, e2]
        abel
      rw [this]
      have := hmul 0 _ _ hψg _ h1
      rwa [zero_add] at this
    have hprod : ∀ m n, ∀ a ∈ E m, ∀ c ∈ E n, ψ x⁻¹ * a * ψ x - a ∈ E (m + u) →
        ψ x⁻¹ * c * ψ x - c ∈ E (n + u) → ψ x⁻¹ * (a * c) * ψ x - a * c ∈ E (m + n + u) := by
      intro m n a ha c hc h1 h2
      have hx1 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul]; simp
      have h3 : ψ x⁻¹ * c * ψ x ∈ E n := by
        have := add_mem (level_anti _ _ (Nat.le_add_right n u) h2) hc
        rwa [sub_add_cancel] at this
      have : ψ x⁻¹ * (a * c) * ψ x - a * c = (ψ x⁻¹ * a * ψ x - a) * (ψ x⁻¹ * c * ψ x) +
          a * (ψ x⁻¹ * c * ψ x - c) := by
        have : ψ x⁻¹ * (a * c) * ψ x = (ψ x⁻¹ * a * ψ x) * (ψ x⁻¹ * c * ψ x) := by
          calc _ = ψ x⁻¹ * a * 1 * c * ψ x := by noncomm_ring
            _ = _ := by rw [← hx1]; noncomm_ring
        rw [this]; noncomm_ring
      rw [this]
      refine add_mem ?_ ?_
      · convert hmul _ _ _ h1 _ h3 using 2; ring
      · convert hmul _ _ _ ha _ h2 using 2; ring
    have hpow : ∀ e : ℕ, ψ x⁻¹ * γ ^ e * ψ x - γ ^ e ∈ E (e * w + u) := by
      intro e
      induction e with
      | zero => rw [pow_zero, mul_one, ← map_mul]; simp [zero_mem]
      | succ e ih =>
        have h1 : γ ^ e ∈ E (e * w) := by
          simpa using step_left_pow h ad hg hgp e 0 1 hone
        rw [pow_succ]
        convert hprod _ _ _ h1 _ hγ ih hΔγ using 2; ring
    intro n a ha
    refine span_induction (p := fun a _ => ψ x⁻¹ * a * ψ x - a ∈ E (n + u)) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨⟨i, e⟩, hi, rfl⟩
      have h1 : γ ^ (e : ℕ) ∈ E (e * w) := by
        simpa using step_left_pow h ad hg hgp e 0 1 hone
      have h2 : b i ∈ E' (wt i) := mem_level le_rfl
      have := hprod _ _ _ h1 _ (step_le h ad hg hgp _ h2) (hpow e)
        (step_le h ad hg hgp _ (ad.conj u hu x hx _ _ h2))
      refine level_anti _ _ ?_ this
      have hi' : n ≤ wt i + e * w := hi
      linarith
    · simp [zero_mem]
    · intro a c _ _ h1 h2
      have : ψ x⁻¹ * (a + c) * ψ x - (a + c) = (ψ x⁻¹ * a * ψ x - a) + (ψ x⁻¹ * c * ψ x - c) := by
        noncomm_ring
      rw [this]; exact add_mem h1 h2
    · intro c a _ h1
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact smul_mem _ _ h1
  · rintro ⟨i, e⟩
    have := mul_mem_filt h (pow_mem_filt h hg e) (ad.sub i)
    rwa [add_comm] at this

end step

/-! ### Assembling the layers -/

open Polynomial in
/-- `H` has an adapted family with weight enumerator `P`. -/
def HasGF (H : Subgroup F) (P : Polynomial ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → R) (wt : ι → ℕ),
    Adapted h H b wt ∧ ∑ i, (X : Polynomial ℤ) ^ wt i = P

/-- The weight enumerator of `1, x, …, x^{p-1}` for `x` of weight `w`. -/
noncomputable def cyc (p w : ℕ) : Polynomial ℤ := ∑ e : Fin p, Polynomial.X ^ ((e : ℕ) * w)

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem hasGF_layer {w : ℕ} (hw : 1 ≤ w) {P : Polynomial ℤ} (h0 : HasGF h (dimS h (w + 1)) P)
    (s : ℕ) : ∀ H : Subgroup F, dimS h (w + 1) ≤ H → H ≤ dimS h w →
      (dimS h (w + 1)).relIndex H = p ^ s → HasGF h H (P * cyc p w ^ s) := by
  have hp : p.Prime := Fact.out
  induction s with
  | zero =>
    intro H h1 _ h3
    rw [pow_zero, Subgroup.relIndex_eq_one] at h3
    rw [le_antisymm h3 h1, pow_zero, mul_one]; exact h0
  | succ s ih =>
    intro H h1 h2 h3
    have hcard : Nat.card (H ⧸ (dimS h (w + 1)).subgroupOf H) = p ^ (s + 1) := h3
    have : Finite (H ⧸ (dimS h (w + 1)).subgroupOf H) :=
      Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ hp.ne_zero))
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := H ⧸ (dimS h (w + 1)).subgroupOf H)
      p (n := s) (hcard ▸ pow_dvd_pow p (Nat.le_succ s))
    let L : Subgroup H := K.comap (QuotientGroup.mk' _)
    let H' : Subgroup F := L.map H.subtype
    have hH' : H' ≤ H := Subgroup.map_subtype_le _
    have hlow : dimS h (w + 1) ≤ H' := by
      intro x hx
      refine ⟨⟨x, h1 hx⟩, ?_, rfl⟩
      change ((⟨x, h1 hx⟩ : H) : H ⧸ (dimS h (w + 1)).subgroupOf H) ∈ K
      rw [(QuotientGroup.eq_one_iff _).2 (show (⟨x, h1 hx⟩ : H) ∈ _ from hx)]
      exact one_mem _
    have hsub : H'.subgroupOf H = L :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective L
    have hidx : H'.relIndex H = p := by
      have e1 : L.index = K.index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
      have e2 := K.card_mul_index
      rw [hcard, hK, pow_succ] at e2
      change (H'.subgroupOf H).index = p
      rw [hsub, e1]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) e2
    have hrel : (dimS h (w + 1)).relIndex H' = p ^ s := by
      have := Subgroup.relIndex_mul_relIndex _ _ _ hlow hH'
      rw [hidx, h3, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_right hp.pos this
    obtain ⟨g, hgH, hgH'⟩ : ∃ g ∈ H, g ∉ H' := by
      by_contra hcon
      push Not at hcon
      rw [Subgroup.relIndex_eq_one.2 hcon] at hidx
      exact hp.ne_one hidx.symm
    have hgw := h2 hgH
    have hgp : g ^ p ∈ H' := by
      refine hlow (dimS_anti h ?_ (dimS_pow h p hgw))
      have := Nat.mul_le_mul_right w hp.two_le
      omega
    have hnorm : (H'.subgroupOf H).Normal := by
      refine ⟨fun n hn x => ?_⟩
      have hc : ⁅(x : F), (n : F)⁆ ∈ H' := by
        refine hlow (dimS_anti h ?_ (dimS_comm h (h2 x.2) (h2 n.2)))
        omega
      have e : (x : F) * n * (x : F)⁻¹ = ⁅(x : F), (n : F)⁆ * n := by simp [commutatorElement_def]
      change (x : F) * n * (x : F)⁻¹ ∈ H'
      rw [e]; exact mul_mem hc hn
    have hcov : ∀ x ∈ H, ∃ c : ℕ, ∃ y ∈ H', x = g ^ c * y := by
      intro x hx
      have hc : Nat.card (H ⧸ H'.subgroupOf H) = p := hidx
      have : Finite (H ⧸ H'.subgroupOf H) := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
      have hz := mem_powers_of_prime_card (G := H ⧸ H'.subgroupOf H) hc
        (g := ((⟨g, hgH⟩ : H) : H ⧸ H'.subgroupOf H)) (g' := ((⟨x, hx⟩ : H) : H ⧸ H'.subgroupOf H))
        (fun h => hgH' ((QuotientGroup.eq_one_iff (N := H'.subgroupOf H) (⟨g, hgH⟩ : H)).1 h))
      obtain ⟨c, hc⟩ := hz
      have hc' : (((⟨g, hgH⟩ : H) ^ c : H) : H ⧸ H'.subgroupOf H) = ((⟨x, hx⟩ : H) : _) := hc
      have hmem : (g ^ c)⁻¹ * x ∈ H' := (QuotientGroup.eq (s := H'.subgroupOf H)).1 hc'
      exact ⟨c, _, hmem, by simp⟩
    obtain ⟨ι, _, b, wt, had, hP⟩ := ih H' hlow (hH'.trans h2) hrel
    refine ⟨ι × Fin p, inferInstance, _, _, had.step h hgw hgp hw hcov hlow, ?_⟩
    rw [Fintype.sum_prod_type, pow_succ, ← mul_assoc, ← hP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cyc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [nextW, pow_add]

theorem hasGF_dimS {N : ℕ} (hN : ∀ x ∈ dimS h (N + 1), ψ x = 1) (δ : ℕ → ℕ)
    (hδ : ∀ w, 1 ≤ w → w ≤ N → (dimS h (w + 1)).relIndex (dimS h w) = p ^ δ w) (j : ℕ) (hj : j ≤ N) :
    HasGF h (dimS h (N + 1 - j)) (∏ w ∈ Finset.Ico (N + 1 - j) (N + 1), cyc p w ^ δ w) := by
  induction j with
  | zero => exact ⟨Unit, inferInstance, _, _, adapted_bot h hN, by simp⟩
  | succ j ih =>
    have e : N + 1 - j = (N + 1 - (j + 1)) + 1 := by omega
    have h1 := ih (by omega)
    rw [e] at h1
    have := hasGF_layer h (p := p) (w := N + 1 - (j + 1)) (by omega) h1 _ _
      (dimS_anti h (Nat.le_succ _)) le_rfl (hδ _ (by omega) (by omega))
    rw [mul_comm] at this
    rwa [Finset.prod_eq_prod_Ico_succ_bot (by omega)]

end Mann
