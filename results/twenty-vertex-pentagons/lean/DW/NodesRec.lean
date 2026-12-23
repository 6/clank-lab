import DW.NodesGood
import DW.NodesBase

/-!
# The spaces at distinct nodes, by recursion on the number of nodes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial

namespace DW

section
variable {K : Type} [Field K] [CharZero K] {a : ℕ → K}

/-- For at least five nodes: the functions supported on `T` which satisfy the deletion rule. -/
def glue (a : ℕ → K) (H : Finset ℕ → Submodule K (ℕ → K × K)) (T : Finset ℕ) :
    Submodule K (ℕ → K × K) where
  carrier := {g | g ∈ suppOn T ∧ ∀ b ∈ T, del a b g ∈ AS H (T.erase b)}
  add_mem' {g h} hg hh := ⟨Submodule.add_mem _ hg.1 hh.1, fun b hb => by
    rw [← delL_apply, map_add]; exact Submodule.add_mem _ (hg.2 b hb) (hh.2 b hb)⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun b _ => by
    rw [← delL_apply, map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' k g hg := ⟨Submodule.smul_mem _ k hg.1, fun b hb => by
    rw [← delL_apply, map_smul]; exact Submodule.smul_mem _ k (hg.2 b hb)⟩

theorem mem_glue {H : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ} {g : ℕ → K × K} :
    g ∈ glue a H T ↔ g ∈ suppOn T ∧ ∀ b ∈ T, del a b g ∈ AS H (T.erase b) := Iff.rfl

/-- The spaces, by the number of nodes. -/
noncomputable def GN (a : ℕ → K) : ℕ → Finset ℕ → Submodule K (ℕ → K × K)
  | 0, _ => ⊥
  | 1, _ => ⊥
  | 2, T => G2 a T
  | 3, T => G3 a T
  | 4, T => G4 a T
  | n + 5, T => glue a (GN a (n + 4)) T

/-- The spaces `G_T`. -/
noncomputable def Gs (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) := GN a T.card T

theorem Gs_of_card {T : Finset ℕ} {n : ℕ} (h : T.card = n) : Gs a T = GN a n T := by
  rw [Gs, h]

theorem Gs_big {T : Finset ℕ} {n : ℕ} (h : T.card = n + 5) : Gs a T = glue a (Gs a) T := by
  rw [Gs_of_card h]
  show glue a (GN a (n + 4)) T = glue a (Gs a) T
  ext g
  simp only [mem_glue]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro b hb
  rw [AS, AS, Gs_of_card (show (T.erase b).card = n + 4 by rw [Finset.card_erase_of_mem hb, h]; rfl)]

/-! ## Two nodes -/

theorem u2_mem_suppOn (T : Finset ℕ) : u2 a T ∈ suppOn T := by
  intro i hi; simp [u2, hi]

theorem G2_supp (T : Finset ℕ) : G2 a T ≤ suppOn T :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (u2_mem_suppOn T)

theorem G2_deg {T : Finset ℕ} (hT : T.card = 2) : ∀ g ∈ G2 a T, DegOK a T g := by
  intro g hg
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hg
  refine ⟨C k, C (k * ∏ j ∈ T, a j), (natDegree_C _).le.trans (Nat.zero_le _),
    (natDegree_C _).le.trans (Nat.zero_le _), ?_, ?_⟩
  · intro i hi
    simp only [Pi.smul_apply, u2, hi, ↓reduceIte, eval_C, Prod.smul_mk, smul_eq_mul, mul_one]
  · simp only [hT, Nat.sub_self, coeff_C_zero]
    rw [Finset.prod_neg, hT]; ring

theorem G2_finrank {T : Finset ℕ} (hT : T.card = 2) : Module.finrank K (G2 a T) = 1 := by
  apply finrank_span_singleton
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  intro h0
  have := congrFun h0 i
  simp [u2, hi] at this

theorem G2_del (h : Generic a) {T : Finset ℕ} (hT : T.card = 2) {b : ℕ} (hb : b ∈ T) :
    Submodule.map (delL a b) (G2 a T) ≤ Submodule.span K {oneOn (T.erase b)} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (T.erase b).card = 1 by
    rw [Finset.card_erase_of_mem hb, hT])
  have hcb : c ≠ b := by
    have : c ∈ T.erase b := by rw [hc]; exact Finset.mem_singleton_self c
    exact (Finset.mem_erase.1 this).1
  have hT' : T = insert b {c} := by rw [← hc, Finset.insert_erase hb]
  have hprod : ∏ j ∈ T, a j = a b * a c := by
    rw [hT', Finset.prod_insert (by simpa using hcb.symm), Finset.prod_singleton]
  rw [G2, Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
  apply Submodule.mem_span_singleton.2
  refine ⟨dd (a b) (a c), ?_⟩
  funext i
  simp only [delL_apply, del, u2, oneOn, hc, Pi.smul_apply, Finset.mem_singleton]
  by_cases hib : i = b
  · simp [hib, hcb.symm]
  · by_cases hic : i = c
    · subst hic
      have hT2 : i ∈ T := by rw [hT']; simp
      simp only [hib, ↓reduceIte, hT2, hprod, act, dd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      have := h.ne_zero i
      constructor <;> field_simp <;> ring
    · have : i ∉ T := by rw [hT']; simp [hib, hic]
      simp [hib, hic, this, act_zero]

/-! ## The recursive step -/

theorem glue_good (h : Generic a) {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ}
    (hT : 5 ≤ T.card) (hGT : G T = glue a G T) (IH : ∀ U : Finset ℕ, U.card < T.card → GoodAt a G U) :
    GoodAt a G T := by
  have hmem : ∀ g, g ∈ G T ↔ g ∈ suppOn T ∧ ∀ b ∈ T, del a b g ∈ AS G (T.erase b) := by
    intro g; rw [hGT]; exact mem_glue
  have cardE : ∀ b ∈ T, (T.erase b).card = T.card - 1 := fun b hb => Finset.card_erase_of_mem hb
  have goodE : ∀ b ∈ T, GoodAt a G (T.erase b) := fun b hb => IH _ (by rw [cardE b hb]; omega)
  have memE2 : ∀ b ∈ T, ∀ c ∈ T, c ≠ b → c ∈ T.erase b := fun b _ c hc hcb =>
    Finset.mem_erase.2 ⟨hcb, hc⟩
  have cardE2 : ∀ b ∈ T, ∀ c ∈ T, c ≠ b → ((T.erase b).erase c).card = T.card - 2 := by
    intro b hb c hc hcb
    rw [Finset.card_erase_of_mem (memE2 b hb c hc hcb), cardE b hb]; omega
  have other : ∀ c ∈ T, ∃ b ∈ T, b ≠ c := by
    intro c hc
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (T.erase c).card by rw [cardE c hc]; omega)
    exact ⟨b, (Finset.mem_erase.1 hb).2, (Finset.mem_erase.1 hb).1⟩
  have suppAS : ∀ b ∈ T, ∀ z ∈ AS G (T.erase b), z ∈ suppOn (T.erase b) := fun b hb z hz =>
    AS_le_supp (goodE b hb).supp hz
  -- preimages under deletion of `c`
  have hz_ex : ∀ c ∈ T, ∀ w ∈ AS G (T.erase c), ∀ b ∈ T, b ≠ c →
      ∃ z ∈ AS G (T.erase b), del a c z = del a b w := by
    intro c hc w hw b hb hbc
    have h1 : del a b w ∈ ES G a ((T.erase c).erase b) :=
      map_AS_le (goodE c hc) (by rw [cardE c hc]; omega) (memE2 c hc b hb hbc)
        (Submodule.mem_map_of_mem hw)
    rw [Finset.erase_right_comm] at h1
    obtain ⟨z, hz, e⟩ := ES_le_map (goodE b hb) (by rw [cardE b hb]; omega)
      (memE2 b hb c hc hbc.symm) h1
    exact ⟨z, hz, e⟩
  -- surjectivity
  have surj : ∀ c ∈ T, ∀ w ∈ AS G (T.erase c), ∃ g ∈ G T, del a c g = w := by
    intro c hc w hw
    obtain ⟨b0, hb0, hb0c⟩ := other c hc
    obtain ⟨z, hz, ez⟩ := hz_ex c hc w hw b0 hb0 hb0c
    have hws := suppAS c hc w hw
    let g : ℕ → K × K := fun i =>
      if i = c then ainv (a b0) (a c) (z c) else if i ∈ T then ainv (a c) (a i) (w i) else 0
    have hgc : g c = ainv (a b0) (a c) (z c) := by simp [g]
    have hgi : ∀ i ∈ T, i ≠ c → g i = ainv (a c) (a i) (w i) := by
      intro i hi hic; simp [g, hic, hi]
    have hgo : ∀ i ∉ T, g i = 0 := by
      intro i hi
      have : i ≠ c := fun e => hi (e ▸ hc)
      simp [g, this, hi]
    -- deleting `c`
    have C1 : del a c g = w := by
      funext i
      simp only [del]
      by_cases hic : i = c
      · subst hic; rw [ite_eq_left rfl]
        exact (hws i (by simp)).symm
      · rw [ite_eq_right hic]
        by_cases hi : i ∈ T
        · rw [hgi i hi hic, act_ainv (h.ne_zero i) (dd_ne h hic)]
        · rw [hgo i hi, act_zero, hws i (by simp [hi])]
    -- deleting another node
    have C2 : ∀ b ∈ T, b ≠ c → ∀ zb ∈ AS G (T.erase b), del a c zb = del a b w →
        act (a b0) (a c) (zb c) = act (a b) (a c) (z c) → del a b g = zb := by
      intro b hb hbc zb hzb ezb hcomp
      have hzs := suppAS b hb zb hzb
      funext i
      simp only [del]
      by_cases hib : i = b
      · subst hib; rw [ite_eq_left rfl]; exact (hzs i (by simp)).symm
      rw [ite_eq_right hib]
      by_cases hic : i = c
      · subst hic
        rw [hgc]
        apply act_inj (h.ne_zero i) (dd_ne h (Ne.symm hb0c))
        rw [act_comm, act_ainv (h.ne_zero i) (dd_ne h (Ne.symm hb0c)), hcomp]
      by_cases hi : i ∈ T
      · rw [hgi i hi hic]
        apply act_inj (h.ne_zero i) (dd_ne h hic)
        have := congrFun ezb i
        simp only [del, hic, hib, ↓reduceIte] at this
        rw [this, act_comm, act_ainv (h.ne_zero i) (dd_ne h hic)]
      · rw [hgo i hi, act_zero, hzs i (by simp [hi])]
    have C3 : ∀ b ∈ T, b ≠ c → b ≠ b0 → ∀ zb ∈ AS G (T.erase b), del a c zb = del a b w →
        act (a b0) (a c) (zb c) = act (a b) (a c) (z c) := by
      intro b hb hbc hbb0 zb hzb ezb
      set U := (T.erase b).erase b0 with hU
      have hcU : c ∈ U := Finset.mem_erase.2 ⟨Ne.symm hb0c, memE2 b hb c hc (Ne.symm hbc)⟩
      have hUc : U.card = T.card - 2 := cardE2 b hb b0 hb0 (Ne.symm hbb0)
      have gU : GoodAt a G U := IH U (by omega)
      have gUc : GoodAt a G (U.erase c) := IH _ (by rw [Finset.card_erase_of_mem hcU]; omega)
      have m1 : del a b0 zb ∈ ES G a U :=
        map_AS_le (goodE b hb) (by rw [cardE b hb]; omega) (memE2 b hb b0 hb0 (Ne.symm hbb0))
          (Submodule.mem_map_of_mem hzb)
      have m2 : del a b z ∈ ES G a U := by
        have := map_AS_le (goodE b0 hb0) (by rw [cardE b0 hb0]; omega) (memE2 b0 hb0 b hb hbb0)
          (Submodule.mem_map_of_mem hz)
        rwa [Finset.erase_right_comm] at this
      have hy : del a b0 zb - del a b z = 0 := by
        apply inj_ES h gU (by omega) hcU gUc (Submodule.sub_mem _ m1 m2)
        rw [← delL_apply, map_sub, delL_apply, delL_apply, del_comm a c b0, ezb, del_comm a c b, ez,
          del_comm a b0 b, sub_self]
      have := congrFun hy c
      simp only [Pi.sub_apply, del, Ne.symm hb0c, Ne.symm hbc, ↓reduceIte, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    refine ⟨g, (hmem g).2 ⟨fun i hi => hgo i hi, fun b hb => ?_⟩, C1⟩
    by_cases hbc : b = c
    · subst hbc; rw [C1]; exact hw
    by_cases hbb0 : b = b0
    · subst hbb0; rw [C2 b hb hbc z hz ez rfl]; exact hz
    obtain ⟨zb, hzb, ezb⟩ := hz_ex c hc w hw b hb hbc
    rw [C2 b hb hbc zb hzb ezb (C3 b hb hbc hbb0 zb hzb ezb)]; exact hzb
  -- injectivity
  have inj : ∀ c ∈ T, ∀ g ∈ G T, del a c g = 0 → g = 0 := by
    intro c hc g hg hz
    obtain ⟨b, hb, hbc⟩ := other c hc
    have hcb : c ∈ T.erase b := memE2 b hb c hc (Ne.symm hbc)
    have h0 : del a b g = 0 := by
      apply inj_AS h (goodE b hb) (by rw [cardE b hb]; omega) hcb
        (IH _ (by rw [Finset.card_erase_of_mem hcb, cardE b hb]; omega)) (((hmem g).1 hg).2 b hb)
      rw [del_comm, hz, ← delL_apply, map_zero]
    funext i
    by_cases hic : i = c
    · subst hic; exact del_eq_zero h h0 (Ne.symm hbc)
    · exact del_eq_zero h hz hic
  have hmap : ∀ c ∈ T, Submodule.map (delL a c) (G T) = AS G (T.erase c) := by
    intro c hc
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro g hg
      exact ((hmem g).1 hg).2 c hc
    · intro w hw
      obtain ⟨g, hg, e⟩ := surj c hc w hw
      exact ⟨g, hg, e⟩
  have hsupp : G T ≤ suppOn T := fun g hg => ((hmem g).1 hg).1
  refine ⟨hsupp, ?_, ?_, fun _ c hc => hmap c hc, ?_⟩
  · -- dimension
    intro hne
    obtain ⟨c, hc⟩ := hne
    have gc := goodE c hc
    have hne' : (T.erase c).Nonempty := Finset.card_pos.1 (by rw [cardE c hc]; omega)
    have : FiniteDimensional K (G T) := Submodule.finiteDimensional_of_le hsupp
    have hinj : Function.Injective ((delL a c).domRestrict (G T)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      exact Subtype.ext (inj c hc g g.2 hg)
    have e1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict, hmap c hc,
      finrank_AS gc.supp (gc.one hne') (oneOn_ne_zero hne')] at e1
    have := gc.dim hne'
    rw [cardE c hc] at this
    omega
  · -- the constant
    intro hne hone
    obtain ⟨c, hc⟩ := hne
    have gc := goodE c hc
    have hne' : (T.erase c).Nonempty := Finset.card_pos.1 (by rw [cardE c hc]; omega)
    apply vOn_not_mem h.ne_zero h.inj gc hne'
    have h1 : del a c (oneOn T) ∈ AS G (T.erase c) := ((hmem _).1 hone).2 c hc
    rw [del_oneOn] at h1
    have : vOn a (T.erase c) = (vOn a (T.erase c) + a c • oneOn (T.erase c)) -
        a c • oneOn (T.erase c) := by abel
    rw [this]
    exact Submodule.sub_mem _ h1
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  · -- the degree bounds
    intro _ g hg
    apply deg_of_del h.ne_zero h.inj (by omega)
    intro b hb
    have gb := goodE b hb
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (((hmem g).1 hg).2 b hb)
    obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨p, q, hp, hq, hpq, -⟩ := gb.deg (by rw [cardE b hb]; omega) y hy
    refine ⟨p, by rw [cardE b hb] at hp; omega, fun i hi hib => ?_⟩
    have := congrFun e i
    have hiE : i ∈ T.erase b := Finset.mem_erase.2 ⟨hib, hi⟩
    simp only [Pi.add_apply, Pi.smul_apply, oneOn, hiE, ↓reduceIte, hpq i hiE, del, hib,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
    rw [← this]; simp

/-! ## All sets -/

theorem good_all (h : Generic a) : ∀ T : Finset ℕ, GoodAt a (Gs a) T := by
  intro T
  induction' hn : T.card using Nat.strong_induction_on with n IH generalizing T
  have IH' : ∀ U : Finset ℕ, U.card < T.card → GoodAt a (Gs a) U := fun U hU =>
    IH U.card (hn ▸ hU) U rfl
  have hAS : ∀ b ∈ T, ∀ m, (T.erase b).card = m → AS (Gs a) (T.erase b) =
      GN a m (T.erase b) ⊔ Submodule.span K {oneOn (T.erase b)} := by
    intro b _ m hm; rw [AS, Gs_of_card hm]
  match n, hn with
  | 0, hn =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Gs_of_card rfl]; exact bot_le
    · intro h; simp at h
    · intro h; simp at h
    · intro h; simp at h
    · intro h; simp at h
  | 1, hn =>
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Gs_of_card hn]; exact bot_le
    · intro _; rw [Gs_of_card hn, hn]; show Module.finrank K (⊥ : Submodule K _) + 1 = 1; simp
    · intro _; rw [Gs_of_card hn]; show oneOn T ∉ (⊥ : Submodule K _)
      rw [Submodule.mem_bot]; exact oneOn_ne_zero hne
    · intro h; omega
    · intro h; omega
  | 2, hn =>
    have e : Gs a T = G2 a T := Gs_of_card hn
    apply good_of_base h (by omega) (e ▸ G2_supp T) (e ▸ G2_deg hn)
      (by rw [e, G2_finrank hn, hn]) _ (fun b hb => IH' _ (by rw [Finset.card_erase_of_mem hb]; omega))
    intro b hb
    rw [e, hAS b hb 1 (by rw [Finset.card_erase_of_mem hb, hn])]
    exact (G2_del h hn hb).trans le_sup_right
  | 3, hn =>
    have e : Gs a T = G3 a T := Gs_of_card hn
    apply good_of_base h (by omega) (e ▸ G3_supp a T) (e ▸ G3_deg hn)
      (by rw [e, G3_finrank h hn, hn]) _ (fun b hb => IH' _ (by rw [Finset.card_erase_of_mem hb]; omega))
    intro b hb
    rw [e, hAS b hb 2 (by rw [Finset.card_erase_of_mem hb, hn])]
    exact G3_del h hn b hb
  | 4, hn =>
    have e : Gs a T = G4 a T := Gs_of_card hn
    apply good_of_base h (by omega) (e ▸ G4_supp a T) (e ▸ G4_deg hn)
      (by rw [e, G4_finrank h hn, hn]) _ (fun b hb => IH' _ (by rw [Finset.card_erase_of_mem hb]; omega))
    intro b hb
    rw [e, hAS b hb 3 (by rw [Finset.card_erase_of_mem hb, hn])]
    exact G4_del h hn b hb
  | m + 5, hn =>
    exact glue_good h (by omega) (Gs_big hn) IH'

theorem F1_all (h : Generic a) : ∀ T : Finset ℕ, T.Nonempty → vOn a T ∉ AS (Gs a) T :=
  fun T hT => vOn_not_mem h.ne_zero h.inj (good_all h T) hT

end

end DW
