import Coins
import Sites

open Finset
open scoped BigOperators

namespace Saturation

private def near (v : Word) (a d k B : Nat) : Prop :=
  ∀ c : Fin 1024,
    |(inventory v a d c.succ : Int) - inventory v (a+k) d c.succ| ≤ B

private noncomputable instance (v : Word) (a d k B : Nat) : Decidable (near v a d k B) :=
  Classical.propDecidable _

private theorem residue_sites_injective (hp : 0 < P) (hh : 0 < h) (hd : d ≤ P) :
    Function.Injective
      (fun s : Σ c : Fin 1024, Sites h a d c => residue P hp (a+(s.2.1 : Nat))) := by
  rintro ⟨c,i⟩ ⟨c',j⟩ he
  have hij := residue_inj_on_span hp hd i.1.isLt j.1.isLt he
  have hval : i.1 = j.1 := Fin.ext hij
  have hc := i.2
  have hc' := j.2
  rw [← hval] at hc'
  have hcc := slot_unique hh hc hc'
  subst c'
  exact congrArg (Sigma.mk c) (Subtype.ext hval)

private noncomputable def clearCoins (g : α → β) (r : {x // x ∉ Set.range g} → Bool)
    (x : β) : Bool := by
  classical
  exact if hx : x ∈ Set.range g then false else r ⟨x,hx⟩

private noncomputable def coinPartition {α β : Type} (g : α → β) (hg : Function.Injective g) :
    (β → Bool) ≃ ({x // x ∉ Set.range g} → Bool) × (α → Bool) := by
  classical
  exact ((Equiv.arrowCongr (Equiv.sumCompl (fun x => x ∈ Set.range g)).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((Equiv.arrowCongr (Equiv.ofInjective g hg).symm (Equiv.refl Bool)).prodCongr (Equiv.refl _)) |>.trans
      (Equiv.prodComm _ _)

private theorem coinPartition_apply {α β : Type} (g : α → β) (hg : Function.Injective g)
    (f : β → Bool) :
    coinPartition g hg f = (fun x => f x.1, fun s => f (g s)) := by
  classical
  unfold coinPartition
  ext <;> simp [Equiv.ofInjective_apply]

private theorem clear_outside {g : α → β} {x : β} (hx : x ∉ Set.range g) (f : β → Bool) :
    clearCoins g (fun y => f y.1) x = f x := by
  simp [clearCoins, hx]

private theorem clear_inside (g : α → β) (r : {x // x ∉ Set.range g} → Bool) (i : α) :
    clearCoins g r (g i) = false := by
  simp [clearCoins]

private theorem assignment_color_of_coin_equal (old : Word) (h P : Nat) (hp : 0 < P)
    (f g : Circle P) (t : Nat) (he : f (residue P hp t) = g (residue P hp t)) :
    assignment old h P hp f t = assignment old h P hp g t := by
  simp only [assignment, he]

private theorem assignment_color_indicator (old : Word) (h P : Nat) (hp : 0 < P)
    (hh : 0 < h) (f g : Circle P) (t : Nat) (c : Fin 1024)
    (hn : ¬slot h t c) :
    (if assignment old h P hp f t = c.succ then (1 : Nat) else 0) =
      (if assignment old h P hp g t = c.succ then 1 else 0) := by
  by_cases hd : h ∣ t
  · cases ht : siteColor h t with
    | none => simp [assignment, hd, ht]
    | some e =>
      have hne : e ≠ c := by
        intro he
        subst e
        exact hn ((siteColor_some hh).1 ht)
      have hc : (0 : Alphabet) ≠ c.succ := Fin.ne_of_val_ne (by simp)
      have hs : e.succ ≠ c.succ := fun he => hne (Fin.succ_injective _ he)
      simp only [assignment, hd, ite_eq_left, ht]
      split <;> split <;> simp_all
  · simp [assignment, hd]

private theorem count_subtype_heads {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → Bool) :
    ((univ : Finset α).filter (fun i => p i ∧ f i = true)).card =
      heads (fun i : {x // p x} => f i.1) := by
  unfold heads
  apply card_bij (fun i hi => (⟨i, (mem_filter.mp hi).2.1⟩ : {x // p x}))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  · intro i _ j _ hij
    exact congrArg Subtype.val hij
  · intro i hi
    exact ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2, (mem_filter.mp hi).2⟩, rfl⟩

private theorem bad_card (old : Word) (h P a d k B : Nat) (hp : 0 < P)
    (hh : 0 < h) (hdisj : d ≤ k) (hspan : k+d ≤ P) (δ : ℝ) (hδ : 0 ≤ δ)
    (hβ : ∀ c : Fin 1024, 0 < Fintype.card (Sites h a d c))
    (hbound : ∀ c : Fin 1024,
      (2*(B : ℝ)+1)*2 / Real.sqrt (Fintype.card (Sites h a d c) : ℝ) ≤ δ) :
    (((univ : Finset (Circle P)).filter (fun f => near (assignment old h P hp f) a d k B)).card : ℝ) ≤
      (Fintype.card (Circle P) : ℝ) * δ^1024 := by
  classical
  let β c := Sites h a d c
  let g (s : Σ c : Fin 1024, β c) := residue P hp (a+(s.2.1 : Nat))
  have hg : Function.Injective g := residue_sites_injective hp hh (by omega)
  let γ := {x // x ∉ Set.range g}
  let e : Circle P ≃ (γ → Bool) × (∀ c, β c → Bool) :=
    (coinPartition g hg).trans ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bool)))
  have he (f : Circle P) : e f = (fun x => f x.1, fun c s => f (g ⟨c,s⟩)) := by
    change (Equiv.refl _ |>.prodCongr (Equiv.piCurry (fun _ _ => Bool))) (coinPartition g hg f) = _
    rw [coinPartition_apply]
    rfl
  let cleared (r : γ → Bool) := assignment old h P hp (clearCoins g r)
  let base (r : γ → Bool) (c : Fin 1024) : Int :=
    (inventory (cleared r) (a+k) d c.succ : Int) - inventory (cleared r) a d c.succ
  have first (f : Circle P) (c : Fin 1024) :
      inventory (assignment old h P hp f) a d c.succ =
        inventory (cleared (e f).1) a d c.succ + heads ((e f).2 c) := by
    rw [inventory_sum, inventory_sum]
    have heach (i : Fin d) :
        (if assignment old h P hp f (a+(i : Nat)) = c.succ then (1 : Nat) else 0) =
          (if cleared (e f).1 (a+(i : Nat)) = c.succ then 1 else 0) +
          (if slot h (a+(i : Nat)) c ∧ f (residue P hp (a+(i : Nat))) = true then 1 else 0) := by
      by_cases hs : slot h (a+(i : Nat)) c
      · have hmem := clear_inside g (e f).1 ⟨c,⟨i,hs⟩⟩
        change clearCoins g (e f).1 (residue P hp (a+(i : Nat))) = false at hmem
        have hc : (0 : Alphabet) ≠ c.succ := Fin.ne_of_val_ne (by simp)
        unfold cleared
        rw [assignment_at_slot hh hs (f := f), assignment_at_slot hh hs (f := clearCoins g (e f).1), hmem]
        cases f (residue P hp (a+(i : Nat))) <;> simp [hs, hc]
      · rw [assignment_color_indicator old h P hp hh f (clearCoins g (e f).1) _ _ hs]
        simp [hs, cleared]
    simp only [heach, sum_add_distrib, add_right_inj, sum_boole, Nat.cast_id]
    simp only [he, g]
    convert count_subtype_heads (fun i : Fin d => slot h (a+i) c)
      (fun i => f (residue P hp (a+i))) using 1
    congr 1
  have second (f : Circle P) (c : Fin 1024) :
      inventory (assignment old h P hp f) (a+k) d c.succ =
        inventory (cleared (e f).1) (a+k) d c.succ := by
    rw [inventory_sum, inventory_sum]
    apply sum_congr rfl
    intro i _
    have hout : residue P hp (a+k+(i : Nat)) ∉ Set.range g := by
      rintro ⟨⟨b,j⟩,hj⟩
      change residue P hp (a+(j.1 : Nat)) = residue P hp (a+k+(i : Nat)) at hj
      rw [Nat.add_assoc] at hj
      have hji := residue_inj_on_span hp hspan (by have := j.1.isLt; omega)
        (by have := i.isLt; omega) hj
      have := j.1.isLt
      omega
    simp only [cleared, he]
    rw [assignment_color_of_coin_equal old h P hp f
      (clearCoins g (fun y => f y.1)) _ (clear_outside hout f).symm]
  let bad := (univ : Finset (Circle P)).filter (fun f => near (assignment old h P hp f) a d k B)
  have hgood (f : bad) : ∀ c, |(heads ((e f.1).2 c) : Int) - base (e f.1).1 c| ≤ B := by
    intro c
    have hf : near (assignment old h P hp f.1) a d k B := (mem_filter.mp f.2).2
    have h := hf c
    rw [first, second, Nat.cast_add] at h
    have heq : (heads ((e f.1).2 c) : Int) - base (e f.1).1 c =
        (inventory (cleared (e f.1).1) a d c.succ : Int) + heads ((e f.1).2 c) -
          inventory (cleared (e f.1).1) (a+k) d c.succ := by
      unfold base
      omega
    rwa [heq]
  have hinj : Function.Injective (fun (f : bad) => e f.1) :=
    fun _ _ eq => Subtype.ext (e.injective eq)
  have hcard := card_le_of_independent_near β base B δ hδ hβ hbound bad
    (fun (f : bad) => e f.1) hinj hgood
  rwa [← Fintype.card_congr e, Fintype.card_fin] at hcard

private theorem site_mass (T a d : Nat) (hT : 2048 ≤ T) (hd : T^16 ≤ d)
    (c : Fin 1024) :
    (d : ℝ)/(4096*(T : ℝ)^12) ≤ Fintype.card (Sites (T^12) a d c) := by
  have hpos : 0 < T := by omega
  let L := 2048*T^12
  have hL : 0 < L := by dsimp [L]; positivity
  have ht4 : 4096 ≤ T^4 := by
    calc
      4096 ≤ (2048 : Nat)^4 := by norm_num
      _ ≤ T^4 := Nat.pow_le_pow_left hT 4
  have h2 : 2*L ≤ d := by
    dsimp [L]
    calc
      2*(2048*T^12) = 4096*T^12 := by ring
      _ ≤ T^4*T^12 := Nat.mul_le_mul_right _ ht4
      _ = T^16 := by ring
      _ ≤ d := hd
  have hq : 1 ≤ d/L := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hdL := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (d/L))
  have hh := Nat.mul_le_mul_right L (show d/L+1 ≤ 2*(d/L) by omega)
  have hj : d ≤ 4096*T^12 * (d/L) := by
    calc
      d ≤ (d/L+1)*L := hdL.le
      _ ≤ (2*(d/L))*L := hh
      _ = _ := by dsimp [L]; ring
  have hc : (d : ℝ) ≤ (4096*(T : ℝ)^12) * ((d/L : Nat) : ℝ) := by exact_mod_cast hj
  apply le_trans _ (show ((d/L : Nat) : ℝ) ≤ Fintype.card (Sites (T^12) a d c) by
    exact_mod_cast site_card_lower (d := d) (a := a) (c := c) (show 0 < T^12 by positivity))
  exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hc)

private theorem site_probability (T a d : Nat) (hT : 2048 ≤ T) (hd : T^16 ≤ d)
    (hu : d < T^64) (c : Fin 1024) :
    0 < Fintype.card (Sites (T^12) a d c) ∧
      (2*((d/T^48+1 : Nat) : ℝ)+1)*2 /
        Real.sqrt (Fintype.card (Sites (T^12) a d c) : ℝ) ≤ 1/(T : ℝ) := by
  let t : ℝ := T
  let x : ℝ := d
  let b : ℝ := (d/T^48+1 : Nat)
  let s : ℝ := Fintype.card (Sites (T^12) a d c)
  have ht : (2048 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast hT
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hx : t^16 ≤ x := by dsimp [t,x]; exact_mod_cast hd
  have hu' : x ≤ t^64 := by dsimp [t,x]; exact_mod_cast hu.le
  have hx0 : 0 < x := (by positivity : 0 < t^16).trans_le hx
  have hb : b ≤ x/t^48+1 := by
    have he : ((d/T^48 : Nat) : ℝ)*t^48 ≤ x := by
      dsimp [t,x]
      exact_mod_cast Nat.div_mul_le_self d (T^48)
    dsimp [b]
    push_cast
    exact add_le_add_left ((le_div_iff₀ (by positivity)).2 he) 1
  have hdil : x/(4096*t^12) ≤ s := site_mass T a d hT hd c
  have hs : 0 < s := (by positivity : 0 < x/(4096*t^12)).trans_le hdil
  constructor
  · dsimp [s] at hs
    exact_mod_cast hs
  · change (2*b+1)*2 / Real.sqrt s ≤ 1/t
    have hp : 0 < Real.sqrt s := by positivity
    apply (div_le_div_iff₀ hp ht0).2
    rw [one_mul]
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    apply (sq_le_sq₀ (by positivity) hp.le).1
    rw [Real.sq_sqrt hs.le]
    apply le_trans _ hdil
    have ht2 : 144*4096 ≤ t^2 := by nlinarith
    have hsmall : (12*t)^2 ≤ x/(4096*t^12) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        (12*t)^2*(4096*t^12) = (144*4096)*t^14 := by ring
        _ ≤ t^2*t^14 := mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = t^16 := by ring
        _ ≤ x := hx
    have hlarge : (12*t*(x/t^48))^2 ≤ x/(4096*t^12) := by
      have hh : (144*4096)*t^14*x ≤ t^96 := by
        calc
          _ ≤ t^2*t^14*t^64 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right ht2 (by positivity))
              hu' hx0.le (by positivity)
          _ = t^80 := by ring
          _ ≤ t^96 := pow_le_pow_right₀ ht1 (by omega)
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = (144*4096*t^14*x) * (x/(t^48)^2) := by ring
        _ ≤ t^96*(x/(t^48)^2) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = x := by
          rw [show t^96 = (t^48)^2 by ring]
          field_simp
    by_cases hy : x/t^48 ≤ 1
    · have he : (2*b+1)*2*t ≤ 12*t := by
        have hcoeff : (2*b+1)*2 ≤ 12 := by linarith
        exact mul_le_mul_of_nonneg_right hcoeff ht0.le
      exact ((sq_le_sq₀ (by positivity) (by positivity)).2 he).trans hsmall
    · have he : (2*b+1)*2*t ≤ 12*t*(x/t^48) := by
        have hcoeff : (2*b+1)*2 ≤ 12*(x/t^48) := by linarith
        convert mul_le_mul_of_nonneg_right hcoeff ht0.le using 1
        ring
      exact ((sq_le_sq₀ (by positivity) (by positivity)).2 he).trans hlarge

private abbrev Parameters (T : Nat) :=
  Fin (4*T^256) × Fin (T^64) × Fin (T^256)

private def valid (T : Nat) (e : Parameters T) : Prop :=
  T^16 ≤ (e.2.1 : Nat) ∧ (e.2.1 : Nat) ≤ (e.2.2 : Nat) ∧
    (e.2.2 : Nat) ≤ (e.2.1 : Nat)^4

private instance (T : Nat) (e : Parameters T) : Decidable (valid T e) := by
  unfold valid
  infer_instance

private theorem choice_at_scale (old : Word) (T : Nat) (hT : 2048 ≤ T)
    (hp : 0 < 4*T^256) :
    ∃ f : Circle (4*T^256), ∀ a d k : Nat,
      a < 4*T^256 → T^16 ≤ d → d < T^64 → d ≤ k → k ≤ d^4 →
      ¬near (assignment old (T^12) (4*T^256) hp f) a d k (d/T^48+1) := by
  classical
  let P := 4*T^256
  let events := (univ : Finset (Parameters T)).filter (valid T)
  let bad (e : Parameters T) := (univ : Finset (Circle P)).filter fun f =>
    near (assignment old (T^12) P hp f) e.1 e.2.1 e.2.2 ((e.2.1 : Nat)/T^48+1)
  let U := events.biUnion bad
  let t : ℝ := T
  let M : ℝ := Fintype.card (Circle P)
  have ht : (2048 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast hT
  have ht0 : 0 < t := by linarith
  have hM : 0 < M := by
    have h : 0 < Fintype.card (Circle P) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    dsimp [M]
    exact_mod_cast h
  have hevents : (events.card : ℝ) ≤ 4*t^576 := by
    have he : events.card ≤ Fintype.card (Parameters T) := card_le_univ _
    have hh : (Fintype.card (Parameters T) : ℝ) = 4*t^576 := by
      simp only [Parameters, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, t]
      ring
    rw [← hh]
    exact_mod_cast he
  have hbad (e : Parameters T) (he : e ∈ events) : ((bad e).card : ℝ) ≤ M*(1/t)^1024 := by
    have hv := (mem_filter.mp he).2
    obtain ⟨hl, hk, hu⟩ := hv
    have hdn := e.2.1.isLt
    have hkn := e.2.2.isLt
    have hpow : T^64 ≤ T^256 := Nat.pow_le_pow_right (by omega) (by omega)
    have hspan : (e.2.2 : Nat)+(e.2.1 : Nat) ≤ P := by dsimp [P]; omega
    exact bad_card old (T^12) P e.1 e.2.1 e.2.2 ((e.2.1 : Nat)/T^48+1) hp
      (by positivity) hk hspan (1/t) (by positivity)
      (fun c => (site_probability T (e.1 : Nat) e.2.1 hT hl hdn c).1)
      (fun c => (site_probability T (e.1 : Nat) e.2.1 hT hl hdn c).2)
  have htotal : (U.card : ℝ) < M := by
    calc
      (U.card : ℝ) ≤ (∑ e ∈ events, ((bad e).card : ℝ)) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (card_biUnion_le (s := events) (t := bad))
      _ ≤ ∑ e ∈ events, M*(1/t)^1024 := sum_le_sum hbad
      _ = (events.card : ℝ)*(M*(1/t)^1024) := by simp [sum_const, nsmul_eq_mul]
      _ ≤ (4*t^576)*(M*(1/t)^1024) := mul_le_mul_of_nonneg_right hevents (by positivity)
      _ < M := by
        have hpow : (4 : ℝ) < t^448 := by
          calc
            4 < t := by linarith
            _ = t^1 := (pow_one _).symm
            _ ≤ t^448 := pow_le_pow_right₀ (by linarith) (by omega)
        rw [one_div_pow, ← mul_div_assoc, ← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity)).2
        have he := mul_lt_mul_of_pos_right hpow (show 0 < M*t^576 by positivity)
        convert he using 1 <;> ring
  have hc : U.card < (univ : Finset (Circle P)).card := by
    rw [card_univ]
    dsimp [M] at htotal
    exact_mod_cast htotal
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨f, fun a d k ha hd hdu hdk hkd hn => hf ?_⟩
  have hku : k < T^256 := by
    calc
      k ≤ d^4 := hkd
      _ < (T^64)^4 := Nat.pow_lt_pow_left hdu (by omega)
      _ = _ := by ring
  let e : Parameters T := (⟨a,ha⟩,⟨d,hdu⟩,⟨k,hku⟩)
  exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hd,hdk,hkd⟩,
    mem_filter.mpr ⟨mem_univ _,hn⟩⟩

theorem extend_scale (old : Word) (T : Nat) (hT : 2048 ≤ T) (hdiv : 2048 ∣ T)
    (hold : ModPeriodic old (4*T^64)) :
    ∃ v : Word, ModPeriodic v (4*(T^4)^64) ∧
      (∀ t, ¬T^12 ∣ t → v t = old t) ∧
      ∀ w : Word, (∀ t, ¬(T^4)^12 ∣ t → w t = v t) →
        ∀ a d k, T^16 ≤ d → d < (T^4)^16 → d ≤ k → k ≤ d^4 →
          inventory w a d ≠ inventory w (a+k) d := by
  have hp : 0 < 4*T^256 := by positivity
  have hh : 0 < T^12 := by positivity
  have hH : 0 < T^48 := by positivity
  have he1 : (T^4)^64 = T^256 := by ring
  have he2 : (T^4)^12 = T^48 := by ring
  have he3 : (T^4)^16 = T^64 := by ring
  rw [he1, he2, he3]
  obtain ⟨f, hf⟩ := choice_at_scale old T hT hp
  let v := assignment old (T^12) (4*T^256) hp f
  have hP : ModPeriodic v (4*T^256) := by
    apply assignment_periodic hold
    · exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
    · apply dvd_trans (show 2048*T^12 ∣ T^13 by
        have h := Nat.mul_dvd_mul hdiv (dvd_refl (T^12))
        convert h using 1
        ring)
      exact (Nat.pow_dvd_pow T (by omega : 13 ≤ 256)).trans (dvd_mul_left _ _)
  have hzero (t : Nat) (ht : T^48 ∣ t) : v t = 0 := by
    apply assignment_reserved hh _ ht
    have h2 : 2 ∣ T := (show 2 ∣ 2048 by decide).trans hdiv
    exact (show 2*T^12 ∣ T^13 by
      have h := Nat.mul_dvd_mul h2 (dvd_refl (T^12))
      convert h using 1
      ring).trans (Nat.pow_dvd_pow _ (by omega))
  refine ⟨v, hP, fun _ ht => assignment_unchanged ht, ?_⟩
  intro w hagree a d k hd hu hk hku he
  let A := a%(4*T^256)
  have hn := hf A d k (Nat.mod_lt _ hp) hd hu hk hku
  apply hn
  intro c
  have h₁ := compare_inventory v w a d (T^48) hH hzero hagree c
  have h₂ := compare_inventory v w (a+k) d (T^48) hH hzero hagree c
  have hec := congrFun he c.succ
  have hleft : inventory v a d = inventory v A d := inventory_periodic hP a d
  have hright : inventory v (a+k) d = inventory v (A+k) d := by
    rw [inventory_periodic hP (a+k), inventory_periodic hP (A+k)]
    simp [A, Nat.mod_add_mod]
  rw [← hleft, ← hright]
  apply abs_le.mpr
  omega

end Saturation
