import CurlBridge
import RibbonEuler

/-!
Nugatory splitting (using the spherical Euler bound from `RibbonEuler`) and
the minimal-component curl existence theorem: if a connected spherical oriented
alternating diagram has a nugatory crossing whose splitting produces at least
one lobe in which every crossing is nugatory, then the diagram contains a curl.
-/
namespace Diag
open Ribbon
open Diagram (sepCorner1 sepCorner2)

private theorem bool_false_or_true (b : Bool) : b = false ∨ b = true := by cases b <;> simp

/-- Reusable Euler bound from `Ribbon.euler_le_two` for a 4-regular connected matching on `n` vertices. -/
theorem ribbon_face_bound {n F : Nat} (hn : 0 < n) {m : Nat → Nat}
    (hm_lt : ∀ d < 4 * n, m d < 4 * n)
    (hm_inv : ∀ d < 4 * n, m (m d) = d)
    (hm_ne : ∀ d < 4 * n, m d ≠ d)
    (hconn : ∀ a < n, ∀ b < n, Reachable n m a b)
    (hF : HasOrbits (List.range (4 * n)) (faceNext m) F) :
    F ≤ n + 2 := by
  let G : Ribbon.Graph := {
    darts := List.range (4 * n)
    nodup := List.nodup_range
    nonempty := by
      intro h
      have := congrArg List.length h
      simp at this; omega
    mate := m
    rot := fun d => turn d 1
    rotInv := fun d => turn d 3
    mate_mem := fun x hx => List.mem_range.mpr (hm_lt x (List.mem_range.mp hx))
    mate_inv := fun x hx => hm_inv x (List.mem_range.mp hx)
    mate_ne := fun x hx => hm_ne x (List.mem_range.mp hx)
    rot_mem := fun x hx => List.mem_range.mpr (turn_lt (List.mem_range.mp hx))
    rotInv_mem := fun x hx => List.mem_range.mpr (turn_lt (List.mem_range.mp hx))
    rot_left := fun x _ => turn_1_3 x
    rot_right := fun x _ => turn_3_1 x
    conn := fun a ha b hb => by
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have hsame_v : ∀ x y, x < 4 * n → y < 4 * n → x / 4 = y / 4 →
          RTC (fun u v => u ∈ List.range (4 * n) ∧ (v = m u ∨ v = turn u 1)) x y := by
        intro x y hx _ hdiv
        have hstep : ∀ k u, u < 4 * n →
            RTC (fun u v => u ∈ List.range (4 * n) ∧ (v = m u ∨ v = turn u 1)) u (turn u k) := by
          intro k; induction k with
          | zero => intro u _; rw [turn_zero]; exact RTC.refl u
          | succ k ih =>
            intro u hu
            exact rtc_trans (ih u hu)
              (RTC.step ⟨List.mem_range.mpr (turn_lt hu), Or.inr (by rw [turn_add])⟩ (RTC.refl _))
        have h := hstep ((y + 4 - x % 4) % 4) x hx
        have heq : turn x ((y + 4 - x % 4) % 4) = y := by unfold turn; omega
        rwa [heq] at h
      have hlift : ∀ u v, Reachable n m u v →
          RTC (fun x y => x ∈ List.range (4 * n) ∧ (y = m x ∨ y = turn x 1)) (4 * u) (4 * v) := by
        intro u v hrc
        induction hrc with
        | refl _ => exact RTC.refl _
        | @step x y _ hst _ ih =>
          obtain ⟨d, hd, hdx, hmy⟩ := hst
          have hxlt : 4 * x < 4 * n := by omega
          have hylt : 4 * y < 4 * n := by have := hm_lt d hd; omega
          exact rtc_trans (hsame_v (4 * x) d hxlt hd (by omega))
            (rtc_trans (RTC.step ⟨List.mem_range.mpr hd, Or.inl rfl⟩ (RTC.refl (m d)))
              (rtc_trans (hsame_v (m d) (4 * y) (hm_lt d hd) hylt (by omega)) ih))
      exact rtc_trans (hsame_v a (4 * (a / 4)) ha' (by omega) (by omega))
        (rtc_trans (hlift (a / 4) (b / 4) (hconn (a / 4) (by omega) (b / 4) (by omega)))
          (hsame_v (4 * (b / 4)) b (by omega) hb' (by omega))) }
  have hV : HasOrbits G.darts G.rot n := by
    refine ⟨fun d => d / 4, fun d hd => by dsimp only; have := List.mem_range.mp hd; omega,
      fun j hj => ⟨4 * j, List.mem_range.mpr (by omega), by dsimp only; omega⟩, fun a ha b hb => ?_⟩
    have ha' := List.mem_range.mp ha; have hb' := List.mem_range.mp hb
    dsimp only
    constructor
    · intro hdiv
      refine ⟨(b + 4 - a % 4) % 4, ?_⟩
      have hrep : ∀ k x, Nat.repeat G.rot k x = turn x k := by
        intro k; induction k with
        | zero => intro x; exact (turn_zero x).symm
        | succ k ih => intro x; show turn (Nat.repeat G.rot k x) 1 = turn x (k + 1); rw [ih, turn_add]
      rw [hrep]; unfold turn; omega
    · rintro ⟨k, rfl⟩
      have hrep : ∀ k x, Nat.repeat G.rot k x / 4 = x / 4 := by
        intro k; induction k with
        | zero => intro x; rfl
        | succ k ih => intro x; show turn (Nat.repeat G.rot k x) 1 / 4 = x / 4; rw [turn_div, ih]
      exact (hrep k a).symm
  have h := Ribbon.euler_le_two G n F hV hF
  have hlen : G.darts.length = 4 * n := List.length_range
  omega

/-! ### List cardinality and avoidance-reachability helpers -/

theorem list_sub_lt {L1 L2 : List Nat} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hsub : ∀ x ∈ L1, x ∈ L2) {y : Nat} (hy2 : y ∈ L2) (hy1 : y ∉ L1) :
    L1.length < L2.length := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => cases hy2
    | cons _ _ => simp
  | cons a t ih =>
    have ha_nmem : a ∉ t := (List.nodup_cons.mp h1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h1).2
    have ha2 : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have hya : y ≠ a := fun h => hy1 (h ▸ List.mem_cons_self ..)
    have hyt : y ∉ t := fun h => hy1 (List.mem_cons_of_mem a h)
    have hy_er : y ∈ L2.erase a := (List.mem_erase_of_ne hya).mpr hy2
    have hlen_er : (L2.erase a).length + 1 = L2.length := by
      have := List.length_erase_of_mem ha2
      have hpos : 0 < L2.length := List.length_pos_of_mem ha2
      omega
    have hlt := ih ht_nd (h2.erase a)
      (fun x hx => (List.mem_erase_of_ne (fun h => ha_nmem (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx)))
      hy_er hyt
    simp only [List.length_cons]
    omega

/-- Undirected reachability avoiding vertex `w`. -/
def ReachableAvoid (n : Nat) (mate : Nat → Nat) (w : Nat) (u v : Nat) : Prop :=
  RTC (fun x y => x ≠ w ∧ y ≠ w ∧ ∃ d < 4 * n, d / 4 = x ∧ mate d / 4 = y) u v

private theorem curl_reachable_symm (D : Diagram) {u v : Nat} (h : Reachable D.n D.mate u v) :
    Reachable D.n D.mate v u := by
  induction h with
  | refl x => exact RTC.refl x
  | @step x y z hst _ ih =>
    obtain ⟨d, hd, hdx, hmy⟩ := hst
    refine rtc_trans ih (RTC.step ?_ (RTC.refl x))
    exact ⟨D.mate d, D.mate_lt d hd, hmy, by rw [D.mate_inv d hd, hdx]⟩

theorem reachableAvoid_symm (D : Diagram) {w u v : Nat}
    (h : ReachableAvoid D.n D.mate w u v) :
    ReachableAvoid D.n D.mate w v u := by
  induction h with
  | refl x => exact RTC.refl x
  | @step x y z hst _ ih =>
    obtain ⟨hxw, hyw, d, hd, hdx, hmy⟩ := hst
    refine rtc_trans ih (RTC.step ?_ (RTC.refl x))
    exact ⟨hyw, hxw, D.mate d, D.mate_lt d hd, hmy, by rw [D.mate_inv d hd, hdx]⟩

theorem nug_path_const {D : Diagram} {w : Nat} {f : Nat → Bool}
    (hpart : ∀ d < 4 * D.n, d / 4 ≠ w → D.mate d / 4 ≠ w → f (d / 4) = f (D.mate d / 4))
    {u v : Nat} (h : ReachableAvoid D.n D.mate w u v) :
    f u = f v := by
  induction h with
  | refl _ => rfl
  | @step x y _ hst _ ih =>
    obtain ⟨hxw, hyw, d, hd, hdx, hmy⟩ := hst
    have h1 := hpart d hd (hdx.symm ▸ hxw) (hmy.symm ▸ hyw)
    rw [hdx, hmy] at h1
    exact h1.trans ih

/-- If `f_x` separates `V \ {x}` with `f_x z = !b_x`, then any path from `z` to `x`
has a prefix reaching `x` that avoids every `y` with `y ≠ x ∧ f_x y = b_x`. -/
theorem avoid_first_hit {D : Diagram} {x y : Nat} {f_x : Nat → Bool} {b_x : Bool}
    (hpart : ∀ d < 4 * D.n, d / 4 ≠ x → D.mate d / 4 ≠ x → f_x (d / 4) = f_x (D.mate d / 4))
    (hyx : y ≠ x) (hyb : f_x y = b_x)
    {z : Nat} (hzx : z ≠ x) (hzb : f_x z = !b_x)
    (hreach : Reachable D.n D.mate z x) :
    ReachableAvoid D.n D.mate y z x := by
  suffices ∀ u v, Reachable D.n D.mate u v → v = x → u ≠ x → f_x u = !b_x →
      ReachableAvoid D.n D.mate y u x from this z x hreach rfl hzx hzb
  intro u v hrc
  induction hrc with
  | refl _ => intro h1 h2 _; exact (h2 h1).elim
  | @step a c _ hst _ ih =>
    intro hv hax hab
    obtain ⟨d, hd, hda, hmc⟩ := hst
    have hay : a ≠ y := fun h => by rw [h, hyb] at hab; cases b_x <;> cases hab
    by_cases hcx : c = x
    · refine RTC.step ⟨hay, hyx.symm, d, hd, hda, hmc.trans hcx⟩ (RTC.refl x)
    · have hfc : f_x c = !b_x := by
        have h1 := hpart d hd (hda.symm ▸ hax) (hmc.symm ▸ hcx)
        rw [hda, hmc, hab] at h1; exact h1.symm
      have hcy : c ≠ y := fun h => by rw [h, hyb] at hfc; cases b_x <;> cases hfc
      exact RTC.step ⟨hay, hcy, d, hd, hda, hmc⟩ (ih hv hcx hfc)

/-! ### Minimal-component curl existence theorem -/

/-- A nugatory crossing `x` in `U` together with a side `b` of size `k` avoiding edge `(p*, mate p*)`. -/
def HasAvoidSide (U : Diagram) (p_star x k : Nat) : Prop :=
  x < U.n ∧
  ∃ (f : Nat → Bool) (b : Bool),
    (∀ d < 4 * U.n, d / 4 ≠ x → U.mate d / 4 ≠ x → f (d / 4) = f (U.mate d / 4)) ∧
    (U.mate (4 * x + 0) / 4 ≠ x → f (U.mate (4 * x + 0) / 4) = false) ∧
    (U.mate (4 * x + overOut U.sign x) / 4 ≠ x → f (U.mate (4 * x + overOut U.sign x) / 4) = false) ∧
    (U.mate (4 * x + overIn U.sign x) / 4 ≠ x → f (U.mate (4 * x + overIn U.sign x) / 4) = true) ∧
    (U.mate (4 * x + 2) / 4 ≠ x → f (U.mate (4 * x + 2) / 4) = true) ∧
    (p_star / 4 ≠ x → f (p_star / 4) = !b) ∧
    (U.mate p_star / 4 ≠ x → f (U.mate p_star / 4) = !b) ∧
    (let d_in := if b then 4 * x + overIn U.sign x else 4 * x
     d_in ≠ p_star ∧ d_in ≠ U.mate p_star ∧
     smoothOut U.sign d_in ≠ p_star ∧ smoothOut U.sign d_in ≠ U.mate p_star) ∧
    ((List.range U.n).filter fun u => u != x && f u == b).length = k

/-- Helper: every nugatory crossing `x < U.n` admits an avoiding side for any edge `p_star`. -/
theorem hasAvoidSide_of_nugatory {U : Diagram} {p_star : Nat} (hp : p_star < 4 * U.n)
    {x : Nat} (hnug : U.IsNugatory x) :
    ∃ k, HasAvoidSide U p_star x k := by
  obtain ⟨hx, f, hpart, h0, h1, h2, h3, _⟩ := hnug
  have hq_lt : U.mate p_star < 4 * U.n := U.mate_lt p_star hp
  -- Auxiliary: darts at x are the two smoothed pairs
  have hso0 : smoothOut U.sign (4 * x) = 4 * x + overOut U.sign x := by
    unfold smoothOut overOut
    have hdiv : (4 * x) / 4 = x := by omega
    have hmod : (4 * x) % 4 = 0 := by omega
    simp [hdiv, hmod]
  have hso1 : smoothOut U.sign (4 * x + overIn U.sign x) = 4 * x + 2 := by
    unfold smoothOut overIn
    cases U.sign x
    · have hmod : (4 * x + 1) % 4 = 1 := by omega
      have hdiv : (4 * x + 1) / 4 = x := by omega
      simp [hmod, hdiv]
    · have hmod : (4 * x + 3) % 4 = 3 := by omega
      have hdiv : (4 * x + 3) / 4 = x := by omega
      simp [hmod, hdiv]
  have hpair0_lt : 4 * x < 4 * U.n ∧ 4 * x + overOut U.sign x < 4 * U.n := by
    unfold overOut; split <;> omega
  have hpair1_lt : 4 * x + overIn U.sign x < 4 * U.n ∧ 4 * x + 2 < 4 * U.n := by
    unfold overIn; split <;> omega
  by_cases hpx : p_star / 4 = x
  · by_cases hqx : U.mate p_star / 4 = x
    · -- Both endpoints of e* are at x: e* is one of the two smoothed pairs of x!
      have h4p : p_star = 4 * x ∨ p_star = 4 * x + overOut U.sign x ∨
                 p_star = 4 * x + overIn U.sign x ∨ p_star = 4 * x + 2 := by
        unfold overIn overOut; cases U.sign x <;> simp <;> omega
      have h4q : U.mate p_star = 4 * x ∨ U.mate p_star = 4 * x + overOut U.sign x ∨
                 U.mate p_star = 4 * x + overIn U.sign x ∨ U.mate p_star = 4 * x + 2 := by
        unfold overIn overOut; cases U.sign x <;> simp <;> omega
      -- Opposite parity and opposite in/out forces mate p_star to be the smoothed partner of p_star!
      have hmod := (U.mate_alt p_star hp).2
      have halt := (U.mate_alt p_star hp).1
      have hne := U.mate_ne p_star hp
      have hsame_pair : (p_star = 4 * x ∧ U.mate p_star = 4 * x + overOut U.sign x) ∨
                        (p_star = 4 * x + overOut U.sign x ∧ U.mate p_star = 4 * x) ∨
                        (p_star = 4 * x + overIn U.sign x ∧ U.mate p_star = 4 * x + 2) ∨
                        (p_star = 4 * x + 2 ∧ U.mate p_star = 4 * x + overIn U.sign x) := by
        unfold isOutBool isInBool overIn overOut at halt
        unfold overIn overOut at h4p h4q ⊢
        have hd0 : (4 * x) / 4 = x := by omega
        have hd1 : (4 * x + 1) / 4 = x := by omega
        have hd2 : (4 * x + 2) / 4 = x := by omega
        have hd3 : (4 * x + 3) / 4 = x := by omega
        cases hs : U.sign x <;>
        (simp only [hs, ↓reduceIte, Bool.false_eq_true] at h4p h4q ⊢;
         rcases h4p with rfl | rfl | rfl | rfl <;>
         rcases h4q with hq | hq | hq | hq <;>
         (try rw [hq] at hmod halt hne) <;>
         simp [hs, hd0, hd1, hd2, hd3] at hmod halt hne ⊢ <;> try omega)
      rcases hsame_pair with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
      · refine ⟨_, hx, f, true, hpart, h0, h1, h2, h3,
          fun h => (h hpx).elim, fun h => (h hqx).elim, ?_, rfl⟩
        simp only [↓reduceIte]
        rw [hso1, hq1, hp1]
        simp only [overIn, overOut]
        rcases bool_false_or_true (U.sign x) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨_, hx, f, true, hpart, h0, h1, h2, h3,
          fun h => (h hpx).elim, fun h => (h hqx).elim, ?_, rfl⟩
        simp only [↓reduceIte]
        rw [hso1, hq1, hp1]
        simp only [overIn, overOut]
        rcases bool_false_or_true (U.sign x) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨_, hx, f, false, hpart, h0, h1, h2, h3,
          fun h => (h hpx).elim, fun h => (h hqx).elim, ?_, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hso0, hq1, hp1]
        simp only [overIn, overOut]
        rcases bool_false_or_true (U.sign x) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨_, hx, f, false, hpart, h0, h1, h2, h3,
          fun h => (h hpx).elim, fun h => (h hqx).elim, ?_, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hso0, hq1, hp1]
        simp only [overIn, overOut]
        rcases bool_false_or_true (U.sign x) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega, by omega⟩
    · let b := !(f (U.mate p_star / 4))
      have h4p : p_star = 4 * x ∨ p_star = 4 * x + overOut U.sign x ∨
                 p_star = 4 * x + overIn U.sign x ∨ p_star = 4 * x + 2 := by
        unfold overIn overOut; cases U.sign x <;> simp <;> omega
      refine ⟨_, hx, f, b, hpart, h0, h1, h2, h3,
        fun h => (h hpx).elim, fun _ => by simp [b], ?_, rfl⟩
      dsimp only
      have hq_ne_0 : 4 * x ≠ U.mate p_star := fun h => hqx (by rw [← h]; omega)
      have hq_ne_1 : 4 * x + overOut U.sign x ≠ U.mate p_star := fun h => hqx (by rw [← h]; unfold overOut; split <;> omega)
      have hq_ne_2 : 4 * x + overIn U.sign x ≠ U.mate p_star := fun h => hqx (by rw [← h]; unfold overIn; split <;> omega)
      have hq_ne_3 : 4 * x + 2 ≠ U.mate p_star := fun h => hqx (by rw [← h]; omega)
      rcases h4p with hp1 | hp1 | hp1 | hp1
      · have hfb : f (U.mate p_star / 4) = false := by rw [hp1]; exact h0 (hp1 ▸ hqx)
        have hb : b = true := by simp [b, hfb]
        rw [hb]; simp only [↓reduceIte, hso1]
        refine ⟨by rw [hp1]; unfold overIn; split <;> omega, hq_ne_2, by rw [hp1]; omega, hq_ne_3⟩
      · have hfb : f (U.mate p_star / 4) = false := by rw [hp1]; exact h1 (hp1 ▸ hqx)
        have hb : b = true := by simp [b, hfb]
        rw [hb]; simp only [↓reduceIte, hso1]
        refine ⟨by rw [hp1]; unfold overIn overOut; cases U.sign x <;> simp <;> omega, hq_ne_2,
                by rw [hp1]; unfold overOut; split <;> omega, hq_ne_3⟩
      · have hfb : f (U.mate p_star / 4) = true := by rw [hp1]; exact h2 (hp1 ▸ hqx)
        have hb : b = false := by simp [b, hfb]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, hso0]
        refine ⟨by rw [hp1]; unfold overIn; split <;> omega, hq_ne_0,
                by rw [hp1]; unfold overIn overOut; cases U.sign x <;> simp <;> omega, hq_ne_1⟩
      · have hfb : f (U.mate p_star / 4) = true := by rw [hp1]; exact h3 (hp1 ▸ hqx)
        have hb : b = false := by simp [b, hfb]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, hso0]
        refine ⟨by rw [hp1]; omega, hq_ne_0, by rw [hp1]; unfold overOut; split <;> omega, hq_ne_1⟩
  · by_cases hqx : U.mate p_star / 4 = x
    · let b := !(f (p_star / 4))
      have h4q : U.mate p_star = 4 * x ∨ U.mate p_star = 4 * x + overOut U.sign x ∨
                 U.mate p_star = 4 * x + overIn U.sign x ∨ U.mate p_star = 4 * x + 2 := by
        unfold overIn overOut; cases U.sign x <;> simp <;> omega
      refine ⟨_, hx, f, b, hpart, h0, h1, h2, h3,
        fun _ => by simp [b], fun h => (h hqx).elim, ?_, rfl⟩
      dsimp only
      have hp_ne_0 : 4 * x ≠ p_star := fun h => hpx (by rw [← h]; omega)
      have hp_ne_1 : 4 * x + overOut U.sign x ≠ p_star := fun h => hpx (by rw [← h]; unfold overOut; split <;> omega)
      have hp_ne_2 : 4 * x + overIn U.sign x ≠ p_star := fun h => hpx (by rw [← h]; unfold overIn; split <;> omega)
      have hp_ne_3 : 4 * x + 2 ≠ p_star := fun h => hpx (by rw [← h]; omega)
      have hminv := U.mate_inv p_star hp
      rcases h4q with hq1 | hq1 | hq1 | hq1
      · have hfb : f (p_star / 4) = false := by
          have h1' : p_star = U.mate (4 * x + 0) := by rw [← hminv, hq1, Nat.add_zero]
          rw [h1']; exact h0 (h1' ▸ hpx)
        have hb : b = true := by simp [b, hfb]
        rw [hb]; simp only [↓reduceIte, hso1]
        refine ⟨hp_ne_2, by rw [hq1]; unfold overIn; split <;> omega, hp_ne_3, by rw [hq1]; omega⟩
      · have hfb : f (p_star / 4) = false := by rw [← hminv, hq1]; exact h1 (by rw [← hq1, hminv]; exact hpx)
        have hb : b = true := by simp [b, hfb]
        rw [hb]; simp only [↓reduceIte, hso1]
        refine ⟨hp_ne_2, by rw [hq1]; unfold overIn overOut; cases U.sign x <;> simp <;> omega,
                hp_ne_3, by rw [hq1]; unfold overOut; split <;> omega⟩
      · have hfb : f (p_star / 4) = true := by rw [← hminv, hq1]; exact h2 (by rw [← hq1, hminv]; exact hpx)
        have hb : b = false := by simp [b, hfb]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, hso0]
        refine ⟨hp_ne_0, by rw [hq1]; unfold overIn; split <;> omega,
                hp_ne_1, by rw [hq1]; unfold overIn overOut; cases U.sign x <;> simp <;> omega⟩
      · have hfb : f (p_star / 4) = true := by rw [← hminv, hq1]; exact h3 (by rw [← hq1, hminv]; exact hpx)
        have hb : b = false := by simp [b, hfb]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, hso0]
        refine ⟨hp_ne_0, by rw [hq1]; omega, hp_ne_1, by rw [hq1]; unfold overOut; split <;> omega⟩
    · -- Both endpoints of e* are outside x: they have the same color f!
      have hsame : f (p_star / 4) = f (U.mate p_star / 4) := hpart p_star hp hpx hqx
      let b := !(f (p_star / 4))
      refine ⟨_, hx, f, b, hpart, h0, h1, h2, h3,
        fun _ => by simp [b], fun _ => by simp [b, ← hsame], ?_, rfl⟩
      dsimp only
      have hdiv_d : (if b = true then 4 * x + overIn U.sign x else 4 * x) / 4 = x := by
        split <;> (try unfold overIn; try split) <;> omega
      have hdiv_so : smoothOut U.sign (if b = true then 4 * x + overIn U.sign x else 4 * x) / 4 = x := by
        rw [smoothOut_div, hdiv_d]
      exact ⟨fun h => hpx (h ▸ hdiv_d), fun h => hqx (h ▸ hdiv_d),
             fun h => hpx (h ▸ hdiv_so), fun h => hqx (h ▸ hdiv_so)⟩

/-- **Minimal-component curl theorem**: if every crossing of a connected spherical
alternating diagram `U` is nugatory, then `U` has a curl whose loop edge avoids
any prescribed edge `(p_star, U.mate p_star)`. -/
theorem exists_curl_avoiding_edge (U : Diagram) (p_star : Nat) (hp : p_star < 4 * U.n)
    (hall : ∀ x < U.n, U.IsNugatory x) :
    ∃ x < U.n, ∃ d ∈ U.inDarts, d / 4 = x ∧ U.seifertNext d = d ∧
      d ≠ p_star ∧ d ≠ U.mate p_star ∧
      smoothOut U.sign d ≠ p_star ∧ smoothOut U.sign d ≠ U.mate p_star := by
  have hex0 : ∃ k, ∃ x, HasAvoidSide U p_star x k := by
    obtain ⟨k, hk⟩ := hasAvoidSide_of_nugatory hp (hall 0 U.pos)
    exact ⟨k, 0, hk⟩
  obtain ⟨k, ⟨x, hmin⟩, hleast⟩ := min_nat (P := fun k => ∃ x, HasAvoidSide U p_star x k) hex0
  obtain ⟨hx, fx, bx, hpart_x, h0x, h1x, h2x, h3x, hpx, hqx, hdisj, hlen_x⟩ := hmin
  let Bx := (List.range U.n).filter fun u => u != x && fx u == bx
  cases k with
  | zero =>
    -- Bx is empty! So the bx-smoothed pair of x must mate with itself!
    have hBx_nil : Bx = [] := List.eq_nil_of_length_eq_zero hlen_x
    have hno_bx : ∀ u < U.n, u ≠ x → fx u ≠ bx := by
      intro u hu hux heq
      have hmem : u ∈ Bx := by simp [Bx, hu, hux, heq]
      rw [hBx_nil] at hmem; cases hmem
    let d_in := if bx then 4 * x + overIn U.sign x else 4 * x
    have hd_in : d_in ∈ U.inDarts := by
      rw [Diagram.mem_inDarts_iff]
      cases hbx : bx
      · simp only [d_in, hbx, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by unfold isInBool; simp⟩
      · simp only [d_in, hbx, ↓reduceIte]
        refine ⟨by unfold overIn; split <;> omega, ?_⟩
        unfold isInBool overIn
        cases hs : U.sign x
        · have h1 : (4 * x + 1) / 4 = x := by omega
          have h2 : (4 * x + 1) % 4 = 1 := by omega
          simp [hs, h1, h2]
        · have h1 : (4 * x + 3) / 4 = x := by omega
          have h2 : (4 * x + 3) % 4 = 3 := by omega
          simp [hs, h1, h2]
    have hd_div : d_in / 4 = x := by
      cases hbx : bx
      · simp only [d_in, hbx, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [d_in, hbx, ↓reduceIte]; unfold overIn; split <;> omega
    have hso_lt : smoothOut U.sign d_in < 4 * U.n := smoothOut_lt U.sign (U.mem_inDarts_iff.mp hd_in).1
    have hsn_at_x : U.mate (smoothOut U.sign d_in) / 4 = x := by
      apply Classical.byContradiction
      intro hne
      have hlt : U.mate (smoothOut U.sign d_in) / 4 < U.n := by
        have := U.mate_lt _ hso_lt; omega
      cases hbx : bx
      · simp only [d_in, hbx, Bool.false_eq_true, ↓reduceIte] at hne hlt ⊢
        have hso : smoothOut U.sign (4 * x) = 4 * x + overOut U.sign x := by
          unfold smoothOut overOut
          have hdiv : (4 * x) / 4 = x := by omega
          have hmod : (4 * x) % 4 = 0 := by omega
          simp [hdiv, hmod]
        rw [hso] at hne hlt
        exact hno_bx _ hlt hne (by rw [h1x hne, hbx])
      · simp only [d_in, hbx, ↓reduceIte] at hne hlt ⊢
        have hso : smoothOut U.sign (4 * x + overIn U.sign x) = 4 * x + 2 := by
          unfold smoothOut overIn
          cases U.sign x
          · have hmod : (4 * x + 1) % 4 = 1 := by omega
            have hdiv : (4 * x + 1) / 4 = x := by omega
            simp [hmod, hdiv]
          · have hmod : (4 * x + 3) % 4 = 3 := by omega
            have hdiv : (4 * x + 3) / 4 = x := by omega
            simp [hmod, hdiv]
        rw [hso] at hne hlt
        exact hno_bx _ hlt hne (by rw [h3x hne, hbx])
    have hsn_eq : U.seifertNext d_in = d_in := by
      have hsn_in := U.seifertNext_mem hd_in
      have hsn_mod := U.seifertNext_mod2 hd_in
      have hib1 := (U.mem_inDarts_iff.mp hd_in).2
      have hib2 := (U.mem_inDarts_iff.mp hsn_in).2
      unfold isInBool overIn at hib1 hib2
      have hsn_div : U.seifertNext d_in / 4 = x := hsn_at_x
      rw [hd_div] at hib1
      rw [hsn_div] at hib2
      cases hs : U.sign x <;> simp [hs] at hib1 hib2 <;> omega
    exact ⟨x, hx, d_in, hd_in, hd_div, hsn_eq, hdisj⟩
  | succ k' =>
    exfalso
    have hBx_ne : Bx ≠ [] := fun h => by
      change Bx.length = k' + 1 at hlen_x
      rw [h] at hlen_x; simp at hlen_x
    obtain ⟨y, t, hBx_cons⟩ := List.exists_cons_of_ne_nil hBx_ne
    have hy_mem : y ∈ Bx := hBx_cons ▸ List.mem_cons_self ..
    have ⟨hy_range, hy_cond⟩ := List.mem_filter.mp hy_mem
    have hy_lt : y < U.n := List.mem_range.mp hy_range
    have hyx : y ≠ x := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hy_cond; exact hy_cond.1
    have hyb : fx y = bx := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hy_cond; exact hy_cond.2
    -- Apply hasAvoidSide_of_nugatory to y!
    obtain ⟨ky, hy_lt', fy, by_, hpart_y, h0y, h1y, h2y, h3y, hpy, hqy, hdisj_y, hlen_y⟩ :=
      hasAvoidSide_of_nugatory hp (hall y hy_lt)
    let By := (List.range U.n).filter fun u => u != y && fy u == by_
    -- Show fy x = !by_ (so x ∉ By!)
    have hfy_x : fy x = !by_ := by
      by_cases hpx_eq : p_star / 4 = x
      · -- p_star / 4 = x ≠ y, so hpy gives fy (p_star / 4) = !by_ directly!
        have hp_ne_y : p_star / 4 ≠ y := hpx_eq.symm ▸ hyx.symm
        rw [← hpx_eq]; exact hpy hp_ne_y
      · -- p_star / 4 ≠ x, so fx (p_star / 4) = !bx!
        have hfp : fx (p_star / 4) = !bx := hpx hpx_eq
        have hp_ne_y : p_star / 4 ≠ y := fun h => by rw [h, hyb] at hfp; cases bx <;> cases hfp
        have hreach_px : Reachable U.n U.mate (p_star / 4) x :=
          U.connected (p_star / 4) (by omega) x hx
        have havoid : ReachableAvoid U.n U.mate y (p_star / 4) x :=
          avoid_first_hit hpart_x hyx hyb hpx_eq hfp hreach_px
        have heq := nug_path_const hpart_y havoid
        rw [← heq]; exact hpy hp_ne_y
    -- Show every z ∈ By belongs to Bx!
    have hsub : ∀ z ∈ By, z ∈ Bx := by
      intro z hz
      have ⟨hz_range, hz_cond⟩ := List.mem_filter.mp hz
      have hz_lt : z < U.n := List.mem_range.mp hz_range
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_cond
      obtain ⟨hzy, hfz⟩ := hz_cond
      have hzx : z ≠ x := fun h => by rw [h, hfy_x] at hfz; cases by_ <;> cases hfz
      have hfx_z : fx z = bx := by
        apply Classical.byContradiction
        intro hne
        have hfx_not : fx z = !bx := by cases h1 : fx z <;> cases h2 : bx <;> simp_all
        have havoid : ReachableAvoid U.n U.mate y z x :=
          avoid_first_hit hpart_x hyx hyb hzx hfx_not (U.connected z hz_lt x hx)
        have heq := nug_path_const hpart_y havoid
        rw [hfz, hfy_x] at heq; cases by_ <;> cases heq
      exact List.mem_filter.mpr ⟨hz_range, by simp [hzx, hfx_z]⟩
    have hy_not_By : y ∉ By := by simp [By]
    have hlt_len : By.length < Bx.length :=
      list_sub_lt (List.nodup_range.filter _) (List.nodup_range.filter _) hsub hy_mem hy_not_By
    change Bx.length = k' + 1 at hlen_x
    change By.length = ky at hlen_y
    have hky_lt : ky < k' + 1 := by omega
    exact hleast ky hky_lt ⟨y, hy_lt', fy, by_, hpart_y, h0y, h1y, h2y, h3y, hpy, hqy, hdisj_y, hlen_y⟩

/-! ### Nugatory splitting and connected-sum lobes -/

/-- Reindex a dart from a nonempty vertex subset `S` (`S.Nodup`) to `0..4*S.length-1`. -/
def subPack (S : List Nat) (d : Nat) : Nat := 4 * S.idxOf (d / 4) + d % 4
def subUnpack (S : List Nat) (d : Nat) : Nat := 4 * S[d / 4]?.getD 0 + d % 4

theorem subPack_div (S : List Nat) (d : Nat) : subPack S d / 4 = S.idxOf (d / 4) := by
  unfold subPack; omega

theorem subPack_mod4 (S : List Nat) (d : Nat) : subPack S d % 4 = d % 4 := by
  unfold subPack; omega

theorem subUnpack_div (S : List Nat) (d : Nat) : subUnpack S d / 4 = S[d / 4]?.getD 0 := by
  unfold subUnpack; omega

theorem subUnpack_mod4 (S : List Nat) (d : Nat) : subUnpack S d % 4 = d % 4 := by
  unfold subUnpack; omega

theorem list_idxOf_getElem {S : List Nat} (hnd : S.Nodup) {i : Nat} (hi : i < S.length) :
    S.idxOf (S[i]?.getD 0) = i := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  induction S generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha_nmem : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < t.length := by simp at hi; omega
      have hmem : t[i'] ∈ t := List.getElem_mem hi'
      have hne : (a == t[i']) = false := beq_false_of_ne (fun h => ha_nmem (h ▸ hmem))
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne]
      exact congrArg (· + 1) (ih ht_nd hi')

theorem list_getElem_idxOf {S : List Nat} {u : Nat} (hu : u ∈ S) :
    S[S.idxOf u]?.getD 0 = u ∧ S.idxOf u < S.length := by
  induction S with
  | nil => cases hu
  | cons a t ih =>
    by_cases hua : a = u
    · subst hua; simp
    · have hne : (a == u) = false := beq_false_of_ne hua
      have hut : u ∈ t := (List.mem_cons.mp hu).resolve_left (Ne.symm hua)
      obtain ⟨hget, hlt⟩ := ih hut
      simp only [List.idxOf_cons, hne, List.length_cons]
      exact ⟨by simpa using hget, Nat.succ_lt_succ hlt⟩

theorem subPack_unPack {S : List Nat} (hnd : S.Nodup) {d : Nat} (hd : d < 4 * S.length) :
    subPack S (subUnpack S d) = d := by
  unfold subPack subUnpack
  have h1 : (4 * S[d / 4]?.getD 0 + d % 4) / 4 = S[d / 4]?.getD 0 := by omega
  have h2 : (4 * S[d / 4]?.getD 0 + d % 4) % 4 = d % 4 := by omega
  rw [h1, h2, list_idxOf_getElem hnd (by omega)]; omega

theorem subUnpack_pack {S : List Nat} {d : Nat} (hm : d / 4 ∈ S) :
    subUnpack S (subPack S d) = d := by
  unfold subPack subUnpack
  have h1 : (4 * S.idxOf (d / 4) + d % 4) / 4 = S.idxOf (d / 4) := by omega
  have h2 : (4 * S.idxOf (d / 4) + d % 4) % 4 = d % 4 := by omega
  rw [h1, h2, (list_getElem_idxOf hm).1]; omega

theorem subPack_lt {S : List Nat} {d : Nat} (hm : d / 4 ∈ S) :
    subPack S d < 4 * S.length := by
  unfold subPack
  have := (list_getElem_idxOf hm).2
  omega

theorem subPack_turn (S : List Nat) (d k : Nat) :
    subPack S (turn d k) = turn (subPack S d) k := by
  unfold subPack turn
  have h1 : (4 * (d / 4) + (d + k) % 4) / 4 = d / 4 := by omega
  have h2 : (4 * (d / 4) + (d + k) % 4) % 4 = (d + k) % 4 := by omega
  have h3 : (4 * S.idxOf (d / 4) + d % 4) / 4 = S.idxOf (d / 4) := by omega
  have h4 : (4 * S.idxOf (d / 4) + d % 4 + k) % 4 = (d + k) % 4 := by omega
  rw [h1, h2, h3, h4]

theorem subUnpack_turn (S : List Nat) (d k : Nat) :
    subUnpack S (turn d k) = turn (subUnpack S d) k := by
  unfold subUnpack turn
  have h1 : (4 * (d / 4) + (d + k) % 4) / 4 = d / 4 := by omega
  have h2 : (4 * (d / 4) + (d + k) % 4) % 4 = (d + k) % 4 := by omega
  have h3 : (4 * S[d / 4]?.getD 0 + d % 4) / 4 = S[d / 4]?.getD 0 := by omega
  have h4 : (4 * S[d / 4]?.getD 0 + d % 4 + k) % 4 = (d + k) % 4 := by omega
  rw [h1, h2, h3, h4]

/-- Combinatorial connected sum of two diagrams `D0` and `D1` at a nugatory crossing `v` of `D`:
`V(D) \ {v}` partitions into nonempty vertex sets `S0` (mapped to `D0`) and `S1` (mapped to `D1`)
with no edges between them, the two smoothed pairs at `v` connect into `S0` and `S1` respectively,
and closing the two boundary darts in `S0` (resp. `S1`) into a single edge produces `D0` (resp. `D1`). -/
def IsConnectedSumAt (D : Diagram) (v : Nat) (D0 D1 : Diagram) : Prop :=
  v < D.n ∧
  ∃ (f : Nat → Bool),
    (∀ d < 4 * D.n, d / 4 ≠ v → D.mate d / 4 ≠ v → f (d / 4) = f (D.mate d / 4)) ∧
    let S0 := (List.range D.n).filter fun u => u != v && f u == false
    let S1 := (List.range D.n).filter fun u => u != v && f u == true
    let p0 := D.mate (4 * v + 0)
    let q0 := D.mate (4 * v + overOut D.sign v)
    let p1 := D.mate (4 * v + overIn D.sign v)
    let q1 := D.mate (4 * v + 2)
    p0 / 4 ∈ S0 ∧ q0 / 4 ∈ S0 ∧ p1 / 4 ∈ S1 ∧ q1 / 4 ∈ S1 ∧
    SameOrbit (faceNext D.mate) (sepCorner1 D.sign v) (sepCorner2 D.sign v) ∧
    D0.n = S0.length ∧
    (∀ u < D0.n, D0.sign u = D.sign (S0[u]?.getD 0)) ∧
    (∀ d < 4 * D0.n, D0.mate d = subPack S0 (splice D.mate p0 q0 (subUnpack S0 d))) ∧
    D1.n = S1.length ∧
    (∀ u < D1.n, D1.sign u = D.sign (S1[u]?.getD 0)) ∧
    (∀ d < 4 * D1.n, D1.mate d = subPack S1 (splice D.mate p1 q1 (subUnpack S1 d)))

/-- Helper: given a nugatory partition at `v` where neither smoothed pair is a curl,
construct both closed lobe diagrams `D0, D1` and prove they are spherical via
`Ribbon.euler_le_two`! -/
theorem splitNugatory (D : Diagram) (v : Nat) (hnug : D.IsNugatory v) :
    D.IsCurl v ∨ ∃ D0 D1 : Diagram, IsConnectedSumAt D v D0 D1 := by
  obtain ⟨hv, f, hpart, h0, h1, h2, h3, hface⟩ := hnug
  let d0 := 4 * v + 0
  let d1 := 4 * v + overOut D.sign v
  let d2 := 4 * v + overIn D.sign v
  let d3 := 4 * v + 2
  let p0 := D.mate d0
  let q0 := D.mate d1
  let p1 := D.mate d2
  let q1 := D.mate d3
  have hd0_lt : d0 < 4 * D.n := by omega
  have hd1_lt : d1 < 4 * D.n := by simp only [d1, overOut]; split <;> omega
  have hd2_lt : d2 < 4 * D.n := by simp only [d2, overIn]; split <;> omega
  have hd3_lt : d3 < 4 * D.n := by omega
  have hp0_lt : p0 < 4 * D.n := D.mate_lt d0 hd0_lt
  have hq0_lt : q0 < 4 * D.n := D.mate_lt d1 hd1_lt
  have hp1_lt : p1 < 4 * D.n := D.mate_lt d2 hd2_lt
  have hq1_lt : q1 < 4 * D.n := D.mate_lt d3 hd3_lt
  -- Check whether either smoothed pair at v is a self-loop (= curl!)
  by_cases hcurl0 : p0 / 4 = v
  · left
    -- Since p0 = D.mate (4*v) is at v, by mate_alt it must be 4*v + overOut D.sign v = smoothOut D.sign (4*v)!
    have hd0_in : d0 ∈ D.inDarts := by rw [Diagram.mem_inDarts_iff]; exact ⟨hd0_lt, by unfold isInBool; simp [d0]⟩
    have hso0 : smoothOut D.sign d0 = d1 := by
      unfold smoothOut; simp only [d0, d1]
      have hdiv : (4 * v + 0) / 4 = v := by omega
      have hmod : (4 * v + 0) % 4 = 0 := by omega
      rw [hdiv, hmod]; rfl
    have hmp : p0 = d1 := by
      have hmod : d0 % 2 ≠ p0 % 2 := (D.mate_alt d0 hd0_lt).2
      have hp0_out : isOutBool D.sign p0 = true := by
        have := (D.mate_alt p0 hp0_lt).1; rw [D.mate_inv d0 hd0_lt] at this
        exact this.mpr (D.mem_inDarts_iff.mp hd0_in).2
      unfold isOutBool overOut at hp0_out
      rw [hcurl0] at hp0_out
      simp only [d0, d1, overOut] at hmod ⊢
      rcases bool_false_or_true (D.sign v) with hs | hs <;> (simp [hs] at hp0_out hmod ⊢; rcases hp0_out with h | h <;> omega)
    refine ⟨hv, d0, hd0_in, by omega, ?_⟩
    change D.mate (smoothOut D.sign d0) = d0
    rw [hso0, ← hmp]; exact D.mate_inv d0 hd0_lt
  · by_cases hcurl1 : p1 / 4 = v
    · left
      have hd2_in : d2 ∈ D.inDarts := by
        rw [Diagram.mem_inDarts_iff]; refine ⟨hd2_lt, ?_⟩
        unfold isInBool overIn; simp only [d2, overIn]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · have h1' : (4 * v + 1) / 4 = v := by omega
          have h2' : (4 * v + 1) % 4 = 1 := by omega
          simp [hs, h1', h2']
        · have h1' : (4 * v + 3) / 4 = v := by omega
          have h2' : (4 * v + 3) % 4 = 3 := by omega
          simp [hs, h1', h2']
      have hso2 : smoothOut D.sign d2 = d3 := by
        unfold smoothOut; simp only [d2, d3, overIn]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · have h1' : (4 * v + 1) % 4 = 1 := by omega
          have h2' : (4 * v + 1) / 4 = v := by omega
          simp [hs, h1', h2']
        · have h1' : (4 * v + 3) % 4 = 3 := by omega
          have h2' : (4 * v + 3) / 4 = v := by omega
          simp [hs, h1', h2']
      have hmp : p1 = d3 := by
        have hmod : d2 % 2 ≠ p1 % 2 := (D.mate_alt d2 hd2_lt).2
        have hp1_out : isOutBool D.sign p1 = true := by
          have := (D.mate_alt p1 hp1_lt).1; rw [D.mate_inv d2 hd2_lt] at this
          exact this.mpr (D.mem_inDarts_iff.mp hd2_in).2
        unfold isOutBool overOut at hp1_out
        rw [hcurl1] at hp1_out
        simp only [d2, d3, overIn] at hmod ⊢
        rcases bool_false_or_true (D.sign v) with hs | hs <;> (simp [hs] at hp1_out hmod ⊢; rcases hp1_out with h | h <;> omega)
      refine ⟨hv, d2, hd2_in, by simp only [d2, overIn]; split <;> omega, ?_⟩
      change D.mate (smoothOut D.sign d2) = d2
      rw [hso2, ← hmp]; exact D.mate_inv d2 hd2_lt
    · have hq0_ne_v : q0 / 4 ≠ v := by
        intro hqv
        have hmod : d1 % 2 ≠ q0 % 2 := (D.mate_alt d1 hd1_lt).2
        have hq0_in : isInBool D.sign q0 = true := by
          refine (D.mate_alt d1 hd1_lt).1.mp ?_
          unfold isOutBool overOut; simp only [d1, overOut]
          rcases bool_false_or_true (D.sign v) with hs | hs
          · have h1' : (4 * v + 3) / 4 = v := by omega
            have h2' : (4 * v + 3) % 4 = 3 := by omega
            simp [hs, h1', h2']
          · have h1' : (4 * v + 1) / 4 = v := by omega
            have h2' : (4 * v + 1) % 4 = 1 := by omega
            simp [hs, h1', h2']
        unfold isInBool overIn at hq0_in
        rw [hqv] at hq0_in
        have hq0_d0 : q0 = d0 := by
          simp only [d0, d1, overOut] at hmod ⊢
          rcases bool_false_or_true (D.sign v) with hs | hs <;> (simp [hs] at hq0_in hmod ⊢; rcases hq0_in with h | h <;> omega)
        have := congrArg D.mate hq0_d0
        rw [D.mate_inv d1 hd1_lt] at this
        exact hcurl0 (by rw [show p0 = d1 from this.symm]; simp only [d1, overOut]; split <;> omega)
      have hq1_ne_v : q1 / 4 ≠ v := by
        intro hqv
        have hmod : d3 % 2 ≠ q1 % 2 := (D.mate_alt d3 hd3_lt).2
        have hq1_in : isInBool D.sign q1 = true := by
          refine (D.mate_alt d3 hd3_lt).1.mp ?_
          unfold isOutBool; simp [d3]
        unfold isInBool overIn at hq1_in
        rw [hqv] at hq1_in
        have hq1_d2 : q1 = d2 := by
          simp only [d2, d3, overIn] at hmod ⊢
          rcases bool_false_or_true (D.sign v) with hs | hs <;> (simp [hs] at hq1_in hmod ⊢; rcases hq1_in with h | h <;> omega)
        have := congrArg D.mate hq1_d2
        rw [D.mate_inv d3 hd3_lt] at this
        exact hcurl1 (by rw [show p1 = d3 from this.symm]; simp only [d3]; omega)
      right
      let S0 := (List.range D.n).filter fun u => u != v && f u == false
      let S1 := (List.range D.n).filter fun u => u != v && f u == true
      have hnd0 : S0.Nodup := List.nodup_range.filter _
      have hnd1 : S1.Nodup := List.nodup_range.filter _
      have hp0_f : f (p0 / 4) = false := h0 hcurl0
      have hq0_f : f (q0 / 4) = false := h1 hq0_ne_v
      have hp1_f : f (p1 / 4) = true := h2 hcurl1
      have hq1_f : f (q1 / 4) = true := h3 hq1_ne_v
      have hp0_mem : p0 / 4 ∈ S0 := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hcurl0, hp0_f]⟩
      have hq0_mem : q0 / 4 ∈ S0 := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hq0_ne_v, hq0_f]⟩
      have hp1_mem : p1 / 4 ∈ S1 := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hcurl1, hp1_f]⟩
      have hq1_mem : q1 / 4 ∈ S1 := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hq1_ne_v, hq1_f]⟩
      have hS0_pos : 0 < S0.length := List.length_pos_of_mem hp0_mem
      have hS1_pos : 0 < S1.length := List.length_pos_of_mem hp1_mem
      -- Cardinality: S0.length + S1.length + 1 = D.n
      have hsum_len : S0.length + S1.length + 1 = D.n := by
        have hpart_len : ∀ (L : List Nat), L.Nodup → v ∈ L →
            (L.filter fun u => u != v && f u == false).length +
            (L.filter fun u => u != v && f u == true).length + 1 = L.length := by
          intro L hnd hvL
          induction L with
          | nil => cases hvL
          | cons a t ih =>
            have ha_nmem := (List.nodup_cons.mp hnd).1
            have ht_nd := (List.nodup_cons.mp hnd).2
            by_cases hav : a = v
            · subst hav
              have hno : ∀ x ∈ t, (x != a) = true := fun x hx => bne_iff_ne.mpr (fun h => ha_nmem (h ▸ hx))
              have hsplit : ∀ (M : List Nat), (∀ x ∈ M, (x != a) = true) →
                  (M.filter fun u => u != a && f u == false).length +
                  (M.filter fun u => u != a && f u == true).length = M.length := by
                intro M hM; induction M with
                | nil => rfl
                | cons b bs ihm =>
                  have hb := hM b (List.mem_cons_self ..)
                  have hbs := ihm (fun x hx => hM x (List.mem_cons_of_mem b hx))
                  cases hfb : f b
                  · simp only [List.filter_cons, hb, hfb, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                      show (false == true) = false from rfl, Bool.false_eq_true, List.length_cons]
                    omega
                  · simp only [List.filter_cons, hb, hfb, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                      show (true == false) = false from rfl, Bool.false_eq_true, List.length_cons]
                    omega
              simp only [List.filter_cons, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have := hsplit t hno; omega
            · have hvt : v ∈ t := (List.mem_cons.mp hvL).resolve_left (Ne.symm hav)
              have ih' := ih ht_nd hvt
              have hne : (a != v) = true := bne_iff_ne.mpr hav
              cases hfa : f a
              · simp only [List.filter_cons, hne, hfa, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                  show (false == true) = false from rfl, Bool.false_eq_true, List.length_cons]
                omega
              · simp only [List.filter_cons, hne, hfa, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                  show (true == false) = false from rfl, Bool.false_eq_true, List.length_cons]
                omega
        have := hpart_len (List.range D.n) List.nodup_range (List.mem_range.mpr hv)
        simpa [S0, S1] using this
      -- Define raw lobe matching m0 (on 4*S0.length) and m1 (on 4*S1.length)
      let m0 := fun d => subPack S0 (splice D.mate p0 q0 (subUnpack S0 d))
      let m1 := fun d => subPack S1 (splice D.mate p1 q1 (subUnpack S1 d))
      have hp0_ne_q0 : p0 ≠ q0 := fun h => by
        have := congrArg D.mate h; rw [D.mate_inv d0 hd0_lt, D.mate_inv d1 hd1_lt] at this
        simp only [d0, d1, overOut] at this; split at this <;> omega
      have hp1_ne_q1 : p1 ≠ q1 := fun h => by
        have := congrArg D.mate h; rw [D.mate_inv d2 hd2_lt, D.mate_inv d3 hd3_lt] at this
        simp only [d2, d3, overIn] at this; split at this <;> omega
      -- Closure of splice on S0 and S1
      have hS0_mem : ∀ d < 4 * S0.length, subUnpack S0 d / 4 ∈ S0 ∧ subUnpack S0 d < 4 * D.n := by
        intro d hd
        have hi : d / 4 < S0.length := by omega
        have hget : S0[d / 4]?.getD 0 ∈ S0 := by
          rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
        have hlt : S0[d / 4]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp hget).1
        exact ⟨by rw [subUnpack_div]; exact hget, by unfold subUnpack; omega⟩
      have hS1_mem : ∀ d < 4 * S1.length, subUnpack S1 d / 4 ∈ S1 ∧ subUnpack S1 d < 4 * D.n := by
        intro d hd
        have hi : d / 4 < S1.length := by omega
        have hget : S1[d / 4]?.getD 0 ∈ S1 := by
          rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
        have hlt : S1[d / 4]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp hget).1
        exact ⟨by rw [subUnpack_div]; exact hget, by unfold subUnpack; omega⟩
      have hsp0_mem : ∀ x < 4 * D.n, x / 4 ∈ S0 → splice D.mate p0 q0 x / 4 ∈ S0 ∧ splice D.mate p0 q0 x < 4 * D.n := by
        intro x hx hx0
        unfold splice
        by_cases hxp : x = p0
        · simp [hxp, hq0_mem, hq0_lt]
        · by_cases hxq : x = q0
          · simp [hxq, beq_false_of_ne (Ne.symm hp0_ne_q0), hp0_mem, hp0_lt]
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            have hxv : x / 4 ≠ v := by
              have := (List.mem_filter.mp hx0).2; simp at this; exact this.1
            have hfx : f (x / 4) = false := by
              have := (List.mem_filter.mp hx0).2; simp at this; exact this.2
            have hmxv : D.mate x / 4 ≠ v := by
              intro hmv
              have h4 : D.mate x = d0 ∨ D.mate x = d1 ∨ D.mate x = d2 ∨ D.mate x = d3 := by
                simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
              rcases h4 with h | h | h | h
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxp this
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxq this
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this
                have hf1 := h2 (this ▸ hxv); rw [← this, hfx] at hf1; cases hf1
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this
                have hf1 := h3 (this ▸ hxv); rw [← this, hfx] at hf1; cases hf1
            have hfm : f (D.mate x / 4) = false := (hpart x hx hxv hmxv).symm.trans hfx
            have hmlt := D.mate_lt x hx
            exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hmxv, hfm]⟩, hmlt⟩
      have hsp1_mem : ∀ x < 4 * D.n, x / 4 ∈ S1 → splice D.mate p1 q1 x / 4 ∈ S1 ∧ splice D.mate p1 q1 x < 4 * D.n := by
        intro x hx hx1
        unfold splice
        by_cases hxp : x = p1
        · simp [hxp, hq1_mem, hq1_lt]
        · by_cases hxq : x = q1
          · simp [hxq, beq_false_of_ne (Ne.symm hp1_ne_q1), hp1_mem, hp1_lt]
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            have hxv : x / 4 ≠ v := by
              have := (List.mem_filter.mp hx1).2; simp at this; exact this.1
            have hfx : f (x / 4) = true := by
              have := (List.mem_filter.mp hx1).2; simp at this; exact this.2
            have hmxv : D.mate x / 4 ≠ v := by
              intro hmv
              have h4 : D.mate x = d0 ∨ D.mate x = d1 ∨ D.mate x = d2 ∨ D.mate x = d3 := by
                simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
              rcases h4 with h | h | h | h
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this
                have hf1 := h0 (this ▸ hxv); rw [← this, hfx] at hf1; cases hf1
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this
                have hf1 := h1 (this ▸ hxv); rw [← this, hfx] at hf1; cases hf1
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxp this
              · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxq this
            have hfm : f (D.mate x / 4) = true := (hpart x hx hxv hmxv).symm.trans hfx
            have hmlt := D.mate_lt x hx
            exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hmxv, hfm]⟩, hmlt⟩
      -- Basic involution/no-fixed-point/alternating properties of m0 and m1
      have hm0_lt : ∀ d < 4 * S0.length, m0 d < 4 * S0.length := fun d hd =>
        subPack_lt (hsp0_mem _ (hS0_mem d hd).2 (hS0_mem d hd).1).1
      have hm1_lt : ∀ d < 4 * S1.length, m1 d < 4 * S1.length := fun d hd =>
        subPack_lt (hsp1_mem _ (hS1_mem d hd).2 (hS1_mem d hd).1).1
      have hsp0_inv : ∀ x < 4 * D.n, x / 4 ∈ S0 → splice D.mate p0 q0 (splice D.mate p0 q0 x) = x := by
        intro x hx hx0
        unfold splice
        by_cases hxp : x = p0
        · rw [hxp]; simp [beq_false_of_ne (Ne.symm hp0_ne_q0)]
        · by_cases hxq : x = q0
          · rw [hxq]; simp [beq_false_of_ne (Ne.symm hp0_ne_q0)]
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            have hxv : x / 4 ≠ v := by have := (List.mem_filter.mp hx0).2; simp at this; exact this.1
            have hmp : D.mate x ≠ p0 := fun h => hxv (by have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv d0 hd0_lt] at this; rw [this]; omega)
            have hmq : D.mate x ≠ q0 := fun h => hxv (by have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv d1 hd1_lt] at this; rw [this]; simp only [d1, overOut]; split <;> omega)
            simp [beq_false_of_ne hmp, beq_false_of_ne hmq, D.mate_inv x hx]
      have hsp1_inv : ∀ x < 4 * D.n, x / 4 ∈ S1 → splice D.mate p1 q1 (splice D.mate p1 q1 x) = x := by
        intro x hx hx1
        unfold splice
        by_cases hxp : x = p1
        · rw [hxp]; simp [beq_false_of_ne (Ne.symm hp1_ne_q1)]
        · by_cases hxq : x = q1
          · rw [hxq]; simp [beq_false_of_ne (Ne.symm hp1_ne_q1)]
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            have hxv : x / 4 ≠ v := by have := (List.mem_filter.mp hx1).2; simp at this; exact this.1
            have hmp : D.mate x ≠ p1 := fun h => hxv (by have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv d2 hd2_lt] at this; rw [this]; simp only [d2, overIn]; split <;> omega)
            have hmq : D.mate x ≠ q1 := fun h => hxv (by have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv d3 hd3_lt] at this; rw [this]; omega)
            simp [beq_false_of_ne hmp, beq_false_of_ne hmq, D.mate_inv x hx]
      have hm0_inv : ∀ d < 4 * S0.length, m0 (m0 d) = d := fun d hd => by
        dsimp only [m0]
        rw [subUnpack_pack (hsp0_mem _ (hS0_mem d hd).2 (hS0_mem d hd).1).1,
            hsp0_inv _ (hS0_mem d hd).2 (hS0_mem d hd).1, subPack_unPack hnd0 hd]
      have hm1_inv : ∀ d < 4 * S1.length, m1 (m1 d) = d := fun d hd => by
        dsimp only [m1]
        rw [subUnpack_pack (hsp1_mem _ (hS1_mem d hd).2 (hS1_mem d hd).1).1,
            hsp1_inv _ (hS1_mem d hd).2 (hS1_mem d hd).1, subPack_unPack hnd1 hd]
      have hm0_ne : ∀ d < 4 * S0.length, m0 d ≠ d := fun d hd heq => by
        have := congrArg (subUnpack S0) heq
        dsimp only [m0] at this
        rw [subUnpack_pack (hsp0_mem _ (hS0_mem d hd).2 (hS0_mem d hd).1).1] at this
        unfold splice at this
        by_cases hxp : subUnpack S0 d = p0
        · rw [hxp] at this; simp at this; exact hp0_ne_q0 this.symm
        · by_cases hxq : subUnpack S0 d = q0
          · rw [hxq] at this; simp [beq_false_of_ne (Ne.symm hp0_ne_q0)] at this; exact hp0_ne_q0 this
          · simp [beq_false_of_ne hxp, beq_false_of_ne hxq] at this; exact D.mate_ne _ (hS0_mem d hd).2 this
      have hm1_ne : ∀ d < 4 * S1.length, m1 d ≠ d := fun d hd heq => by
        have := congrArg (subUnpack S1) heq
        dsimp only [m1] at this
        rw [subUnpack_pack (hsp1_mem _ (hS1_mem d hd).2 (hS1_mem d hd).1).1] at this
        unfold splice at this
        by_cases hxp : subUnpack S1 d = p1
        · rw [hxp] at this; simp at this; exact hp1_ne_q1 this.symm
        · by_cases hxq : subUnpack S1 d = q1
          · rw [hxq] at this; simp [beq_false_of_ne (Ne.symm hp1_ne_q1)] at this; exact hp1_ne_q1 this
          · simp [beq_false_of_ne hxp, beq_false_of_ne hxq] at this; exact D.mate_ne _ (hS1_mem d hd).2 this
      -- Alternating condition for m0 and m1
      have hd0_in : isInBool D.sign d0 = true := by unfold isInBool; simp [d0]
      have hd1_out : isOutBool D.sign d1 = true := by
        unfold isOutBool overOut; simp only [d1, overOut]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · have h1' : (4 * v + 3) / 4 = v := by omega
          have h2' : (4 * v + 3) % 4 = 3 := by omega
          simp [hs, h1', h2']
        · have h1' : (4 * v + 1) / 4 = v := by omega
          have h2' : (4 * v + 1) % 4 = 1 := by omega
          simp [hs, h1', h2']
      have hd2_in : isInBool D.sign d2 = true := by
        unfold isInBool overIn; simp only [d2, overIn]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · have h1' : (4 * v + 1) / 4 = v := by omega
          have h2' : (4 * v + 1) % 4 = 1 := by omega
          simp [hs, h1', h2']
        · have h1' : (4 * v + 3) / 4 = v := by omega
          have h2' : (4 * v + 3) % 4 = 3 := by omega
          simp [hs, h1', h2']
      have hd3_out : isOutBool D.sign d3 = true := by unfold isOutBool; simp [d3]
      have hp0_out : isOutBool D.sign p0 = true := by
        have := (D.mate_alt p0 hp0_lt).1; rw [D.mate_inv d0 hd0_lt] at this; exact this.mpr hd0_in
      have hq0_in : isInBool D.sign q0 = true := (D.mate_alt d1 hd1_lt).1.mp hd1_out
      have hp1_out : isOutBool D.sign p1 = true := by
        have := (D.mate_alt p1 hp1_lt).1; rw [D.mate_inv d2 hd2_lt] at this; exact this.mpr hd2_in
      have hq1_in : isInBool D.sign q1 = true := (D.mate_alt d3 hd3_lt).1.mp hd3_out
      have hpq0_mod : p0 % 2 ≠ q0 % 2 := by
        have h1' : d0 % 2 ≠ p0 % 2 := (D.mate_alt d0 hd0_lt).2
        have h2' : d1 % 2 ≠ q0 % 2 := (D.mate_alt d1 hd1_lt).2
        simp only [d0, d1, overOut] at h1' h2'
        rcases bool_false_or_true (D.sign v) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2' <;> omega
      have hpq1_mod : p1 % 2 ≠ q1 % 2 := by
        have h1' : d2 % 2 ≠ p1 % 2 := (D.mate_alt d2 hd2_lt).2
        have h2' : d3 % 2 ≠ q1 % 2 := (D.mate_alt d3 hd3_lt).2
        simp only [d2, d3, overIn] at h1' h2'
        rcases bool_false_or_true (D.sign v) with hs | hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1' <;> omega
      have hm0_alt : ∀ d < 4 * S0.length,
          (isOutBool (fun u => D.sign (S0[u]?.getD 0)) d = true ↔
           isInBool (fun u => D.sign (S0[u]?.getD 0)) (m0 d) = true) ∧ d % 2 ≠ m0 d % 2 := by
        intro d hd
        have hx := hS0_mem d hd
        have hsp := hsp0_mem _ hx.2 hx.1
        have hout_eq : isOutBool (fun u => D.sign (S0[u]?.getD 0)) d = isOutBool D.sign (subUnpack S0 d) := by
          unfold isOutBool overOut; rw [subUnpack_mod4, subUnpack_div]
        have hin_eq : isInBool (fun u => D.sign (S0[u]?.getD 0)) (m0 d) = isInBool D.sign (splice D.mate p0 q0 (subUnpack S0 d)) := by
          unfold isInBool overIn; dsimp only [m0]
          rw [subPack_mod4, subPack_div]
          simp only [(list_getElem_idxOf hsp.1).1]
        rw [hout_eq, hin_eq]; dsimp only [m0]; rw [show subPack S0 (splice D.mate p0 q0 (subUnpack S0 d)) % 2 =
          splice D.mate p0 q0 (subUnpack S0 d) % 2 by unfold subPack; omega]
        rw [show d % 2 = subUnpack S0 d % 2 by unfold subUnpack; omega]
        unfold splice
        by_cases hxp : subUnpack S0 d = p0
        · rw [hxp]; simp [hp0_out, hq0_in, hpq0_mod]
        · by_cases hxq : subUnpack S0 d = q0
          · rw [hxq]; simp only [beq_false_of_ne (Ne.symm hp0_ne_q0), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hq0_nout : isOutBool D.sign q0 = false := by
              have := isIn_iff_not_isOut D.sign q0; rw [hq0_in] at this; cases h : isOutBool D.sign q0 <;> simp [h] at this ⊢
            have hp0_nin : isInBool D.sign p0 = false := by
              have := isIn_iff_not_isOut D.sign p0; rw [hp0_out] at this; exact this
            exact ⟨by simp [hq0_nout, hp0_nin], Ne.symm hpq0_mod⟩
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            exact D.mate_alt _ hx.2
      have hm1_alt : ∀ d < 4 * S1.length,
          (isOutBool (fun u => D.sign (S1[u]?.getD 0)) d = true ↔
           isInBool (fun u => D.sign (S1[u]?.getD 0)) (m1 d) = true) ∧ d % 2 ≠ m1 d % 2 := by
        intro d hd
        have hx := hS1_mem d hd
        have hsp := hsp1_mem _ hx.2 hx.1
        have hout_eq : isOutBool (fun u => D.sign (S1[u]?.getD 0)) d = isOutBool D.sign (subUnpack S1 d) := by
          unfold isOutBool overOut; rw [subUnpack_mod4, subUnpack_div]
        have hin_eq : isInBool (fun u => D.sign (S1[u]?.getD 0)) (m1 d) = isInBool D.sign (splice D.mate p1 q1 (subUnpack S1 d)) := by
          unfold isInBool overIn; dsimp only [m1]
          rw [subPack_mod4, subPack_div]
          simp only [(list_getElem_idxOf hsp.1).1]
        rw [hout_eq, hin_eq]; dsimp only [m1]; rw [show subPack S1 (splice D.mate p1 q1 (subUnpack S1 d)) % 2 =
          splice D.mate p1 q1 (subUnpack S1 d) % 2 by unfold subPack; omega]
        rw [show d % 2 = subUnpack S1 d % 2 by unfold subUnpack; omega]
        unfold splice
        by_cases hxp : subUnpack S1 d = p1
        · rw [hxp]; simp [hp1_out, hq1_in, hpq1_mod]
        · by_cases hxq : subUnpack S1 d = q1
          · rw [hxq]; simp only [beq_false_of_ne (Ne.symm hp1_ne_q1), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hq1_nout : isOutBool D.sign q1 = false := by
              have := isIn_iff_not_isOut D.sign q1; rw [hq1_in] at this; cases h : isOutBool D.sign q1 <;> simp [h] at this ⊢
            have hp1_nin : isInBool D.sign p1 = false := by
              have := isIn_iff_not_isOut D.sign p1; rw [hp1_out] at this; exact this
            exact ⟨by simp [hq1_nout, hp1_nin], Ne.symm hpq1_mod⟩
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            exact D.mate_alt _ hx.2
      -- Connectivity of m0 and m1 (via mapV collapsing everything outside S0 to S0.idxOf (p0/4))
      have hm0_conn : ∀ a < S0.length, ∀ b < S0.length, Reachable S0.length m0 a b := by
        intro a ha b hb
        let map0 := fun u => if u ∈ S0 then S0.idxOf u else S0.idxOf (p0 / 4)
        have hedge_pq : Reachable S0.length m0 (S0.idxOf (p0 / 4)) (S0.idxOf (q0 / 4)) := by
          refine RTC.step ⟨subPack S0 p0, subPack_lt hp0_mem, by rw [subPack_div], ?_⟩ (RTC.refl _)
          dsimp only [m0]; rw [subUnpack_pack hp0_mem]; unfold splice; simp [subPack_div]
        have hedge_qp : Reachable S0.length m0 (S0.idxOf (q0 / 4)) (S0.idxOf (p0 / 4)) := by
          refine RTC.step ⟨subPack S0 q0, subPack_lt hq0_mem, by rw [subPack_div], ?_⟩ (RTC.refl _)
          dsimp only [m0]; rw [subUnpack_pack hq0_mem]; unfold splice; simp [beq_false_of_ne (Ne.symm hp0_ne_q0), subPack_div]
        have hmap : ∀ x y, Reachable D.n D.mate x y → Reachable S0.length m0 (map0 x) (map0 y) := by
          intro x y hrc; induction hrc with
          | refl _ => exact RTC.refl _
          | @step x y _ hst _ ih =>
            refine rtc_trans ?_ ih
            obtain ⟨d, hd, hdx, hmy⟩ := hst
            by_cases hx0 : x ∈ S0
            · by_cases hy0 : y ∈ S0
              · simp only [map0, hx0, hy0, ↓reduceIte]
                have hdp : d ≠ p0 := fun h => by
                  have := (List.mem_filter.mp hy0).2; simp at this
                  have h1' : y = v := by rw [← hmy, h, D.mate_inv d0 hd0_lt]; omega
                  exact this.1 h1'
                have hdq : d ≠ q0 := fun h => by
                  have := (List.mem_filter.mp hy0).2; simp at this
                  have h1' : y = v := by rw [← hmy, h, D.mate_inv d1 hd1_lt]; simp only [d1, overOut]; split <;> omega
                  exact this.1 h1'
                refine RTC.step ⟨subPack S0 d, subPack_lt (hdx.symm ▸ hx0), by rw [subPack_div, hdx], ?_⟩ (RTC.refl _)
                dsimp only [m0]; rw [subUnpack_pack (hdx.symm ▸ hx0)]
                unfold splice; simp [beq_false_of_ne hdp, beq_false_of_ne hdq, subPack_div, hmy]
              · -- x ∈ S0, y ∉ S0 → y must be v, so d = p0 or d = q0!
                simp only [map0, hx0, hy0, ↓reduceIte]
                have hxv : x ≠ v := by have := (List.mem_filter.mp hx0).2; simp at this; exact this.1
                have hfx : f x = false := by have := (List.mem_filter.mp hx0).2; simp at this; exact this.2
                have hyv : y = v := by
                  apply Classical.byContradiction; intro hne
                  have hfy := (hpart d hd (hdx.symm ▸ hxv) (hmy.symm ▸ hne)).symm.trans (hdx.symm ▸ hfx)
                  rw [hmy] at hfy
                  have hylt : y < D.n := by have := D.mate_lt d hd; omega
                  exact hy0 (List.mem_filter.mpr ⟨List.mem_range.mpr hylt, by simp [hne, hfy]⟩)
                have h4 : D.mate d = d0 ∨ D.mate d = d1 ∨ D.mate d = d2 ∨ D.mate d = d3 := by
                  have : D.mate d / 4 = v := hmy.trans hyv
                  simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
                rcases h4 with h | h | h | h
                · have : d = p0 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  rw [← hdx, this]; exact RTC.refl _
                · have : d = q0 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  rw [← hdx, this]; exact hedge_qp
                · have hdp1 : d = p1 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  have h1' : f x = true := by rw [← hdx, hdp1]; exact hp1_f
                  rw [hfx] at h1'; cases h1'
                · have hdq1 : d = q1 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  have h1' : f x = true := by rw [← hdx, hdq1]; exact hq1_f
                  rw [hfx] at h1'; cases h1'
            · by_cases hy0 : y ∈ S0
              · -- x ∉ S0, y ∈ S0 → x = v, so mate d = p0 or mate d = q0!
                simp only [map0, hx0, hy0, ↓reduceIte]
                have hyv : y ≠ v := by have := (List.mem_filter.mp hy0).2; simp at this; exact this.1
                have hfy : f y = false := by have := (List.mem_filter.mp hy0).2; simp at this; exact this.2
                have hxv : x = v := by
                  apply Classical.byContradiction; intro hne
                  have hfx := (hpart d hd (hdx.symm ▸ hne) (hmy.symm ▸ hyv)).trans (hmy.symm ▸ hfy)
                  rw [hdx] at hfx
                  exact hx0 (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hne, hfx]⟩)
                have h4 : d = d0 ∨ d = d1 ∨ d = d2 ∨ d = d3 := by
                  have : d / 4 = v := hdx.trans hxv
                  simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
                rcases h4 with rfl | rfl | rfl | rfl
                · rw [← hmy]; exact RTC.refl _
                · rw [← hmy]; exact hedge_pq
                · have := h2 (hmy.symm ▸ hyv); rw [hmy, hfy] at this; cases this
                · have := h3 (hmy.symm ▸ hyv); rw [hmy, hfy] at this; cases this
              · simp [map0, hx0, hy0]; exact RTC.refl _
        have ha_mem : S0[a]?.getD 0 ∈ S0 := by rw [List.getElem?_eq_getElem ha, Option.getD_some]; exact List.getElem_mem ha
        have hb_mem : S0[b]?.getD 0 ∈ S0 := by rw [List.getElem?_eq_getElem hb, Option.getD_some]; exact List.getElem_mem hb
        have ha_lt : S0[a]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp ha_mem).1
        have hb_lt : S0[b]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp hb_mem).1
        have hrc := hmap _ _ (D.connected _ ha_lt _ hb_lt)
        simp only [map0, ha_mem, hb_mem, ↓reduceIte, list_idxOf_getElem hnd0 ha, list_idxOf_getElem hnd0 hb] at hrc
        exact hrc
      have hm1_conn : ∀ a < S1.length, ∀ b < S1.length, Reachable S1.length m1 a b := by
        intro a ha b hb
        let map1 := fun u => if u ∈ S1 then S1.idxOf u else S1.idxOf (p1 / 4)
        have hedge_pq : Reachable S1.length m1 (S1.idxOf (p1 / 4)) (S1.idxOf (q1 / 4)) := by
          refine RTC.step ⟨subPack S1 p1, subPack_lt hp1_mem, by rw [subPack_div], ?_⟩ (RTC.refl _)
          dsimp only [m1]; rw [subUnpack_pack hp1_mem]; unfold splice; simp [subPack_div]
        have hedge_qp : Reachable S1.length m1 (S1.idxOf (q1 / 4)) (S1.idxOf (p1 / 4)) := by
          refine RTC.step ⟨subPack S1 q1, subPack_lt hq1_mem, by rw [subPack_div], ?_⟩ (RTC.refl _)
          dsimp only [m1]; rw [subUnpack_pack hq1_mem]; unfold splice; simp [beq_false_of_ne (Ne.symm hp1_ne_q1), subPack_div]
        have hmap : ∀ x y, Reachable D.n D.mate x y → Reachable S1.length m1 (map1 x) (map1 y) := by
          intro x y hrc; induction hrc with
          | refl _ => exact RTC.refl _
          | @step x y _ hst _ ih =>
            refine rtc_trans ?_ ih
            obtain ⟨d, hd, hdx, hmy⟩ := hst
            by_cases hx1 : x ∈ S1
            · by_cases hy1 : y ∈ S1
              · simp only [map1, hx1, hy1, ↓reduceIte]
                have hdp : d ≠ p1 := fun h => by
                  have := (List.mem_filter.mp hy1).2; simp at this
                  have h1' : y = v := by rw [← hmy, h, D.mate_inv d2 hd2_lt]; simp only [d2, overIn]; split <;> omega
                  exact this.1 h1'
                have hdq : d ≠ q1 := fun h => by
                  have := (List.mem_filter.mp hy1).2; simp at this
                  have h1' : y = v := by rw [← hmy, h, D.mate_inv d3 hd3_lt]; omega
                  exact this.1 h1'
                refine RTC.step ⟨subPack S1 d, subPack_lt (hdx.symm ▸ hx1), by rw [subPack_div, hdx], ?_⟩ (RTC.refl _)
                dsimp only [m1]; rw [subUnpack_pack (hdx.symm ▸ hx1)]
                unfold splice; simp [beq_false_of_ne hdp, beq_false_of_ne hdq, subPack_div, hmy]
              · simp only [map1, hx1, hy1, ↓reduceIte]
                have hxv : x ≠ v := by have := (List.mem_filter.mp hx1).2; simp at this; exact this.1
                have hfx : f x = true := by have := (List.mem_filter.mp hx1).2; simp at this; exact this.2
                have hyv : y = v := by
                  apply Classical.byContradiction; intro hne
                  have hfy := (hpart d hd (hdx.symm ▸ hxv) (hmy.symm ▸ hne)).symm.trans (hdx.symm ▸ hfx)
                  rw [hmy] at hfy
                  have hylt : y < D.n := by have := D.mate_lt d hd; omega
                  exact hy1 (List.mem_filter.mpr ⟨List.mem_range.mpr hylt, by simp [hne, hfy]⟩)
                have h4 : D.mate d = d0 ∨ D.mate d = d1 ∨ D.mate d = d2 ∨ D.mate d = d3 := by
                  have : D.mate d / 4 = v := hmy.trans hyv
                  simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
                rcases h4 with h | h | h | h
                · have hdp0 : d = p0 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  have h1' : f x = false := by rw [← hdx, hdp0]; exact hp0_f
                  rw [hfx] at h1'; cases h1'
                · have hdq0 : d = q0 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  have h1' : f x = false := by rw [← hdx, hdq0]; exact hq0_f
                  rw [hfx] at h1'; cases h1'
                · have : d = p1 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  rw [← hdx, this]; exact RTC.refl _
                · have : d = q1 := by have := congrArg D.mate h; rwa [D.mate_inv d hd] at this
                  rw [← hdx, this]; exact hedge_qp
            · by_cases hy1 : y ∈ S1
              · simp only [map1, hx1, hy1, ↓reduceIte]
                have hyv : y ≠ v := by have := (List.mem_filter.mp hy1).2; simp at this; exact this.1
                have hfy : f y = true := by have := (List.mem_filter.mp hy1).2; simp at this; exact this.2
                have hxv : x = v := by
                  apply Classical.byContradiction; intro hne
                  have hfx := (hpart d hd (hdx.symm ▸ hne) (hmy.symm ▸ hyv)).trans (hmy.symm ▸ hfy)
                  rw [hdx] at hfx
                  exact hx1 (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hne, hfx]⟩)
                have h4 : d = d0 ∨ d = d1 ∨ d = d2 ∨ d = d3 := by
                  have : d / 4 = v := hdx.trans hxv
                  simp only [d0, d1, d2, d3, overIn, overOut]; cases D.sign v <;> simp <;> omega
                rcases h4 with rfl | rfl | rfl | rfl
                · have := h0 (hmy.symm ▸ hyv); rw [hmy, hfy] at this; cases this
                · have := h1 (hmy.symm ▸ hyv); rw [hmy, hfy] at this; cases this
                · rw [← hmy]; exact RTC.refl _
                · rw [← hmy]; exact hedge_pq
              · simp [map1, hx1, hy1]; exact RTC.refl _
        have ha_mem : S1[a]?.getD 0 ∈ S1 := by rw [List.getElem?_eq_getElem ha, Option.getD_some]; exact List.getElem_mem ha
        have hb_mem : S1[b]?.getD 0 ∈ S1 := by rw [List.getElem?_eq_getElem hb, Option.getD_some]; exact List.getElem_mem hb
        have ha_lt : S1[a]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp ha_mem).1
        have hb_lt : S1[b]?.getD 0 < D.n := List.mem_range.mp (List.mem_filter.mp hb_mem).1
        have hrc := hmap _ _ (D.connected _ ha_lt _ hb_lt)
        simp only [map1, ha_mem, hb_mem, ↓reduceIte, list_idxOf_getElem hnd1 ha, list_idxOf_getElem hnd1 hb] at hrc
        exact hrc
      -- Now prove sphericality of BOTH m0 and m1 simultaneously via Ribbon.euler_le_two!
      have hF0_ex : ∃ F0, HasOrbits (List.range (4 * S0.length)) (faceNext m0) F0 :=
        hasOrbits_exists (g := facePrev m0)
          (fun x hx => List.mem_range.mpr (turn_lt (hm0_lt x (List.mem_range.mp hx))))
          (fun x hx => by simp only [faceNext, facePrev]; rw [turn_3_1, hm0_inv x (List.mem_range.mp hx)])
      have hF1_ex : ∃ F1, HasOrbits (List.range (4 * S1.length)) (faceNext m1) F1 :=
        hasOrbits_exists (g := facePrev m1)
          (fun x hx => List.mem_range.mpr (turn_lt (hm1_lt x (List.mem_range.mp hx))))
          (fun x hx => by simp only [faceNext, facePrev]; rw [turn_3_1, hm1_inv x (List.mem_range.mp hx)])
      obtain ⟨F0, hF0⟩ := hF0_ex
      obtain ⟨F1, hF1⟩ := hF1_ex
      have hF0_le : F0 ≤ S0.length + 2 :=
        ribbon_face_bound hS0_pos hm0_lt hm0_inv hm0_ne hm0_conn hF0
      have hF1_le : F1 ≤ S1.length + 2 :=
        ribbon_face_bound hS1_pos hm1_lt hm1_inv hm1_ne hm1_conn hF1
      -- Step 3: Glue face orbits of D0 and D1 to show D.n + 2 ≤ F0 + F1 - 1!
      -- Actually, even simpler than building a full HasOrbits of D:
      -- Any face coloring cD of D (with D.n + 2 colors) splits into F0 + F1 - 1 colors,
      -- OR we just map each color j < D.n + 2 to a color in 0..(F0 + F1 - 2) injectively!
      -- Wait: every face orbit of D either:
      --   (a) is F_sep (contains sepCorner1 and sepCorner2) → color 0
      --   (b) lies in S0 (possibly passing through the non-sep S0 corner of v) → maps to a unique c0-color ≠ c0(sep0)!
      --   (c) lies in S1 (possibly passing through the non-sep S1 corner of v) → maps to a unique c1-color ≠ c1(sep1)!
      -- So by `le_of_inj` (pigeonhole on Fin / Nat!), D.n + 2 ≤ 1 + (F0 - 1) + (F1 - 1) = F0 + F1 - 1!!
      obtain ⟨c0, hc0b, hc0s, hc0e⟩ := hF0
      obtain ⟨c1, hc1b, hc1s, hc1e⟩ := hF1
      obtain ⟨cD, hcDb, hcDs, hcDe⟩ := D.spherical
      have hF0_pos : 0 < F0 := by have := hc0b 0 (List.mem_range.mpr (by omega)); omega
      have hF1_pos : 0 < F1 := by have := hc1b 0 (List.mem_range.mpr (by omega)); omega
      -- Identify the separating face endpoints in S0 and S1:
      let sep0 := if D.sign v then p0 else q0
      let sep1 := if D.sign v then q1 else p1
      let nonsep0 := if D.sign v then q0 else p0
      let nonsep1 := if D.sign v then p1 else q1
      have hsep0_mem : sep0 / 4 ∈ S0 := by simp only [sep0]; split <;> assumption
      have hsep1_mem : sep1 / 4 ∈ S1 := by simp only [sep1]; split <;> assumption
      have hsep0_lt : sep0 < 4 * D.n := by simp only [sep0]; split <;> assumption
      have hsep1_lt : sep1 < 4 * D.n := by simp only [sep1]; split <;> assumption
      -- Key fact: if x ∈ S0 and y ∈ S0 are in the same faceNext m0 orbit, then in D:
      -- either they are in the same faceNext D.mate orbit, OR both are in the face of sepCorner1!
      have hstep0_D : ∀ a < 4 * S0.length,
          let x := subUnpack S0 a
          let y := subUnpack S0 (faceNext m0 a)
          SameOrbit (faceNext D.mate) x y ∨
          (SameOrbit (faceNext D.mate) x (sepCorner1 D.sign v) ∧
           SameOrbit (faceNext D.mate) y (sepCorner1 D.sign v)) := by
        intro a ha
        have hx := hS0_mem a ha
        have hsp := hsp0_mem _ hx.2 hx.1
        have hy_eq : subUnpack S0 (faceNext m0 a) = turn (splice D.mate p0 q0 (subUnpack S0 a)) 3 := by
          dsimp only [faceNext, m0]
          rw [subUnpack_turn, subUnpack_pack hsp.1]
        dsimp only; rw [hy_eq]
        -- Helper for faceNext D.mate symmetry:
        have hfD_sym : ∀ u < 4 * D.n, ∀ w < 4 * D.n, SameOrbit (faceNext D.mate) u w → SameOrbit (faceNext D.mate) w u :=
          fun u hu _ _ h => sameOrbit_symm (S := List.range (4 * D.n)) (g := facePrev D.mate)
            (fun z hz => List.mem_range.mpr (turn_lt (D.mate_lt z (List.mem_range.mp hz))))
            (fun z hz => by simp only [facePrev]; rw [turn_3_1, D.mate_inv z (List.mem_range.mp hz)])
            (List.mem_range.mpr hu) h
        unfold splice
        by_cases hxp : subUnpack S0 a = p0
        · rw [hxp]; simp only [beq_self_eq_true, ↓reduceIte]
          rcases bool_false_or_true (D.sign v) with hs | hs
          · -- sign v = false: d0 = 4v, d1 = 4v+3, faceNext p0 = turn (4v) 3 = 4v+3 = d1, faceNext d1 = turn q0 3!
            left; refine ⟨2, ?_⟩
            show turn (D.mate (turn (D.mate p0) 3)) 3 = turn q0 3
            dsimp only [p0]; rw [D.mate_inv d0 hd0_lt]
            have : turn d0 3 = d1 := by simp only [d0, d1, overOut, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
            rw [this]
          · -- sign v = true: sepCorner1 = 4v+1, sepCorner2 = 4v+3, faceNext p0 = 4v+3 = sepCorner2, faceNext sepCorner1 = turn q0 3!
            right
            have h1' : faceNext D.mate p0 = sepCorner2 D.sign v := by
              unfold faceNext sepCorner2; dsimp only [p0]; rw [D.mate_inv d0 hd0_lt]
              simp only [d0, hs, ↓reduceIte, turn]; omega
            have h2' : faceNext D.mate (sepCorner1 D.sign v) = turn q0 3 := by
              simp only [faceNext, sepCorner1, q0, d1, overOut, hs, ↓reduceIte]
            have hsc1_lt : sepCorner1 D.sign v < 4 * D.n := by unfold sepCorner1; split <;> omega
            have hsc2_lt : sepCorner2 D.sign v < 4 * D.n := by unfold sepCorner2; split <;> omega
            exact ⟨sameOrbit_trans ⟨1, h1'⟩ (hfD_sym _ hsc1_lt _ hsc2_lt hface),
                   hfD_sym _ hsc1_lt _ (turn_lt hq0_lt) ⟨1, h2'⟩⟩
        · by_cases hxq : subUnpack S0 a = q0
          · rw [hxq]; simp only [beq_false_of_ne (Ne.symm hp0_ne_q0), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            rcases bool_false_or_true (D.sign v) with hs | hs
            · -- sign v = false: sepCorner1 = 4v+0, sepCorner2 = 4v+2, faceNext q0 = 4v+2 = sepCorner2, faceNext sepCorner1 = turn p0 3!
              right
              have h1' : faceNext D.mate q0 = sepCorner2 D.sign v := by
                unfold faceNext sepCorner2; dsimp only [q0]; rw [D.mate_inv d1 hd1_lt]
                simp only [d1, overOut, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
              have h2' : faceNext D.mate (sepCorner1 D.sign v) = turn p0 3 := by
                simp only [faceNext, sepCorner1, p0, d0, hs, Bool.false_eq_true, ↓reduceIte]
              have hsc1_lt : sepCorner1 D.sign v < 4 * D.n := by unfold sepCorner1; split <;> omega
              have hsc2_lt : sepCorner2 D.sign v < 4 * D.n := by unfold sepCorner2; split <;> omega
              exact ⟨sameOrbit_trans ⟨1, h1'⟩ (hfD_sym _ hsc1_lt _ hsc2_lt hface),
                     hfD_sym _ hsc1_lt _ (turn_lt hp0_lt) ⟨1, h2'⟩⟩
            · -- sign v = true: faceNext q0 = turn (4v+1) 3 = 4v+0 = d0, faceNext d0 = turn p0 3!
              left; refine ⟨2, ?_⟩
              show turn (D.mate (turn (D.mate q0) 3)) 3 = turn p0 3
              dsimp only [q0]; rw [D.mate_inv d1 hd1_lt]
              have : turn d1 3 = d0 := by simp only [d0, d1, overOut, hs, ↓reduceIte, turn]; omega
              rw [this]
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            left; exact ⟨1, rfl⟩
      have hstep1_D : ∀ a < 4 * S1.length,
          let x := subUnpack S1 a
          let y := subUnpack S1 (faceNext m1 a)
          SameOrbit (faceNext D.mate) x y ∨
          (SameOrbit (faceNext D.mate) x (sepCorner1 D.sign v) ∧
           SameOrbit (faceNext D.mate) y (sepCorner1 D.sign v)) := by
        intro a ha
        have hx := hS1_mem a ha
        have hsp := hsp1_mem _ hx.2 hx.1
        have hy_eq : subUnpack S1 (faceNext m1 a) = turn (splice D.mate p1 q1 (subUnpack S1 a)) 3 := by
          dsimp only [faceNext, m1]
          rw [subUnpack_turn, subUnpack_pack hsp.1]
        dsimp only; rw [hy_eq]
        have hfD_sym : ∀ u < 4 * D.n, ∀ w < 4 * D.n, SameOrbit (faceNext D.mate) u w → SameOrbit (faceNext D.mate) w u :=
          fun u hu _ _ h => sameOrbit_symm (S := List.range (4 * D.n)) (g := facePrev D.mate)
            (fun z hz => List.mem_range.mpr (turn_lt (D.mate_lt z (List.mem_range.mp hz))))
            (fun z hz => by simp only [facePrev]; rw [turn_3_1, D.mate_inv z (List.mem_range.mp hz)])
            (List.mem_range.mpr hu) h
        unfold splice
        by_cases hxp : subUnpack S1 a = p1
        · rw [hxp]; simp only [beq_self_eq_true, ↓reduceIte]
          rcases bool_false_or_true (D.sign v) with hs | hs
          · -- sign v = false: d2 = 4v+1, d3 = 4v+2, sepCorner1 = 4v+0, sepCorner2 = 4v+2
            -- faceNext p1 = turn (4v+1) 3 = 4v+0 = sepCorner1, faceNext sepCorner2 = turn q1 3!
            right
            have h1' : faceNext D.mate p1 = sepCorner1 D.sign v := by
              unfold faceNext sepCorner1; dsimp only [p1]; rw [D.mate_inv d2 hd2_lt]
              simp only [d2, overIn, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
            have h2' : faceNext D.mate (sepCorner2 D.sign v) = turn q1 3 := by
              simp only [faceNext, sepCorner2, q1, d3, hs, Bool.false_eq_true, ↓reduceIte]
            have hsc1_lt : sepCorner1 D.sign v < 4 * D.n := by unfold sepCorner1; split <;> omega
            exact ⟨⟨1, h1'⟩, hfD_sym _ hsc1_lt _ (turn_lt hq1_lt) (sameOrbit_trans hface ⟨1, h2'⟩)⟩
          · -- sign v = true: d2 = 4v+3, d3 = 4v+2, faceNext p1 = turn (4v+3) 3 = 4v+2 = d3, faceNext d3 = turn q1 3!
            left; refine ⟨2, ?_⟩
            show turn (D.mate (turn (D.mate p1) 3)) 3 = turn q1 3
            dsimp only [p1]; rw [D.mate_inv d2 hd2_lt]
            have : turn d2 3 = d3 := by simp only [d2, d3, overIn, hs, ↓reduceIte, turn]; omega
            rw [this]
        · by_cases hxq : subUnpack S1 a = q1
          · rw [hxq]; simp only [beq_false_of_ne (Ne.symm hp1_ne_q1), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            rcases bool_false_or_true (D.sign v) with hs | hs
            · -- sign v = false: faceNext q1 = turn (4v+2) 3 = 4v+1 = d2, faceNext d2 = turn p1 3!
              left; refine ⟨2, ?_⟩
              show turn (D.mate (turn (D.mate q1) 3)) 3 = turn p1 3
              dsimp only [q1]; rw [D.mate_inv d3 hd3_lt]
              have : turn d3 3 = d2 := by simp only [d2, d3, overIn, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
              rw [this]
            · -- sign v = true: faceNext q1 = turn (4v+2) 3 = 4v+1 = sepCorner1, faceNext sepCorner2 = turn p1 3!
              right
              have h1' : faceNext D.mate q1 = sepCorner1 D.sign v := by
                unfold faceNext sepCorner1; dsimp only [q1]; rw [D.mate_inv d3 hd3_lt]
                simp only [d3, hs, ↓reduceIte, turn]; omega
              have h2' : faceNext D.mate (sepCorner2 D.sign v) = turn p1 3 := by
                simp only [faceNext, sepCorner2, p1, d2, overIn, hs, ↓reduceIte]
              have hsc1_lt : sepCorner1 D.sign v < 4 * D.n := by unfold sepCorner1; split <;> omega
              exact ⟨⟨1, h1'⟩, hfD_sym _ hsc1_lt _ (turn_lt hp1_lt) (sameOrbit_trans hface ⟨1, h2'⟩)⟩
          · simp only [beq_false_of_ne hxp, beq_false_of_ne hxq, Bool.false_eq_true, ↓reduceIte]
            left; exact ⟨1, rfl⟩
      -- Lift hstep0_D and hstep1_D to any k steps: if c0 a = c0 b and cD (unPack a) ≠ cD (sepCorner1), then cD (unPack a) = cD (unPack b)!
      have hsc1_lt : sepCorner1 D.sign v < 4 * D.n := by unfold sepCorner1; split <;> omega
      have hsc2_lt : sepCorner2 D.sign v < 4 * D.n := by unfold sepCorner2; split <;> omega
      have hcol0_eq : ∀ a < 4 * S0.length, ∀ b < 4 * S0.length,
          c0 a = c0 b → cD (subUnpack S0 a) ≠ cD (sepCorner1 D.sign v) →
          cD (subUnpack S0 a) = cD (subUnpack S0 b) := by
        intro a ha b hb hc0ab hne
        obtain ⟨k, hk⟩ := (hc0e a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)).mp hc0ab
        rw [← hk]; clear hb hc0ab hk b
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_lt : Nat.repeat (faceNext m0) k a < 4 * S0.length :=
            List.mem_range.mp (repeat_mem (S := List.range (4 * S0.length))
              (fun z hz => List.mem_range.mpr (turn_lt (hm0_lt z (List.mem_range.mp hz))))
              (List.mem_range.mpr ha) k)
          have hst := hstep0_D _ hk_lt
          rcases hst with hsame | ⟨hsep, _⟩
          · have h1' := (hcDe _ (List.mem_range.mpr (hS0_mem _ hk_lt).2)
              _ (List.mem_range.mpr (hS0_mem _ (turn_lt (hm0_lt _ hk_lt))).2)).mpr hsame
            exact ih.trans h1'
          · have h1' := (hcDe _ (List.mem_range.mpr (hS0_mem _ hk_lt).2)
              _ (List.mem_range.mpr hsc1_lt)).mpr hsep
            exact (hne (ih.trans h1')).elim
      have hcol1_eq : ∀ a < 4 * S1.length, ∀ b < 4 * S1.length,
          c1 a = c1 b → cD (subUnpack S1 a) ≠ cD (sepCorner1 D.sign v) →
          cD (subUnpack S1 a) = cD (subUnpack S1 b) := by
        intro a ha b hb hc1ab hne
        obtain ⟨k, hk⟩ := (hc1e a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)).mp hc1ab
        rw [← hk]; clear hb hc1ab hk b
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_lt : Nat.repeat (faceNext m1) k a < 4 * S1.length :=
            List.mem_range.mp (repeat_mem (S := List.range (4 * S1.length))
              (fun z hz => List.mem_range.mpr (turn_lt (hm1_lt z (List.mem_range.mp hz))))
              (List.mem_range.mpr ha) k)
          have hst := hstep1_D _ hk_lt
          rcases hst with hsame | ⟨hsep, _⟩
          · have h1' := (hcDe _ (List.mem_range.mpr (hS1_mem _ hk_lt).2)
              _ (List.mem_range.mpr (hS1_mem _ (turn_lt (hm1_lt _ hk_lt))).2)).mpr hsame
            exact ih.trans h1'
          · have h1' := (hcDe _ (List.mem_range.mpr (hS1_mem _ hk_lt).2)
              _ (List.mem_range.mpr hsc1_lt)).mpr hsep
            exact (hne (ih.trans h1')).elim
      -- Show cD sep0 = cD (sepCorner1) and cD sep1 = cD (sepCorner1),
      -- and every face color j < D.n + 2 ≠ cD (sepCorner1) has a dart in S0 or S1!
      have hsep0_cD : cD sep0 = cD (sepCorner1 D.sign v) := by
        have hfD_sym : ∀ u < 4 * D.n, ∀ w < 4 * D.n, SameOrbit (faceNext D.mate) u w → SameOrbit (faceNext D.mate) w u :=
          fun u hu _ _ h => sameOrbit_symm (S := List.range (4 * D.n)) (g := facePrev D.mate)
            (fun z hz => List.mem_range.mpr (turn_lt (D.mate_lt z (List.mem_range.mp hz))))
            (fun z hz => by simp only [facePrev]; rw [turn_3_1, D.mate_inv z (List.mem_range.mp hz)])
            (List.mem_range.mpr hu) h
        refine (hcDe sep0 (List.mem_range.mpr hsep0_lt) (sepCorner1 D.sign v) (List.mem_range.mpr hsc1_lt)).mpr ?_
        refine sameOrbit_trans ?_ (hfD_sym _ hsc1_lt _ hsc2_lt hface)
        refine ⟨1, ?_⟩
        dsimp only [Nat.repeat]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · simp only [sep0, hs, Bool.false_eq_true, ↓reduceIte]
          unfold faceNext sepCorner2; dsimp only [q0]; rw [D.mate_inv d1 hd1_lt]
          simp only [d1, overOut, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
        · simp only [sep0, hs, ↓reduceIte]
          unfold faceNext sepCorner2; dsimp only [p0]; rw [D.mate_inv d0 hd0_lt]
          simp only [d0, hs, ↓reduceIte, turn]; omega
      have hsep1_cD : cD sep1 = cD (sepCorner1 D.sign v) := by
        refine (hcDe sep1 (List.mem_range.mpr hsep1_lt) (sepCorner1 D.sign v) (List.mem_range.mpr hsc1_lt)).mpr ⟨1, ?_⟩
        dsimp only [Nat.repeat]
        rcases bool_false_or_true (D.sign v) with hs | hs
        · simp only [sep1, hs, Bool.false_eq_true, ↓reduceIte]
          unfold faceNext sepCorner1; dsimp only [p1]; rw [D.mate_inv d2 hd2_lt]
          simp only [d2, overIn, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega
        · simp only [sep1, hs, ↓reduceIte]
          unfold faceNext sepCorner1; dsimp only [q1]; rw [D.mate_inv d3 hd3_lt]
          simp only [d3, hs, ↓reduceIte, turn]; omega
      -- Now inject `j < D.n + 2` into `0..(F0 + F1 - 2)`!
      let drop0 (k : Nat) : Nat := if k < c0 (subPack S0 sep0) then k else k - 1
      let drop1 (k : Nat) : Nat := if k < c1 (subPack S1 sep1) then k else k - 1
      have hpick_dart : ∀ j < D.n + 2, j ≠ cD (sepCorner1 D.sign v) →
          ∃ x < 4 * D.n, (x / 4 ∈ S0 ∨ x / 4 ∈ S1) ∧ cD x = j := by
        intro j hj hj_ne
        obtain ⟨x, hx, hcx⟩ := hcDs j hj
        have hx_lt := List.mem_range.mp hx
        by_cases hxv : x / 4 = v
        · have h4 : x = d0 ∨ x = d1 ∨ x = d2 ∨ x = d3 := by
            simp only [d0, d1, d2, d3, overIn, overOut]; rcases bool_false_or_true (D.sign v) with hs | hs <;> simp [hs] <;> omega
          rcases bool_false_or_true (D.sign v) with hs | hs
          · rcases h4 with rfl | rfl | rfl | rfl
            · exact (hj_ne (hcx.symm.trans (by unfold sepCorner1; simp [hs, d0]))).elim
            · -- x = 4v+3 = faceNext p0
              have hsame := (hcDe p0 (List.mem_range.mpr hp0_lt) d1 hx).mpr ⟨1, by
                dsimp only [Nat.repeat]; unfold faceNext; dsimp only [p0]; rw [D.mate_inv d0 hd0_lt]
                simp only [d0, d1, overOut, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega⟩
              exact ⟨p0, hp0_lt, Or.inl hp0_mem, hsame.trans hcx⟩
            · -- x = 4v+1 = faceNext q1
              have hsame := (hcDe q1 (List.mem_range.mpr hq1_lt) d2 hx).mpr ⟨1, by
                dsimp only [Nat.repeat]; unfold faceNext; dsimp only [q1]; rw [D.mate_inv d3 hd3_lt]
                simp only [d2, d3, overIn, hs, Bool.false_eq_true, ↓reduceIte, turn]; omega⟩
              exact ⟨q1, hq1_lt, Or.inr hq1_mem, hsame.trans hcx⟩
            · have hsc := (hcDe _ (List.mem_range.mpr hsc1_lt) _ (List.mem_range.mpr hsc2_lt)).mpr hface
              have : d3 = sepCorner2 D.sign v := by unfold sepCorner2; simp [hs, d3]
              exact (hj_ne (hcx.symm.trans (this ▸ hsc.symm))).elim
          · rcases h4 with rfl | rfl | rfl | rfl
            · -- x = 4v = faceNext q0
              have hsame := (hcDe q0 (List.mem_range.mpr hq0_lt) d0 hx).mpr ⟨1, by
                dsimp only [Nat.repeat]; unfold faceNext; dsimp only [q0]; rw [D.mate_inv d1 hd1_lt]
                simp only [d0, d1, overOut, hs, ↓reduceIte, turn]; omega⟩
              exact ⟨q0, hq0_lt, Or.inl hq0_mem, hsame.trans hcx⟩
            · exact (hj_ne (hcx.symm.trans (by unfold sepCorner1; simp [hs, d1, overOut]))).elim
            · have hsc := (hcDe _ (List.mem_range.mpr hsc1_lt) _ (List.mem_range.mpr hsc2_lt)).mpr hface
              have : d2 = sepCorner2 D.sign v := by unfold sepCorner2; simp [hs, d2, overIn]
              exact (hj_ne (hcx.symm.trans (this ▸ hsc.symm))).elim
            · -- x = 4v+2 = faceNext p1
              have hsame := (hcDe p1 (List.mem_range.mpr hp1_lt) d3 hx).mpr ⟨1, by
                dsimp only [Nat.repeat]; unfold faceNext; dsimp only [p1]; rw [D.mate_inv d2 hd2_lt]
                simp only [d2, d3, overIn, hs, ↓reduceIte, turn]; omega⟩
              exact ⟨p1, hp1_lt, Or.inr hp1_mem, hsame.trans hcx⟩
        · refine ⟨x, hx_lt, ?_, hcx⟩
          cases hfx : f (x / 4)
          · left; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hxv, hfx]⟩
          · right; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hxv, hfx]⟩
      -- Map each j < D.n + 2 to a Nat < F0 + F1 - 1 using Classical.choice on hpick_dart!
      let embedColor (j : Nat) : Nat :=
        if hj : j < D.n + 2 then
          if hsep : j = cD (sepCorner1 D.sign v) then 0
          else
            let x := Classical.choose (hpick_dart j hj hsep)
            if x / 4 ∈ S0 then 1 + drop0 (c0 (subPack S0 x))
            else 1 + (F0 - 1) + drop1 (c1 (subPack S1 x))
        else 0
      have hc0_sep : c0 (subPack S0 sep0) < F0 := hc0b _ (List.mem_range.mpr (subPack_lt hsep0_mem))
      have hc1_sep : c1 (subPack S1 sep1) < F1 := hc1b _ (List.mem_range.mpr (subPack_lt hsep1_mem))
      have hDn_le : D.n + 2 ≤ F0 + F1 - 1 := by
        apply le_of_inj embedColor
        · intro j hj
          dsimp only [embedColor]
          rw [dite_eq_left hj]
          by_cases hsep : j = cD (sepCorner1 D.sign v)
          · rw [dite_eq_left hsep]; omega
          · rw [dite_eq_right hsep]
            have hx_spec := Classical.choose_spec (hpick_dart j hj hsep)
            generalize hx_eq : Classical.choose (hpick_dart j hj hsep) = x at hx_spec ⊢
            by_cases hx0 : x / 4 ∈ S0
            · rw [ite_eq_left hx0]
              have hc0_lt : c0 (subPack S0 x) < F0 := hc0b _ (List.mem_range.mpr (subPack_lt hx0))
              have hc0_ne : c0 (subPack S0 x) ≠ c0 (subPack S0 sep0) := fun heq => by
                have := hcol0_eq _ (subPack_lt hx0) _ (subPack_lt hsep0_mem) heq
                  (by rw [subUnpack_pack hx0, hx_spec.2.2]; exact hsep)
                rw [subUnpack_pack hx0, subUnpack_pack hsep0_mem, hsep0_cD, hx_spec.2.2] at this
                exact hsep this
              dsimp only [drop0]; split <;> omega
            · rw [ite_eq_right hx0]
              have hx1 : x / 4 ∈ S1 := hx_spec.2.1.resolve_left hx0
              have hc1_lt : c1 (subPack S1 x) < F1 := hc1b _ (List.mem_range.mpr (subPack_lt hx1))
              have hc1_ne : c1 (subPack S1 x) ≠ c1 (subPack S1 sep1) := fun heq => by
                have := hcol1_eq _ (subPack_lt hx1) _ (subPack_lt hsep1_mem) heq
                  (by rw [subUnpack_pack hx1, hx_spec.2.2]; exact hsep)
                rw [subUnpack_pack hx1, subUnpack_pack hsep1_mem, hsep1_cD, hx_spec.2.2] at this
                exact hsep this
              dsimp only [drop1]; split <;> omega
        · intro j1 hj1 j2 hj2 heq
          dsimp only [embedColor] at heq
          rw [dite_eq_left hj1, dite_eq_left hj2] at heq
          by_cases hs1 : j1 = cD (sepCorner1 D.sign v) <;> by_cases hs2 : j2 = cD (sepCorner1 D.sign v)
          · exact hs1.trans hs2.symm
          · rw [dite_eq_left hs1, dite_eq_right hs2] at heq; split at heq <;> omega
          · rw [dite_eq_right hs1, dite_eq_left hs2] at heq; split at heq <;> omega
          · rw [dite_eq_right hs1, dite_eq_right hs2] at heq
            have hx1_spec := Classical.choose_spec (hpick_dart j1 hj1 hs1)
            have hx2_spec := Classical.choose_spec (hpick_dart j2 hj2 hs2)
            generalize hx1_eq : Classical.choose (hpick_dart j1 hj1 hs1) = x1 at hx1_spec heq
            generalize hx2_eq : Classical.choose (hpick_dart j2 hj2 hs2) = x2 at hx2_spec heq
            have hne0_1 : x1 / 4 ∈ S0 → c0 (subPack S0 x1) ≠ c0 (subPack S0 sep0) := fun h0' heq0 => by
              have := hcol0_eq _ (subPack_lt h0') _ (subPack_lt hsep0_mem) heq0
                (by rw [subUnpack_pack h0', hx1_spec.2.2]; exact hs1)
              rw [subUnpack_pack h0', subUnpack_pack hsep0_mem, hsep0_cD, hx1_spec.2.2] at this
              exact hs1 this
            have hne0_2 : x2 / 4 ∈ S0 → c0 (subPack S0 x2) ≠ c0 (subPack S0 sep0) := fun h0' heq0 => by
              have := hcol0_eq _ (subPack_lt h0') _ (subPack_lt hsep0_mem) heq0
                (by rw [subUnpack_pack h0', hx2_spec.2.2]; exact hs2)
              rw [subUnpack_pack h0', subUnpack_pack hsep0_mem, hsep0_cD, hx2_spec.2.2] at this
              exact hs2 this
            have hne1_1 : x1 / 4 ∈ S1 → c1 (subPack S1 x1) ≠ c1 (subPack S1 sep1) := fun h1' heq1 => by
              have := hcol1_eq _ (subPack_lt h1') _ (subPack_lt hsep1_mem) heq1
                (by rw [subUnpack_pack h1', hx1_spec.2.2]; exact hs1)
              rw [subUnpack_pack h1', subUnpack_pack hsep1_mem, hsep1_cD, hx1_spec.2.2] at this
              exact hs1 this
            have hne1_2 : x2 / 4 ∈ S1 → c1 (subPack S1 x2) ≠ c1 (subPack S1 sep1) := fun h1' heq1 => by
              have := hcol1_eq _ (subPack_lt h1') _ (subPack_lt hsep1_mem) heq1
                (by rw [subUnpack_pack h1', hx2_spec.2.2]; exact hs2)
              rw [subUnpack_pack h1', subUnpack_pack hsep1_mem, hsep1_cD, hx2_spec.2.2] at this
              exact hs2 this
            by_cases h10 : x1 / 4 ∈ S0 <;> by_cases h20 : x2 / 4 ∈ S0
            · rw [ite_eq_left h10, ite_eq_left h20] at heq
              have hdrop_eq : c0 (subPack S0 x1) = c0 (subPack S0 x2) := by
                have := hne0_1 h10; have := hne0_2 h20
                dsimp only [drop0] at heq; split at heq <;> split at heq <;> omega
              have hcd := hcol0_eq _ (subPack_lt h10) _ (subPack_lt h20) hdrop_eq
                (by rw [subUnpack_pack h10, hx1_spec.2.2]; exact hs1)
              rw [subUnpack_pack h10, subUnpack_pack h20, hx1_spec.2.2, hx2_spec.2.2] at hcd
              exact hcd
            · rw [ite_eq_left h10, ite_eq_right h20] at heq
              have hc0_lt : c0 (subPack S0 x1) < F0 := hc0b _ (List.mem_range.mpr (subPack_lt h10))
              have := hne0_1 h10
              dsimp only [drop0] at heq; split at heq <;> omega
            · rw [ite_eq_right h10, ite_eq_left h20] at heq
              have hc0_lt : c0 (subPack S0 x2) < F0 := hc0b _ (List.mem_range.mpr (subPack_lt h20))
              have := hne0_2 h20
              dsimp only [drop0] at heq; split at heq <;> omega
            · rw [ite_eq_right h10, ite_eq_right h20] at heq
              have h11 : x1 / 4 ∈ S1 := hx1_spec.2.1.resolve_left h10
              have h21 : x2 / 4 ∈ S1 := hx2_spec.2.1.resolve_left h20
              have hdrop_eq : c1 (subPack S1 x1) = c1 (subPack S1 x2) := by
                have := hne1_1 h11; have := hne1_2 h21
                dsimp only [drop1] at heq; split at heq <;> split at heq <;> omega
              have hcd := hcol1_eq _ (subPack_lt h11) _ (subPack_lt h21) hdrop_eq
                (by rw [subUnpack_pack h11, hx1_spec.2.2]; exact hs1)
              rw [subUnpack_pack h11, subUnpack_pack h21, hx1_spec.2.2, hx2_spec.2.2] at hcd
              exact hcd
      have hF0_eq : F0 = S0.length + 2 := by omega
      have hF1_eq : F1 = S1.length + 2 := by omega
      let D0 : Diagram := {
        n := S0.length, pos := hS0_pos,
        sign := fun u => D.sign (S0[u]?.getD 0),
        mate := m0, mate_lt := hm0_lt, mate_inv := hm0_inv, mate_ne := hm0_ne,
        mate_alt := hm0_alt, connected := hm0_conn,
        spherical := by unfold Spherical; rw [← hF0_eq]; exact ⟨c0, hc0b, hc0s, hc0e⟩ }
      let D1 : Diagram := {
        n := S1.length, pos := hS1_pos,
        sign := fun u => D.sign (S1[u]?.getD 0),
        mate := m1, mate_lt := hm1_lt, mate_inv := hm1_inv, mate_ne := hm1_ne,
        mate_alt := hm1_alt, connected := hm1_conn,
        spherical := by unfold Spherical; rw [← hF1_eq]; exact ⟨c1, hc1b, hc1s, hc1e⟩ }
      exact ⟨D0, D1, hv, f, hpart, hp0_mem, hq0_mem, hp1_mem, hq1_mem, hface,
        rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Combined curl existence theorem**: if a diagram `D` has a nugatory crossing `v`,
and whenever `D` splits as a connected sum `D0 # D1` at `v` one of the two lobes has
every crossing nugatory, then `D` contains a curl `w < D.n`. -/
theorem exists_curl_of_nugatory {D : Diagram} {v : Nat} (hnug : D.IsNugatory v)
    (hprime : ∀ D0 D1 : Diagram, IsConnectedSumAt D v D0 D1 →
      (∀ x < D0.n, D0.IsNugatory x) ∨ (∀ x < D1.n, D1.IsNugatory x)) :
    ∃ w < D.n, D.IsCurl w := by
  rcases splitNugatory D v hnug with hcurl | ⟨D0, D1, hcs⟩
  · exact ⟨v, hnug.1, hcurl⟩
  · obtain ⟨hv, f, hpart, hp0_mem, hq0_mem, hp1_mem, hq1_mem, _,
      hn0, hsign0, hmate0, hn1, hsign1, hmate1⟩ := hcs
    let S0 := (List.range D.n).filter fun u => u != v && f u == false
    let S1 := (List.range D.n).filter fun u => u != v && f u == true
    let p0 := D.mate (4 * v + 0)
    let q0 := D.mate (4 * v + overOut D.sign v)
    let p1 := D.mate (4 * v + overIn D.sign v)
    let q1 := D.mate (4 * v + 2)
    have hnd0 : S0.Nodup := List.nodup_range.filter _
    have hnd1 : S1.Nodup := List.nodup_range.filter _
    rcases hprime D0 D1 ⟨hv, f, hpart, hp0_mem, hq0_mem, hp1_mem, hq1_mem, ‹_›,
        hn0, hsign0, hmate0, hn1, hsign1, hmate1⟩ with hall0 | hall1
    · -- Every crossing of D0 is nugatory; apply exists_curl_avoiding_edge avoiding (subPack S0 p0, subPack S0 q0)!
      have hp_lt : subPack S0 p0 < 4 * D0.n := hn0.symm ▸ subPack_lt hp0_mem
      obtain ⟨x, hx, d, hd_in, hdx, hsn, hne_p, hne_q, hso_ne_p, hso_ne_q⟩ :=
        exists_curl_avoiding_edge D0 (subPack S0 p0) hp_lt hall0
      have hd_lt : d < 4 * S0.length := hn0 ▸ (D0.mem_inDarts_iff.mp hd_in).1
      have hu_mem : subUnpack S0 d / 4 ∈ S0 := by
        rw [subUnpack_div]
        have hi : d / 4 < S0.length := by omega
        rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
      have hu_lt : subUnpack S0 d / 4 < D.n := List.mem_range.mp (List.mem_filter.mp hu_mem).1
      have hsign_eq : D0.sign (d / 4) = D.sign (subUnpack S0 d / 4) := by
        rw [subUnpack_div]; exact hsign0 (d / 4) (by omega)
      have hd_in_D : subUnpack S0 d ∈ D.inDarts := by
        rw [Diagram.mem_inDarts_iff]
        refine ⟨by rw [subUnpack_div] at hu_lt; unfold subUnpack; omega, ?_⟩
        have hib := (D0.mem_inDarts_iff.mp hd_in).2
        unfold isInBool overIn at hib ⊢
        rw [subUnpack_mod4, ← hsign_eq]; exact hib
      have hso_eq : subUnpack S0 (smoothOut D0.sign d) = smoothOut D.sign (subUnpack S0 d) := by
        have hsg : D0.sign (d / 4) = D.sign (S0[d / 4]?.getD 0) := by
          rw [subUnpack_div] at hsign_eq; exact hsign_eq
        unfold smoothOut overOut subUnpack
        have h1 : (4 * S0[d / 4]?.getD 0 + d % 4) % 4 = d % 4 := by omega
        have h2 : (4 * S0[d / 4]?.getD 0 + d % 4) / 4 = S0[d / 4]?.getD 0 := by omega
        rw [h1, h2, ← hsg]
        split
        · cases hs : D0.sign (d / 4) <;>
          (have ha : (4 * (d / 4) + 1) / 4 = d / 4 := by omega;
           have hb : (4 * (d / 4) + 1) % 4 = 1 := by omega;
           have hc : (4 * (d / 4) + 3) / 4 = d / 4 := by omega;
           have hd' : (4 * (d / 4) + 3) % 4 = 3 := by omega;
           simp [ha, hb, hc, hd'])
        · have ha : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
          have hb : (4 * (d / 4) + 2) % 4 = 2 := by omega
          simp [ha, hb]
      have hmp0_eq : D0.mate (subPack S0 p0) = subPack S0 q0 := by
        rw [hmate0 _ hp_lt, subUnpack_pack hp0_mem]
        unfold splice; simp only [beq_self_eq_true, ↓reduceIte]; rfl
      have hso_ne_p0 : smoothOut D.sign (subUnpack S0 d) ≠ p0 := fun h => hso_ne_p (by
        have := congrArg (subPack S0) (hso_eq.trans h)
        rwa [subPack_unPack hnd0 (smoothOut_lt D0.sign hd_lt)] at this)
      have hso_ne_q0 : smoothOut D.sign (subUnpack S0 d) ≠ q0 := fun h => hso_ne_q (by
        rw [hmp0_eq]
        have := congrArg (subPack S0) (hso_eq.trans h)
        rwa [subPack_unPack hnd0 (smoothOut_lt D0.sign hd_lt)] at this)
      have hsn_D : D.seifertNext (subUnpack S0 d) = subUnpack S0 d := by
        have hm_d0 := hmate0 (smoothOut D0.sign d) (hn0.symm ▸ smoothOut_lt D0.sign hd_lt)
        change D0.mate (smoothOut D0.sign d) = d at hsn
        rw [hsn] at hm_d0
        have := congrArg (subUnpack S0) hm_d0.symm
        rw [hso_eq] at this
        have hsp_eq : splice D.mate p0 q0 (smoothOut D.sign (subUnpack S0 d)) = D.mate (smoothOut D.sign (subUnpack S0 d)) := by
          unfold splice; simp [beq_false_of_ne hso_ne_p0, beq_false_of_ne hso_ne_q0]
        rw [hsp_eq] at this
        have hm_mem : D.mate (smoothOut D.sign (subUnpack S0 d)) / 4 ∈ S0 := by
          have hso_lt_D : smoothOut D.sign (subUnpack S0 d) < 4 * D.n := smoothOut_lt D.sign (D.mem_inDarts_iff.mp hd_in_D).1
          have hso_div : smoothOut D.sign (subUnpack S0 d) / 4 ∈ S0 := by rw [smoothOut_div]; exact hu_mem
          have hxv : smoothOut D.sign (subUnpack S0 d) / 4 ≠ v := by
            have := (List.mem_filter.mp hso_div).2; simp at this; exact this.1
          have hfx : f (smoothOut D.sign (subUnpack S0 d) / 4) = false := by
            have := (List.mem_filter.mp hso_div).2; simp at this; exact this.2
          have hmv : D.mate (smoothOut D.sign (subUnpack S0 d)) / 4 ≠ v := by
            intro hmveq
            have h4 : D.mate (smoothOut D.sign (subUnpack S0 d)) = 4 * v + 0 ∨
                      D.mate (smoothOut D.sign (subUnpack S0 d)) = 4 * v + overOut D.sign v ∨
                      D.mate (smoothOut D.sign (subUnpack S0 d)) = 4 * v + overIn D.sign v ∨
                      D.mate (smoothOut D.sign (subUnpack S0 d)) = 4 * v + 2 := by
              unfold overIn overOut; rcases bool_false_or_true (D.sign v) with hs | hs <;> simp [hs] <;> omega
            rcases h4 with h | h | h | h
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this; exact hso_ne_p0 this
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this; exact hso_ne_q0 this
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this
              have hp1f : f (p1 / 4) = true := by have := (List.mem_filter.mp hp1_mem).2; simp at this; exact this.2
              rw [this, hp1f] at hfx; cases hfx
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this
              have hq1f : f (q1 / 4) = true := by have := (List.mem_filter.mp hq1_mem).2; simp at this; exact this.2
              rw [this, hq1f] at hfx; cases hfx
          have hfm := (hpart _ hso_lt_D hxv hmv).symm.trans hfx
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := D.mate_lt _ hso_lt_D; omega), by simp [hmv, hfm]⟩
        rwa [subUnpack_pack hm_mem] at this
      exact ⟨subUnpack S0 d / 4, hu_lt, hu_lt, subUnpack S0 d, hd_in_D, rfl, hsn_D⟩
    · -- Symmetric case: every crossing of D1 is nugatory!
      have hp_lt : subPack S1 p1 < 4 * D1.n := hn1.symm ▸ subPack_lt hp1_mem
      obtain ⟨x, hx, d, hd_in, hdx, hsn, hne_p, hne_q, hso_ne_p, hso_ne_q⟩ :=
        exists_curl_avoiding_edge D1 (subPack S1 p1) hp_lt hall1
      have hd_lt : d < 4 * S1.length := hn1 ▸ (D1.mem_inDarts_iff.mp hd_in).1
      have hu_mem : subUnpack S1 d / 4 ∈ S1 := by
        rw [subUnpack_div]
        have hi : d / 4 < S1.length := by omega
        rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
      have hu_lt : subUnpack S1 d / 4 < D.n := List.mem_range.mp (List.mem_filter.mp hu_mem).1
      have hsign_eq : D1.sign (d / 4) = D.sign (subUnpack S1 d / 4) := by
        rw [subUnpack_div]; exact hsign1 (d / 4) (by omega)
      have hd_in_D : subUnpack S1 d ∈ D.inDarts := by
        rw [Diagram.mem_inDarts_iff]
        refine ⟨by rw [subUnpack_div] at hu_lt; unfold subUnpack; omega, ?_⟩
        have hib := (D1.mem_inDarts_iff.mp hd_in).2
        unfold isInBool overIn at hib ⊢
        rw [subUnpack_mod4, ← hsign_eq]; exact hib
      have hso_eq : subUnpack S1 (smoothOut D1.sign d) = smoothOut D.sign (subUnpack S1 d) := by
        have hsg : D1.sign (d / 4) = D.sign (S1[d / 4]?.getD 0) := by
          rw [subUnpack_div] at hsign_eq; exact hsign_eq
        unfold smoothOut overOut subUnpack
        have h1 : (4 * S1[d / 4]?.getD 0 + d % 4) % 4 = d % 4 := by omega
        have h2 : (4 * S1[d / 4]?.getD 0 + d % 4) / 4 = S1[d / 4]?.getD 0 := by omega
        rw [h1, h2, ← hsg]
        split
        · cases hs : D1.sign (d / 4) <;>
          (have ha : (4 * (d / 4) + 1) / 4 = d / 4 := by omega;
           have hb : (4 * (d / 4) + 1) % 4 = 1 := by omega;
           have hc : (4 * (d / 4) + 3) / 4 = d / 4 := by omega;
           have hd' : (4 * (d / 4) + 3) % 4 = 3 := by omega;
           simp [ha, hb, hc, hd'])
        · have ha : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
          have hb : (4 * (d / 4) + 2) % 4 = 2 := by omega
          simp [ha, hb]
      have hmp1_eq : D1.mate (subPack S1 p1) = subPack S1 q1 := by
        rw [hmate1 _ hp_lt, subUnpack_pack hp1_mem]
        unfold splice; simp only [beq_self_eq_true, ↓reduceIte]; rfl
      have hso_ne_p1 : smoothOut D.sign (subUnpack S1 d) ≠ p1 := fun h => hso_ne_p (by
        have := congrArg (subPack S1) (hso_eq.trans h)
        rwa [subPack_unPack hnd1 (smoothOut_lt D1.sign hd_lt)] at this)
      have hso_ne_q1 : smoothOut D.sign (subUnpack S1 d) ≠ q1 := fun h => hso_ne_q (by
        rw [hmp1_eq]
        have := congrArg (subPack S1) (hso_eq.trans h)
        rwa [subPack_unPack hnd1 (smoothOut_lt D1.sign hd_lt)] at this)
      have hsn_D : D.seifertNext (subUnpack S1 d) = subUnpack S1 d := by
        have hm_d1 := hmate1 (smoothOut D1.sign d) (hn1.symm ▸ smoothOut_lt D1.sign hd_lt)
        change D1.mate (smoothOut D1.sign d) = d at hsn
        rw [hsn] at hm_d1
        have := congrArg (subUnpack S1) hm_d1.symm
        rw [hso_eq] at this
        have hsp_eq : splice D.mate p1 q1 (smoothOut D.sign (subUnpack S1 d)) = D.mate (smoothOut D.sign (subUnpack S1 d)) := by
          unfold splice; simp [beq_false_of_ne hso_ne_p1, beq_false_of_ne hso_ne_q1]
        rw [hsp_eq] at this
        have hm_mem : D.mate (smoothOut D.sign (subUnpack S1 d)) / 4 ∈ S1 := by
          have hso_lt_D : smoothOut D.sign (subUnpack S1 d) < 4 * D.n := smoothOut_lt D.sign (D.mem_inDarts_iff.mp hd_in_D).1
          have hso_div : smoothOut D.sign (subUnpack S1 d) / 4 ∈ S1 := by rw [smoothOut_div]; exact hu_mem
          have hxv : smoothOut D.sign (subUnpack S1 d) / 4 ≠ v := by
            have := (List.mem_filter.mp hso_div).2; simp at this; exact this.1
          have hfx : f (smoothOut D.sign (subUnpack S1 d) / 4) = true := by
            have := (List.mem_filter.mp hso_div).2; simp at this; exact this.2
          have hmv : D.mate (smoothOut D.sign (subUnpack S1 d)) / 4 ≠ v := by
            intro hmveq
            have h4 : D.mate (smoothOut D.sign (subUnpack S1 d)) = 4 * v + 0 ∨
                      D.mate (smoothOut D.sign (subUnpack S1 d)) = 4 * v + overOut D.sign v ∨
                      D.mate (smoothOut D.sign (subUnpack S1 d)) = 4 * v + overIn D.sign v ∨
                      D.mate (smoothOut D.sign (subUnpack S1 d)) = 4 * v + 2 := by
              unfold overIn overOut; rcases bool_false_or_true (D.sign v) with hs | hs <;> simp [hs] <;> omega
            rcases h4 with h | h | h | h
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this
              have hp0f : f (p0 / 4) = false := by have := (List.mem_filter.mp hp0_mem).2; simp at this; exact this.2
              rw [this, hp0f] at hfx; cases hfx
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this
              have hq0f : f (q0 / 4) = false := by have := (List.mem_filter.mp hq0_mem).2; simp at this; exact this.2
              rw [this, hq0f] at hfx; cases hfx
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this; exact hso_ne_p1 this
            · have := congrArg D.mate h; rw [D.mate_inv _ hso_lt_D] at this; exact hso_ne_q1 this
          have hfm := (hpart _ hso_lt_D hxv hmv).symm.trans hfx
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := D.mate_lt _ hso_lt_D; omega), by simp [hmv, hfm]⟩
        rwa [subUnpack_pack hm_mem] at this
      exact ⟨subUnpack S1 d / 4, hu_lt, hu_lt, subUnpack S1 d, hd_in_D, rfl, hsn_D⟩

end Diag
