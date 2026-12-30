import Diagram
import RibbonEuler

/-!
Curl deletion, swap-curl commutation, nugatory splitting (using the Euler bound
from `RibbonEuler`), and the minimal-component curl existence theorem.
-/
namespace Diag
open Ribbon

/-! ### Reindexing vertices and darts when deleting a crossing `v` -/

def skipIdx (v u : Nat) : Nat := if u < v then u else u - 1
def unskipIdx (v u : Nat) : Nat := if u < v then u else u + 1

def skipDart (v d : Nat) : Nat := 4 * skipIdx v (d / 4) + d % 4
def unskipDart (v d : Nat) : Nat := 4 * unskipIdx v (d / 4) + d % 4

theorem skipIdx_unskipIdx (v u : Nat) : skipIdx v (unskipIdx v u) = u := by
  unfold skipIdx unskipIdx; split <;> (try split) <;> omega

theorem unskipIdx_skipIdx {v u : Nat} (hne : u ≠ v) : unskipIdx v (skipIdx v u) = u := by
  unfold skipIdx unskipIdx; split <;> (try split) <;> omega

theorem skipIdx_lt {n v u : Nat} (hv : v < n) (hu : u < n) (hne : u ≠ v) :
    skipIdx v u < n - 1 := by
  unfold skipIdx; split <;> omega

theorem unskipIdx_lt {n v u : Nat} (hu : u < n - 1) :
    unskipIdx v u < n := by
  unfold unskipIdx; split <;> omega

theorem unskipIdx_ne (v u : Nat) : unskipIdx v u ≠ v := by
  unfold unskipIdx; split <;> omega

theorem skipDart_div (v d : Nat) : skipDart v d / 4 = skipIdx v (d / 4) := by
  unfold skipDart; omega

theorem skipDart_mod4 (v d : Nat) : skipDart v d % 4 = d % 4 := by
  unfold skipDart; omega

theorem skipDart_mod2 (v d : Nat) : skipDart v d % 2 = d % 2 := by
  unfold skipDart; omega

theorem unskipDart_div (v d : Nat) : unskipDart v d / 4 = unskipIdx v (d / 4) := by
  unfold unskipDart; omega

theorem unskipDart_mod4 (v d : Nat) : unskipDart v d % 4 = d % 4 := by
  unfold unskipDart; omega

theorem unskipDart_mod2 (v d : Nat) : unskipDart v d % 2 = d % 2 := by
  unfold unskipDart; omega

theorem skipDart_unskipDart (v d : Nat) : skipDart v (unskipDart v d) = d := by
  unfold skipDart unskipDart
  have h1 : (4 * unskipIdx v (d / 4) + d % 4) / 4 = unskipIdx v (d / 4) := by omega
  have h2 : (4 * unskipIdx v (d / 4) + d % 4) % 4 = d % 4 := by omega
  rw [h1, h2, skipIdx_unskipIdx]; omega

theorem unskipDart_skipDart {v d : Nat} (hne : d / 4 ≠ v) :
    unskipDart v (skipDart v d) = d := by
  unfold skipDart unskipDart
  have h1 : (4 * skipIdx v (d / 4) + d % 4) / 4 = skipIdx v (d / 4) := by omega
  have h2 : (4 * skipIdx v (d / 4) + d % 4) % 4 = d % 4 := by omega
  rw [h1, h2, unskipIdx_skipIdx hne]; omega

theorem skipDart_lt {n v d : Nat} (hv : v < n) (hd : d < 4 * n) (hne : d / 4 ≠ v) :
    skipDart v d < 4 * (n - 1) := by
  unfold skipDart
  have := skipIdx_lt hv (by omega : d / 4 < n) hne
  omega

theorem unskipDart_lt {n v d : Nat} (hd : d < 4 * (n - 1)) :
    unskipDart v d < 4 * n := by
  unfold unskipDart
  have := unskipIdx_lt (n := n) (v := v) (by omega : d / 4 < n - 1)
  omega

theorem unskipDart_div_ne (v d : Nat) : unskipDart v d / 4 ≠ v := by
  rw [unskipDart_div]; exact unskipIdx_ne v (d / 4)

theorem skipDart_turn (v d k : Nat) : skipDart v (turn d k) = turn (skipDart v d) k := by
  unfold skipDart turn
  have h1 : (4 * (d / 4) + (d + k) % 4) / 4 = d / 4 := by omega
  have h2 : (4 * (d / 4) + (d + k) % 4) % 4 = (d + k) % 4 := by omega
  have h3 : (4 * skipIdx v (d / 4) + d % 4) / 4 = skipIdx v (d / 4) := by omega
  have h4 : (4 * skipIdx v (d / 4) + d % 4 + k) % 4 = (d + k) % 4 := by omega
  rw [h1, h2, h3, h4]

theorem unskipDart_turn (v d k : Nat) : unskipDart v (turn d k) = turn (unskipDart v d) k := by
  unfold unskipDart turn
  have h1 : (4 * (d / 4) + (d + k) % 4) / 4 = d / 4 := by omega
  have h2 : (4 * (d / 4) + (d + k) % 4) % 4 = (d + k) % 4 := by omega
  have h3 : (4 * unskipIdx v (d / 4) + d % 4) / 4 = unskipIdx v (d / 4) := by omega
  have h4 : (4 * unskipIdx v (d / 4) + d % 4 + k) % 4 = (d + k) % 4 := by omega
  rw [h1, h2, h3, h4]

theorem isInBool_unskip (sign : Nat → Bool) (v d : Nat) :
    isInBool (fun u => sign (unskipIdx v u)) d = isInBool sign (unskipDart v d) := by
  unfold isInBool overIn
  rw [unskipDart_mod4, unskipDart_div]

theorem isOutBool_unskip (sign : Nat → Bool) (v d : Nat) :
    isOutBool (fun u => sign (unskipIdx v u)) d = isOutBool sign (unskipDart v d) := by
  unfold isOutBool overOut
  rw [unskipDart_mod4, unskipDart_div]

theorem side_unskip (sign : Nat → Bool) (v d : Nat) :
    side (fun u => sign (unskipIdx v u)) d = side sign (unskipDart v d) := by
  unfold side
  rw [unskipDart_mod4, unskipDart_div]

theorem smoothOut_unskip (sign : Nat → Bool) (v d : Nat) :
    unskipDart v (smoothOut (fun u => sign (unskipIdx v u)) d) =
    smoothOut sign (unskipDart v d) := by
  unfold smoothOut overOut unskipDart
  have h1 : (4 * unskipIdx v (d / 4) + d % 4) % 4 = d % 4 := by omega
  have h2 : (4 * unskipIdx v (d / 4) + d % 4) / 4 = unskipIdx v (d / 4) := by omega
  rw [h1, h2]
  split
  · cases hs : sign (unskipIdx v (d / 4))
    · have hc : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
      have hd : (4 * (d / 4) + 3) % 4 = 3 := by omega
      simp [hs, hc, hd]
    · have ha : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
      have hb : (4 * (d / 4) + 1) % 4 = 1 := by omega
      simp [hs, ha, hb]
  · have ha : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
    have hb : (4 * (d / 4) + 2) % 4 = 2 := by omega
    simp [ha, hb]

/-! ### Explicit curl darts and curl deletion -/

/-- The canonical loop incoming dart at crossing `v` (deterministic). -/
def curlLoopIn (D : Diagram) (v : Nat) : Nat :=
  if D.seifertNext (4 * v) == 4 * v then 4 * v else 4 * v + overIn D.sign v

/-- The non-loop incoming dart at crossing `v`. -/
def curlPassIn (D : Diagram) (v : Nat) : Nat :=
  if D.seifertNext (4 * v) == 4 * v then 4 * v + overIn D.sign v else 4 * v

/-- The monogon dart of a curl at `v`: fixed by `faceNext D.mate`. -/
def curlMono (D : Diagram) (v : Nat) : Nat :=
  let d := curlLoopIn D v
  if side D.sign d then d else smoothOut D.sign d

theorem repeat_succ_left (f : Nat → Nat) (k x : Nat) :
    Nat.repeat f (k + 1) x = Nat.repeat f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => show f (Nat.repeat f (k + 1) x) = f (Nat.repeat f k (f x)); rw [ih]

theorem nodup_sub_pair_length {L : List Nat} {a b : Nat}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x = a ∨ x = b) : L.length ≤ 2 := by
  cases L with
  | nil => simp
  | cons x1 t1 =>
    cases t1 with
    | nil => simp
    | cons x2 t2 =>
      cases t2 with
      | nil => simp
      | cons x3 t3 =>
        have h12 : x1 ≠ x2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        have h13 : x1 ≠ x3 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have h23 : x2 ≠ x3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ List.mem_cons_self ..)
        rcases hsub x1 (by simp) with rfl | rfl <;>
        rcases hsub x2 (by simp) with rfl | rfl <;>
        rcases hsub x3 (by simp) with rfl | rfl <;>
        first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim

theorem curlLoopIn_spec {D : Diagram} {v : Nat} (hc : D.IsCurl v) :
    curlLoopIn D v ∈ D.inDarts ∧
    curlLoopIn D v / 4 = v ∧
    D.seifertNext (curlLoopIn D v) = curlLoopIn D v := by
  obtain ⟨hv, d, hd, hdv, hsn⟩ := hc
  rw [Diagram.mem_inDarts_iff] at hd
  have hcases : d = 4 * v ∨ d = 4 * v + overIn D.sign v := by
    have := hd.2; unfold isInBool overIn at this
    rw [hdv] at this
    cases hs : D.sign v <;> simp [hs, overIn] at this ⊢ <;> omega
  unfold curlLoopIn
  split
  · rename_i h0
    have heq : D.seifertNext (4 * v) = 4 * v := eq_of_beq h0
    refine ⟨?_, by omega, heq⟩
    rw [Diagram.mem_inDarts_iff]
    exact ⟨by omega, by unfold isInBool; simp⟩
  · rename_i h0
    rcases hcases with rfl | rfl
    · exact absurd (beq_iff_eq.mpr hsn) h0
    · refine ⟨?_, by unfold overIn; split <;> omega, hsn⟩
      rw [Diagram.mem_inDarts_iff]
      exact ⟨by unfold overIn; split <;> omega, hd.2⟩

theorem curlLoopIn_mate_out {D : Diagram} {v : Nat} (hc : D.IsCurl v) :
    D.mate (smoothOut D.sign (curlLoopIn D v)) = curlLoopIn D v :=
  (curlLoopIn_spec hc).2.2

theorem curlLoopIn_mate {D : Diagram} {v : Nat} (hc : D.IsCurl v) :
    D.mate (curlLoopIn D v) = smoothOut D.sign (curlLoopIn D v) := by
  have hlt := (D.mem_inDarts_iff.mp (curlLoopIn_spec hc).1).1
  have := congrArg D.mate (curlLoopIn_mate_out hc)
  rw [D.mate_inv _ (smoothOut_lt D.sign hlt)] at this
  exact this.symm

theorem darts_at_v (D : Diagram) (v d : Nat) (hdv : d / 4 = v) :
    d = curlLoopIn D v ∨ d = smoothOut D.sign (curlLoopIn D v) ∨
    d = curlPassIn D v ∨ d = smoothOut D.sign (curlPassIn D v) := by
  unfold curlLoopIn curlPassIn smoothOut overIn overOut
  have h0d : (4 * v) / 4 = v := by omega
  have h1d : (4 * v + 1) / 4 = v := by omega
  have h3d : (4 * v + 3) / 4 = v := by omega
  have h1m : (4 * v + 1) % 4 = 1 := by omega
  have h3m : (4 * v + 3) % 4 = 3 := by omega
  split <;> cases hs : D.sign v <;> simp [hs, h0d, h1d, h3d, h1m, h3m] <;> omega

theorem inDarts_at_v (D : Diagram) (v d : Nat) (hd : d ∈ D.inDarts) (hdv : d / 4 = v) :
    d = curlLoopIn D v ∨ d = curlPassIn D v := by
  have hib := (D.mem_inDarts_iff.mp hd).2
  unfold isInBool overIn at hib
  rw [hdv] at hib
  unfold curlLoopIn curlPassIn overIn
  split <;> cases hs : D.sign v <;> simp [hs] at hib ⊢ <;> omega

theorem curlPassIn_spec {D : Diagram} {v : Nat} (hv : v < D.n) :
    curlPassIn D v ∈ D.inDarts ∧
    curlPassIn D v / 4 = v ∧
    curlPassIn D v ≠ curlLoopIn D v := by
  unfold curlPassIn curlLoopIn
  split
  · refine ⟨?_, by unfold overIn; split <;> omega, by unfold overIn; split <;> omega⟩
    rw [Diagram.mem_inDarts_iff]
    refine ⟨by unfold overIn; split <;> omega, ?_⟩
    unfold isInBool overIn
    cases hs : D.sign v
    · have h1 : (4 * v + 1) / 4 = v := by omega
      have h2 : (4 * v + 1) % 4 = 1 := by omega
      simp [hs, h1, h2]
    · have h1 : (4 * v + 3) / 4 = v := by omega
      have h2 : (4 * v + 3) % 4 = 3 := by omega
      simp [hs, h1, h2]
  · refine ⟨?_, by omega, by unfold overIn; split <;> omega⟩
    rw [Diagram.mem_inDarts_iff]
    exact ⟨by omega, by unfold isInBool; simp⟩

theorem curl_nonloop_external {D : Diagram} {v : Nat} (hn : 1 < D.n) (hc : D.IsCurl v) :
    D.mate (curlPassIn D v) / 4 ≠ v ∧
    D.mate (smoothOut D.sign (curlPassIn D v)) / 4 ≠ v := by
  have hv := hc.1
  obtain ⟨hl_in, hl_div, _⟩ := curlLoopIn_spec hc
  obtain ⟨hp_in, hp_div, hp_ne⟩ := curlPassIn_spec hv
  have hl_lt := (Diagram.mem_inDarts_iff D |>.mp hl_in).1
  have hl_ib := (Diagram.mem_inDarts_iff D |>.mp hl_in).2
  have hp_lt := (Diagram.mem_inDarts_iff D |>.mp hp_in).1
  have hp_ib := (Diagram.mem_inDarts_iff D |>.mp hp_in).2
  have hl_out_div : smoothOut D.sign (curlLoopIn D v) / 4 = v := by
    rw [smoothOut_div, hl_div]
  have hp_out_div : smoothOut D.sign (curlPassIn D v) / 4 = v := by
    rw [smoothOut_div, hp_div]
  have hl_mate := curlLoopIn_mate hc
  have hl_sn' := curlLoopIn_mate_out hc
  have hex : ∃ u < D.n, u ≠ v := if hv0 : v = 0 then ⟨1, hn, by omega⟩ else ⟨0, by omega, Ne.symm hv0⟩
  obtain ⟨u, hu, huv⟩ := hex
  have hreach := D.connected v hv u hu
  have hex_out : ∃ d < 4 * D.n, d / 4 = v ∧ D.mate d / 4 ≠ v := by
    suffices ∀ x z, Reachable D.n D.mate x z → x ≠ z → ∃ d < 4 * D.n, d / 4 = x ∧ D.mate d / 4 ≠ x from
      this v u hreach (Ne.symm huv)
    intro x z hrc
    induction hrc with
    | refl _ => intro hne; exact (hne rfl).elim
    | @step x y _ hst _ ih =>
      intro hne
      obtain ⟨d, hd, hdx, hmy⟩ := hst
      by_cases hxy : y = x
      · obtain ⟨d', hd', hdx', hmy'⟩ := ih (by omega)
        exact ⟨d', hd', by omega, by omega⟩
      · exact ⟨d, hd, hdx, by omega⟩
  obtain ⟨d0, hd0_lt, hd0_v, hd0_out⟩ := hex_out
  have hpass_ne_out : D.mate (curlPassIn D v) / 4 ≠ v → D.mate (smoothOut D.sign (curlPassIn D v)) / 4 ≠ v := by
    intro h1 h2
    have hcases := darts_at_v D v (D.mate (smoothOut D.sign (curlPassIn D v))) h2
    rcases hcases with heq | heq | heq | heq
    · have := congrArg D.mate heq
      rw [D.mate_inv _ (smoothOut_lt D.sign hp_lt), hl_mate] at this
      have := congrArg (smoothIn D.sign) this
      rw [smoothIn_smoothOut D.sign hp_ib, smoothIn_smoothOut D.sign hl_ib] at this
      exact hp_ne this
    · have := congrArg D.mate heq
      rw [D.mate_inv _ (smoothOut_lt D.sign hp_lt), hl_sn'] at this
      have h1' := smoothOut_isOut D.sign hp_ib
      have h2' := isIn_iff_not_isOut D.sign (curlLoopIn D v)
      rw [hl_ib, ← this, h1'] at h2'; cases h2'
    · have := congrArg D.mate heq
      rw [D.mate_inv _ (smoothOut_lt D.sign hp_lt)] at this
      exact h1 (by rw [← this, hp_out_div])
    · exact D.mate_ne _ (smoothOut_lt D.sign hp_lt) heq
  have hout_ne_pass : D.mate (smoothOut D.sign (curlPassIn D v)) / 4 ≠ v → D.mate (curlPassIn D v) / 4 ≠ v := by
    intro h1 h2
    have hcases := darts_at_v D v (D.mate (curlPassIn D v)) h2
    rcases hcases with heq | heq | heq | heq
    · have := (D.mate_alt (curlPassIn D v) hp_lt).1
      rw [isIn_iff_not_isOut] at hp_ib
      have hout : isOutBool D.sign (curlPassIn D v) = false := by cases h : isOutBool D.sign (curlPassIn D v) <;> simp_all
      rw [heq] at this
      have := this.mpr hl_ib
      simp [hout] at this
    · have := congrArg D.mate heq
      rw [D.mate_inv _ hp_lt, hl_sn'] at this
      exact hp_ne this
    · exact D.mate_ne _ hp_lt heq
    · have := congrArg D.mate heq
      rw [D.mate_inv _ hp_lt] at this
      exact h1 (by rw [← this, hp_div])
  rcases darts_at_v D v d0 hd0_v with rfl | rfl | rfl | rfl
  · exact (hd0_out (by rw [hl_mate, hl_out_div])).elim
  · exact (hd0_out (by rw [hl_sn', hl_div])).elim
  · exact ⟨hd0_out, hpass_ne_out hd0_out⟩
  · exact ⟨hout_ne_pass hd0_out, hd0_out⟩

/-- Local structural facts about the 4 darts at a curl `v`:
`d_mono` is fixed by `faceNext`, `turn d_mono 1` is its mate, and `turn d_mono 2, 3`
are the two pass-through darts `{curlPassIn, smoothOut curlPassIn}`. -/
theorem curlMono_spec {D : Diagram} {v : Nat} (hc : D.IsCurl v) :
    let m := curlMono D v
    m / 4 = v ∧
    D.mate m = turn m 1 ∧
    D.mate (turn m 1) = m ∧
    faceNext D.mate m = m ∧
    ((turn m 2 = curlPassIn D v ∧ turn m 3 = smoothOut D.sign (curlPassIn D v)) ∨
     (turn m 2 = smoothOut D.sign (curlPassIn D v) ∧ turn m 3 = curlPassIn D v)) := by
  have hv := hc.1
  obtain ⟨hl_in, hl_div, hl_sn⟩ := curlLoopIn_spec hc
  have hl_lt := (Diagram.mem_inDarts_iff D |>.mp hl_in).1
  have hl_mate : D.mate (curlLoopIn D v) = smoothOut D.sign (curlLoopIn D v) := by
    have := congrArg D.mate hl_sn
    unfold Diagram.seifertNext at this
    rw [D.mate_inv _ (smoothOut_lt D.sign hl_lt)] at this
    exact this.symm
  have hl_sn' : D.mate (smoothOut D.sign (curlLoopIn D v)) = curlLoopIn D v := hl_sn
  -- Case split on the 4 possible configurations of (curlLoopIn, sign v)
  dsimp only
  unfold curlMono curlLoopIn at hl_mate hl_sn' ⊢
  unfold curlPassIn
  by_cases h0 : (D.seifertNext (4 * v) == 4 * v) = true
  · simp only [h0, ↓reduceIte] at hl_mate hl_sn' ⊢
    cases hs : D.sign v
    · -- sign = false: loopIn = 4v, smoothOut = 4v+3, side = false, m = 4v+3
      have hdiv0 : (4 * v) / 4 = v := by omega
      have hdiv3 : (4 * v + 3) / 4 = v := by omega
      have hso : smoothOut D.sign (4 * v) = 4 * v + 3 := by
        unfold smoothOut overOut; simp [hdiv0, hs]
      have hside : side D.sign (4 * v) = false := by
        unfold side; simp [hdiv0, hs]
      rw [hso] at hl_mate hl_sn' ⊢
      simp only [hside, Bool.false_eq_true, ↓reduceIte]
      have ht1 : turn (4 * v + 3) 1 = 4 * v := by unfold turn; omega
      have ht2 : turn (4 * v + 3) 2 = 4 * v + 1 := by unfold turn; omega
      have ht3 : turn (4 * v + 3) 3 = 4 * v + 2 := by unfold turn; omega
      have hoi : overIn D.sign v = 1 := by unfold overIn; simp [hs]
      have hso2 : smoothOut D.sign (4 * v + 1) = 4 * v + 2 := by
        unfold smoothOut overOut
        have : (4 * v + 1) % 4 = 1 := by omega
        have : (4 * v + 1) / 4 = v := by omega
        simp [*]
      rw [ht1, ht2, ht3, hoi, hso2]
      refine ⟨hdiv3, hl_sn', hl_mate, ?_, Or.inl ⟨rfl, rfl⟩⟩
      unfold faceNext; rw [hl_sn']; unfold turn; omega
    · -- sign = true: loopIn = 4v, smoothOut = 4v+1, side = true, m = 4v
      have hdiv0 : (4 * v) / 4 = v := by omega
      have hso : smoothOut D.sign (4 * v) = 4 * v + 1 := by
        unfold smoothOut overOut; simp [hdiv0, hs]
      have hside : side D.sign (4 * v) = true := by
        unfold side; simp [hdiv0, hs]
      rw [hso] at hl_mate hl_sn' ⊢
      simp only [hside, ↓reduceIte]
      have ht1 : turn (4 * v) 1 = 4 * v + 1 := by unfold turn; omega
      have ht2 : turn (4 * v) 2 = 4 * v + 2 := by unfold turn; omega
      have ht3 : turn (4 * v) 3 = 4 * v + 3 := by unfold turn; omega
      have hoi : overIn D.sign v = 3 := by unfold overIn; simp [hs]
      have hso2 : smoothOut D.sign (4 * v + 3) = 4 * v + 2 := by
        unfold smoothOut overOut
        have : (4 * v + 3) % 4 = 3 := by omega
        have : (4 * v + 3) / 4 = v := by omega
        simp [*]
      rw [ht1, ht2, ht3, hoi, hso2]
      refine ⟨hdiv0, hl_mate, hl_sn', ?_, Or.inr ⟨rfl, rfl⟩⟩
      unfold faceNext; rw [hl_mate]; unfold turn; omega
  · simp only [h0, ↓reduceIte, Bool.false_eq_true] at hl_mate hl_sn' ⊢
    -- loopIn = 4*v + overIn
    cases hs : D.sign v
    · -- sign = false: loopIn = 4v+1, smoothOut = 4v+2, side = true, m = 4v+1
      have hoi : overIn D.sign v = 1 := by unfold overIn; simp [hs]
      have hdiv1 : (4 * v + 1) / 4 = v := by omega
      have hmod1 : (4 * v + 1) % 4 = 1 := by omega
      have hdiv0 : (4 * v) / 4 = v := by omega
      rw [hoi] at hl_mate hl_sn' ⊢
      have hso : smoothOut D.sign (4 * v + 1) = 4 * v + 2 := by
        unfold smoothOut overOut; simp [hmod1, hdiv1]
      have hside : side D.sign (4 * v + 1) = true := by
        unfold side; simp [hdiv1, hmod1, hs]
      rw [hso] at hl_mate hl_sn' ⊢
      simp only [hside, ↓reduceIte]
      have ht1 : turn (4 * v + 1) 1 = 4 * v + 2 := by unfold turn; omega
      have ht2 : turn (4 * v + 1) 2 = 4 * v + 3 := by unfold turn; omega
      have ht3 : turn (4 * v + 1) 3 = 4 * v := by unfold turn; omega
      have hso2 : smoothOut D.sign (4 * v) = 4 * v + 3 := by
        unfold smoothOut overOut; simp [hdiv0, hs]
      rw [ht1, ht2, ht3, hso2]
      refine ⟨hdiv1, hl_mate, hl_sn', ?_, Or.inr ⟨rfl, rfl⟩⟩
      unfold faceNext; rw [hl_mate]; unfold turn; omega
    · -- sign = true: loopIn = 4v+3, smoothOut = 4v+2, side = false, m = 4v+2
      have hoi : overIn D.sign v = 3 := by unfold overIn; simp [hs]
      have hdiv3 : (4 * v + 3) / 4 = v := by omega
      have hmod3 : (4 * v + 3) % 4 = 3 := by omega
      have hdiv2 : (4 * v + 2) / 4 = v := by omega
      have hdiv0 : (4 * v) / 4 = v := by omega
      rw [hoi] at hl_mate hl_sn' ⊢
      have hso : smoothOut D.sign (4 * v + 3) = 4 * v + 2 := by
        unfold smoothOut overOut; simp [hmod3, hdiv3]
      have hside : side D.sign (4 * v + 3) = false := by
        unfold side; simp [hdiv3, hmod3, hs]
      rw [hso] at hl_mate hl_sn' ⊢
      simp only [hside, Bool.false_eq_true, ↓reduceIte]
      have ht1 : turn (4 * v + 2) 1 = 4 * v + 3 := by unfold turn; omega
      have ht2 : turn (4 * v + 2) 2 = 4 * v := by unfold turn; omega
      have ht3 : turn (4 * v + 2) 3 = 4 * v + 1 := by unfold turn; omega
      have hso2 : smoothOut D.sign (4 * v) = 4 * v + 1 := by
        unfold smoothOut overOut; simp [hdiv0, hs]
      rw [ht1, ht2, ht3, hso2]
      refine ⟨hdiv2, hl_sn', hl_mate, ?_, Or.inl ⟨rfl, rfl⟩⟩
      unfold faceNext; rw [hl_sn']; unfold turn; omega

/-- Splice out crossing `v` on the darts outside `v`. -/
def delMateRaw (D : Diagram) (v : Nat) (x : Nat) : Nat :=
  if x == D.mate (curlPassIn D v) then D.mate (smoothOut D.sign (curlPassIn D v))
  else if x == D.mate (smoothOut D.sign (curlPassIn D v)) then D.mate (curlPassIn D v)
  else D.mate x

/-- Delete a curl at crossing `v` from a diagram with `1 < D.n`, producing a
connected spherical oriented alternating diagram on `D.n - 1` crossings. -/
def Diagram.deleteCurl (D : Diagram) (v : Nat) (hn : 1 < D.n) (hc : D.IsCurl v) : Diagram :=
  let u := D.mate (curlPassIn D v)
  let w := D.mate (smoothOut D.sign (curlPassIn D v))
  have hv : v < D.n := hc.1
  have hp_spec := curlPassIn_spec hv
  have hp_lt : curlPassIn D v < 4 * D.n := (D.mem_inDarts_iff.mp hp_spec.1).1
  have hp_in : isInBool D.sign (curlPassIn D v) = true := (D.mem_inDarts_iff.mp hp_spec.1).2
  have hpo_lt : smoothOut D.sign (curlPassIn D v) < 4 * D.n := smoothOut_lt D.sign hp_lt
  have hpo_out : isOutBool D.sign (smoothOut D.sign (curlPassIn D v)) = true := smoothOut_isOut D.sign hp_in
  have hu_lt : u < 4 * D.n := D.mate_lt _ hp_lt
  have hw_lt : w < 4 * D.n := D.mate_lt _ hpo_lt
  have hext := curl_nonloop_external hn hc
  have hu_ne_v : u / 4 ≠ v := hext.1
  have hw_ne_v : w / 4 ≠ v := hext.2
  have huw_ne : u ≠ w := fun h => by
    have := congrArg D.mate h
    rw [D.mate_inv _ hp_lt, D.mate_inv _ hpo_lt] at this
    have h1 := isIn_iff_not_isOut D.sign (curlPassIn D v)
    rw [hp_in, this, hpo_out] at h1; cases h1
  have hu_out : isOutBool D.sign u = true := by
    have := (D.mate_alt u hu_lt).1
    rw [D.mate_inv _ hp_lt] at this
    exact this.mpr hp_in
  have hw_in : isInBool D.sign w = true := (D.mate_alt _ hpo_lt).1.mp hpo_out
  have huw_mod2 : u % 2 ≠ w % 2 := by
    have h1 := (D.mate_alt _ hp_lt).2
    have h2 := (D.mate_alt _ hpo_lt).2
    have h3 := smoothOut_mod2 D.sign hp_in
    omega
  have hraw_ne_v : ∀ x < 4 * D.n, x / 4 ≠ v → delMateRaw D v x / 4 ≠ v := by
    intro x hx hxv
    unfold delMateRaw
    by_cases hxu : x = u
    · simp only [hxu, u, beq_self_eq_true, ↓reduceIte]; exact hw_ne_v
    · by_cases hxw : x = w
      · simp only [hxw, beq_false_of_ne (Ne.symm huw_ne), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, u, w]; exact hu_ne_v
      · simp only [u, w] at hxu hxw
        simp only [beq_false_of_ne hxu, beq_false_of_ne hxw, Bool.false_eq_true, ↓reduceIte]
        intro hmv
        have hl_div := (curlLoopIn_spec hc).2.1
        have hl_mate := curlLoopIn_mate hc
        have hl_sn' := curlLoopIn_mate_out hc
        rcases darts_at_v D v (D.mate x) hmv with h | h | h | h
        · have := congrArg D.mate h; rw [D.mate_inv x hx, hl_mate] at this
          exact hxv (by rw [this, smoothOut_div, hl_div])
        · have := congrArg D.mate h; rw [D.mate_inv x hx, hl_sn'] at this
          exact hxv (by rw [this, hl_div])
        · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxu this
        · have := congrArg D.mate h; rw [D.mate_inv x hx] at this; exact hxw this
  have hraw_lt : ∀ x < 4 * D.n, delMateRaw D v x < 4 * D.n := by
    intro x hx; unfold delMateRaw
    split
    · exact hw_lt
    · split
      · exact hu_lt
      · exact D.mate_lt x hx
  have hraw_inv : ∀ x < 4 * D.n, x / 4 ≠ v → delMateRaw D v (delMateRaw D v x) = x := by
    intro x hx hxv
    unfold delMateRaw
    by_cases hxu : x = u
    · rw [hxu]; simp only [u, w, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (Ne.symm huw_ne), Bool.false_eq_true]
    · by_cases hxw : x = w
      · rw [hxw]; simp only [u, w, beq_false_of_ne (Ne.symm huw_ne), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [u, w] at hxu hxw
        simp only [beq_false_of_ne hxu, beq_false_of_ne hxw, Bool.false_eq_true, ↓reduceIte]
        have hmu : D.mate x ≠ u := fun h => by
          have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv _ hp_lt] at this
          exact hxv (by rw [this, hp_spec.2.1])
        have hmw : D.mate x ≠ w := fun h => by
          have := congrArg D.mate h; rw [D.mate_inv x hx, D.mate_inv _ hpo_lt] at this
          exact hxv (by rw [this, smoothOut_div, hp_spec.2.1])
        simp only [u, w] at hmu hmw
        simp [beq_false_of_ne hmu, beq_false_of_ne hmw, D.mate_inv x hx]
  { n := D.n - 1
    pos := by omega
    sign := fun y => D.sign (unskipIdx v y)
    mate := fun d => skipDart v (delMateRaw D v (unskipDart v d))
    mate_lt := fun d hd =>
      skipDart_lt hv (hraw_lt _ (unskipDart_lt hd)) (hraw_ne_v _ (unskipDart_lt hd) (unskipDart_div_ne v d))
    mate_inv := fun d hd => by
      have h1 := unskipDart_lt (n := D.n) (v := v) hd
      have h2 := unskipDart_div_ne v d
      rw [unskipDart_skipDart (hraw_ne_v _ h1 h2), hraw_inv _ h1 h2, skipDart_unskipDart]
    mate_ne := fun d hd heq => by
      have h1 := unskipDart_lt (n := D.n) (v := v) hd
      have h2 := unskipDart_div_ne v d
      have := congrArg (unskipDart v) heq
      rw [unskipDart_skipDart (hraw_ne_v _ h1 h2)] at this
      unfold delMateRaw at this
      by_cases hxu : unskipDart v d = u
      · rw [hxu] at this; simp only [u, beq_self_eq_true, ↓reduceIte] at this; exact huw_ne this.symm
      · by_cases hxw : unskipDart v d = w
        · rw [hxw] at this; simp only [u, w, beq_false_of_ne (Ne.symm huw_ne), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at this; exact huw_ne this
        · simp only [u, w] at hxu hxw
          simp only [beq_false_of_ne hxu, beq_false_of_ne hxw, Bool.false_eq_true, ↓reduceIte] at this
          exact D.mate_ne _ h1 this
    mate_alt := fun d hd => by
      have h1 := unskipDart_lt (n := D.n) (v := v) hd
      have h2 := unskipDart_div_ne v d
      have hne_v := hraw_ne_v _ h1 h2
      rw [isOutBool_unskip, isInBool_unskip, unskipDart_skipDart hne_v, skipDart_mod2]
      have hmod_un : d % 2 = unskipDart v d % 2 := (unskipDart_mod2 v d).symm
      rw [hmod_un]
      unfold delMateRaw
      by_cases hxu : unskipDart v d = u
      · rw [hxu]; simp only [u, beq_self_eq_true, ↓reduceIte]
        exact ⟨by simp [u, w, hu_out, hw_in], huw_mod2⟩
      · by_cases hxw : unskipDart v d = w
        · rw [hxw]; simp only [u, w, beq_false_of_ne (Ne.symm huw_ne), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          have hw_not_out : isOutBool D.sign w = false := by
            have := isIn_iff_not_isOut D.sign w; rw [hw_in] at this; cases h : isOutBool D.sign w <;> simp [h] at this ⊢
          have hu_not_in : isInBool D.sign u = false := by
            have := isIn_iff_not_isOut D.sign u; rw [hu_out] at this; exact this
          exact ⟨by simp [u, w, hw_not_out, hu_not_in], Ne.symm huw_mod2⟩
        · simp only [u, w] at hxu hxw
          simp only [beq_false_of_ne hxu, beq_false_of_ne hxw, Bool.false_eq_true, ↓reduceIte]
          exact D.mate_alt _ h1
    connected := fun a ha b hb => by
      -- Any path in D between unskipIdx v a and unskipIdx v b can skip over v using the edge (u, w)
      have ha' : unskipIdx v a < D.n := unskipIdx_lt ha
      have hb' : unskipIdx v b < D.n := unskipIdx_lt hb
      have hpath := D.connected _ ha' _ hb'
      -- Generalize: for any x, y < D.n with x ≠ v, y ≠ v, Reachable D x y → Reachable D' (skipIdx v x) (skipIdx v y)
      suffices hgen : ∀ x y, x < D.n → y < D.n → x ≠ v → y ≠ v →
          Reachable D.n D.mate x y →
          Reachable (D.n - 1) (fun d => skipDart v (delMateRaw D v (unskipDart v d)))
            (skipIdx v x) (skipIdx v y) by
        have := hgen (unskipIdx v a) (unskipIdx v b) ha' hb' (unskipIdx_ne v a) (unskipIdx_ne v b) hpath
        rwa [skipIdx_unskipIdx, skipIdx_unskipIdx] at this
      -- Step helper: from x ≠ v to y ≠ v via one edge avoiding v, or via v (connecting u/4 and w/4)
      have hedge_uw : Reachable (D.n - 1) (fun d => skipDart v (delMateRaw D v (unskipDart v d)))
          (skipIdx v (u / 4)) (skipIdx v (w / 4)) := by
        refine RTC.step ⟨skipDart v u, skipDart_lt hv hu_lt hu_ne_v, ?_, ?_⟩ (RTC.refl _)
        · rw [skipDart_div]
        · dsimp only; rw [unskipDart_skipDart hu_ne_v]
          have : delMateRaw D v u = w := by unfold delMateRaw; simp [u, w]
          rw [this, skipDart_div]
      have hedge_wu : Reachable (D.n - 1) (fun d => skipDart v (delMateRaw D v (unskipDart v d)))
          (skipIdx v (w / 4)) (skipIdx v (u / 4)) := by
        refine RTC.step ⟨skipDart v w, skipDart_lt hv hw_lt hw_ne_v, ?_, ?_⟩ (RTC.refl _)
        · rw [skipDart_div]
        · dsimp only; rw [unskipDart_skipDart hw_ne_v]
          have : delMateRaw D v w = u := by unfold delMateRaw; simp [u, w, beq_false_of_ne (Ne.symm huw_ne)]
          rw [this, skipDart_div]
      -- Any dart at v whose mate is outside v goes to u/4 or w/4
      have hfrom_v : ∀ d < 4 * D.n, d / 4 = v → D.mate d / 4 ≠ v →
          D.mate d / 4 = u / 4 ∨ D.mate d / 4 = w / 4 := by
        intro d _ hdv hmv
        have hl_div := (curlLoopIn_spec hc).2.1
        have hl_mate := curlLoopIn_mate hc
        have hl_sn' := curlLoopIn_mate_out hc
        rcases darts_at_v D v d hdv with rfl | rfl | rfl | rfl
        · exact (hmv (by rw [hl_mate, smoothOut_div, hl_div])).elim
        · exact (hmv (by rw [hl_sn', hl_div])).elim
        · left; rfl
        · right; rfl
      -- Prove by induction on RTC: if x ≠ v, map to skipIdx v x; if x = v, map to skipIdx v (u / 4)!
      let mapV := fun x => if x = v then skipIdx v (u / 4) else skipIdx v x
      have hmap : ∀ x y, Reachable D.n D.mate x y →
          Reachable (D.n - 1) (fun d => skipDart v (delMateRaw D v (unskipDart v d)))
            (mapV x) (mapV y) := by
        intro x y hrc
        induction hrc with
        | refl z => exact RTC.refl _
        | @step x y z hst _ ih =>
          refine rtc_trans ?_ ih
          obtain ⟨d, hd, hdx, hmy⟩ := hst
          by_cases hxv : x = v
          · by_cases hyv : y = v
            · simp [mapV, hxv, hyv]; exact RTC.refl _
            · simp only [mapV, hxv, ↓reduceIte, hyv]
              rcases hfrom_v d hd (hdx.trans hxv) (hmy.symm ▸ hyv) with h | h
              · rw [hmy] at h; rw [h]; exact RTC.refl _
              · rw [hmy] at h; rw [h]; exact hedge_uw
          · by_cases hyv : y = v
            · simp only [mapV, hxv, hyv, ↓reduceIte]
              have hd' := D.mate_lt d hd
              have hinv : D.mate (D.mate d) / 4 = x := by rw [D.mate_inv d hd, hdx]
              rcases hfrom_v (D.mate d) hd' (hmy.trans hyv) (hinv.symm ▸ hxv) with h | h
              · rw [hinv] at h; rw [h]; exact RTC.refl _
              · rw [hinv] at h; rw [h]; exact hedge_wu
            · simp only [mapV, hxv, hyv, ↓reduceIte]
              -- Direct edge between x ≠ v and y ≠ v
              have hdu : d ≠ u := fun h => hyv (by rw [← hmy, h, D.mate_inv _ hp_lt, hp_spec.2.1])
              have hdw : d ≠ w := fun h => hyv (by rw [← hmy, h, D.mate_inv _ hpo_lt, smoothOut_div, hp_spec.2.1])
              refine RTC.step ⟨skipDart v d, skipDart_lt hv hd (hdx.symm ▸ hxv), ?_, ?_⟩ (RTC.refl _)
              · rw [skipDart_div, hdx]
              · rw [unskipDart_skipDart (hdx.symm ▸ hxv)]
                have : delMateRaw D v d = D.mate d := by
                  unfold delMateRaw; simp [u, w, beq_false_of_ne hdu, beq_false_of_ne hdw]
                rw [this, skipDart_div, hmy]
      intro x y _ _ hxv hyv hrc
      have := hmap x y hrc
      simpa [mapV, hxv, hyv] using this
    spherical := by
      -- Drop the monogon face orbit {curlMono D v}; all other (D.n + 1) face orbits restrict bijectively!
      obtain ⟨c, hcb, hcs, hce⟩ := D.spherical
      let m := curlMono D v
      have hms := curlMono_spec hc
      have hm_lt : m < 4 * D.n := by have := hms.1; omega
      have hcm_lt : c m < D.n + 2 := hcb m (List.mem_range.mpr hm_lt)
      let dropC (k : Nat) : Nat := if k < c m then k else k - 1
      let fD := faceNext D.mate
      let fD' := faceNext (fun d => skipDart v (delMateRaw D v (unskipDart v d)))
      -- Show: for every d < 4*(D.n - 1), fD' d corresponds under unskipDart to 1, 2, or 3 steps of fD!
      let x1 := turn m 1
      let x2 := turn m 2
      let x3 := turn m 3
      let p2 := D.mate x2
      let p3 := D.mate x3
      have hx2_lt : x2 < 4 * D.n := turn_lt hm_lt
      have hx3_lt : x3 < 4 * D.n := turn_lt hm_lt
      have hp2_lt : p2 < 4 * D.n := D.mate_lt _ hx2_lt
      have hp3_lt : p3 < 4 * D.n := D.mate_lt _ hx3_lt
      have hp23_uw : (p2 = u ∧ p3 = w) ∨ (p2 = w ∧ p3 = u) := by
        rcases hms.2.2.2.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left; exact ⟨by change D.mate (turn m 2) = D.mate (curlPassIn D v); rw [h2],
                       by change D.mate (turn m 3) = D.mate (smoothOut D.sign (curlPassIn D v)); rw [h3]⟩
        · right; exact ⟨by change D.mate (turn m 2) = D.mate (smoothOut D.sign (curlPassIn D v)); rw [h2],
                        by change D.mate (turn m 3) = D.mate (curlPassIn D v); rw [h3]⟩
      have hp2_ne_v : p2 / 4 ≠ v := by rcases hp23_uw with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hp3_ne_v : p3 / 4 ≠ v := by rcases hp23_uw with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
      have hraw_p2 : delMateRaw D v p2 = p3 := by
        rcases hp23_uw with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3]; unfold delMateRaw; simp [u, w]
        · rw [h2, h3]; unfold delMateRaw; simp [u, w, beq_false_of_ne (Ne.symm huw_ne)]
      have hraw_p3 : delMateRaw D v p3 = p2 := by
        rcases hp23_uw with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3]; unfold delMateRaw; simp [u, w, beq_false_of_ne (Ne.symm huw_ne)]
        · rw [h2, h3]; unfold delMateRaw; simp [u, w]
      -- Key orbit transitions in D around v:
      have hfD_p3 : fD p3 = x2 := by
        show turn (D.mate (D.mate (turn m 3))) 3 = turn m 2
        rw [D.mate_inv _ hx3_lt, turn_add]; unfold turn; omega
      have hfD_x2 : fD x2 = turn p2 3 := rfl
      have hfD_p2 : fD p2 = x1 := by
        show turn (D.mate (D.mate (turn m 2))) 3 = turn m 1
        rw [D.mate_inv _ hx2_lt, turn_add]; unfold turn; omega
      have hfD_x1 : fD x1 = x3 := by
        show turn (D.mate (turn m 1)) 3 = turn m 3
        rw [hms.2.2.1]
      have hfD_x3 : fD x3 = turn p3 3 := rfl
      have hv_darts : ∀ z, z / 4 = v → z = m ∨ z = x1 ∨ z = x2 ∨ z = x3 := by
        intro z hzv
        have hmv := hms.1
        simp only [x1, x2, x3, turn]
        omega
      have hstep_same : ∀ d < 4 * (D.n - 1),
          SameOrbit fD (unskipDart v d) (unskipDart v (fD' d)) := by
        intro d hd
        have h1 := unskipDart_lt (n := D.n) (v := v) hd
        have h2 := unskipDart_div_ne v d
        have hne_v := hraw_ne_v _ h1 h2
        have huf : unskipDart v (fD' d) = turn (delMateRaw D v (unskipDart v d)) 3 := by
          simp only [fD', faceNext]
          rw [unskipDart_turn, unskipDart_skipDart hne_v]
        rw [huf]
        by_cases hdp2 : unskipDart v d = p2
        · rw [hdp2, hraw_p2]
          exact ⟨3, by show fD (fD (fD p2)) = turn p3 3; rw [hfD_p2, hfD_x1, hfD_x3]⟩
        · by_cases hdp3 : unskipDart v d = p3
          · rw [hdp3, hraw_p3]
            exact ⟨2, by show fD (fD p3) = turn p2 3; rw [hfD_p3, hfD_x2]⟩
          · have hraw_eq : delMateRaw D v (unskipDart v d) = D.mate (unskipDart v d) := by
              rcases hp23_uw with ⟨h2', h3'⟩ | ⟨h2', h3'⟩
              · rw [h2'] at hdp2; rw [h3'] at hdp3
                unfold delMateRaw; simp [u, w, beq_false_of_ne hdp2, beq_false_of_ne hdp3]
              · rw [h2'] at hdp2; rw [h3'] at hdp3
                unfold delMateRaw; simp [u, w, beq_false_of_ne hdp2, beq_false_of_ne hdp3]
            rw [hraw_eq]
            exact ⟨1, rfl⟩
      have hfD_to_fD' : ∀ y, y < 4 * D.n → y / 4 ≠ v →
          ∃ z < 4 * D.n, z / 4 ≠ v ∧ SameOrbit fD' (skipDart v y) (skipDart v z) ∧
          (fD y = z ∨ (fD y = x2 ∧ z = turn p2 3) ∨ (fD y = x1 ∧ z = turn p3 3)) := by
        intro y hy hyv
        by_cases hyp2 : y = p2
        · refine ⟨turn p3 3, turn_lt hp3_lt, by rw [turn_div]; exact hp3_ne_v, ⟨1, ?_⟩, Or.inr (Or.inr ⟨by rw [hyp2, hfD_p2], rfl⟩)⟩
          show turn (skipDart v (delMateRaw D v (unskipDart v (skipDart v y)))) 3 = skipDart v (turn p3 3)
          rw [unskipDart_skipDart hyv, hyp2, hraw_p2, ← skipDart_turn]
        · by_cases hyp3 : y = p3
          · refine ⟨turn p2 3, turn_lt hp2_lt, by rw [turn_div]; exact hp2_ne_v, ⟨1, ?_⟩, Or.inr (Or.inl ⟨by rw [hyp3, hfD_p3], rfl⟩)⟩
            show turn (skipDart v (delMateRaw D v (unskipDart v (skipDart v y)))) 3 = skipDart v (turn p2 3)
            rw [unskipDart_skipDart hyv, hyp3, hraw_p3, ← skipDart_turn]
          · have hraw_eq : delMateRaw D v y = D.mate y := by
              rcases hp23_uw with ⟨h2', h3'⟩ | ⟨h2', h3'⟩
              · rw [h2'] at hyp2; rw [h3'] at hyp3
                unfold delMateRaw; simp [u, w, beq_false_of_ne hyp2, beq_false_of_ne hyp3]
              · rw [h2'] at hyp2; rw [h3'] at hyp3
                unfold delMateRaw; simp [u, w, beq_false_of_ne hyp2, beq_false_of_ne hyp3]
            have hmy_ne_v : D.mate y / 4 ≠ v := by rw [← hraw_eq]; exact hraw_ne_v y hy hyv
            refine ⟨fD y, turn_lt (D.mate_lt y hy), by rw [show fD y / 4 = D.mate y / 4 from turn_div]; exact hmy_ne_v, ⟨1, ?_⟩, Or.inl rfl⟩
            show turn (skipDart v (delMateRaw D v (unskipDart v (skipDart v y)))) 3 = skipDart v (turn (D.mate y) 3)
            rw [unskipDart_skipDart hyv, hraw_eq, ← skipDart_turn]
      have hc_ne_m : ∀ y < 4 * D.n, y / 4 ≠ v → c y ≠ c m := by
        intro y hy hyv heq
        have horb : SameOrbit fD m y := (hce m (List.mem_range.mpr hm_lt) y (List.mem_range.mpr hy)).mp heq.symm
        obtain ⟨k, hk⟩ := horb
        have hfix : ∀ j, Nat.repeat fD j m = m := by
          intro j; induction j with
          | zero => rfl
          | succ j ih => show fD (Nat.repeat fD j m) = m; rw [ih]; exact hms.2.2.2.1
        rw [hfix k] at hk
        exact hyv (hk ▸ hms.1)
      have hfD'_lt : ∀ x < 4 * (D.n - 1), fD' x < 4 * (D.n - 1) := fun x hx =>
        turn_lt (skipDart_lt hv (hraw_lt _ (unskipDart_lt hx)) (hraw_ne_v _ (unskipDart_lt hx) (unskipDart_div_ne v x)))
      have horb_iff : ∀ d1 < 4 * (D.n - 1), ∀ d2 < 4 * (D.n - 1),
          SameOrbit fD' d1 d2 ↔ SameOrbit fD (unskipDart v d1) (unskipDart v d2) := by
        intro d1 hd1 d2 hd2
        constructor
        · rintro ⟨k, hk⟩
          rw [← hk]
          clear hd2 hk d2
          induction k with
          | zero => exact sameOrbit_refl fD _
          | succ k ih =>
            have hlt_k : Nat.repeat fD' k d1 < 4 * (D.n - 1) :=
              List.mem_range.mp (repeat_mem (S := List.range (4 * (D.n - 1)))
                (fun x hx => List.mem_range.mpr (hfD'_lt x (List.mem_range.mp hx)))
                (List.mem_range.mpr hd1) k)
            exact sameOrbit_trans ih (hstep_same _ hlt_k)
        · rintro ⟨k, hk⟩
          suffices hjump : ∀ k y, y < 4 * D.n → y / 4 ≠ v →
              Nat.repeat fD k y = unskipDart v d2 →
              SameOrbit fD' (skipDart v y) d2 by
            have := hjump k (unskipDart v d1) (unskipDart_lt hd1) (unskipDart_div_ne v d1) hk
            rwa [skipDart_unskipDart] at this
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro y hy hyv hky
            cases k with
            | zero =>
              simp only [Nat.repeat] at hky
              rw [hky, skipDart_unskipDart]; exact sameOrbit_refl fD' _
            | succ k' =>
              have hstep : Nat.repeat fD k' (fD y) = unskipDart v d2 := by
                rw [← repeat_succ_left]; exact hky
              obtain ⟨z, hz, hzv, hso, hcases⟩ := hfD_to_fD' y hy hyv
              rcases hcases with hfz | ⟨hfx2, rfl⟩ | ⟨hfx1, rfl⟩
              · rw [hfz] at hstep
                exact sameOrbit_trans hso (ih k' (by omega) z hz hzv hstep)
              · rw [hfx2] at hstep
                cases k' with
                | zero =>
                  simp only [Nat.repeat] at hstep
                  have hx2v : x2 / 4 = v := by change turn m 2 / 4 = v; rw [turn_div]; exact hms.1
                  exact (unskipDart_div_ne v d2 (hstep ▸ hx2v)).elim
                | succ k'' =>
                  have hstep2 : Nat.repeat fD k'' (fD x2) = unskipDart v d2 := by
                    rw [← repeat_succ_left]; exact hstep
                  rw [hfD_x2] at hstep2
                  exact sameOrbit_trans hso (ih k'' (by omega) (turn p2 3) hz hzv hstep2)
              · rw [hfx1] at hstep
                cases k' with
                | zero =>
                  simp only [Nat.repeat] at hstep
                  have hx1v : x1 / 4 = v := by change turn m 1 / 4 = v; rw [turn_div]; exact hms.1
                  exact (unskipDart_div_ne v d2 (hstep ▸ hx1v)).elim
                | succ k'' =>
                  have hstep2 : Nat.repeat fD k'' (fD x1) = unskipDart v d2 := by
                    rw [← repeat_succ_left]; exact hstep
                  rw [hfD_x1] at hstep2
                  cases k'' with
                  | zero =>
                    simp only [Nat.repeat] at hstep2
                    have hx3v : x3 / 4 = v := by change turn m 3 / 4 = v; rw [turn_div]; exact hms.1
                    exact (unskipDart_div_ne v d2 (hstep2 ▸ hx3v)).elim
                  | succ k''' =>
                    have hstep3 : Nat.repeat fD k''' (fD x3) = unskipDart v d2 := by
                      rw [← repeat_succ_left]; exact hstep2
                    rw [hfD_x3] at hstep3
                    exact sameOrbit_trans hso (ih k''' (by omega) (turn p3 3) hz hzv hstep3)
      refine ⟨fun d => dropC (c (unskipDart v d)), ?_, ?_, ?_⟩
      · intro d hd
        have hlt := unskipDart_lt (n := D.n) (v := v) (List.mem_range.mp hd)
        have hcb' := hcb _ (List.mem_range.mpr hlt)
        have hne := hc_ne_m _ hlt (unskipDart_div_ne v d)
        dsimp only [dropC]; split <;> omega
      · intro j hj
        let j' := if j < c m then j else j + 1
        have hj'_lt : j' < D.n + 2 := by simp only [j']; split <;> omega
        have hj'_ne : j' ≠ c m := by simp only [j']; split <;> omega
        obtain ⟨x, hx, hcx⟩ := hcs j' hj'_lt
        have hx_lt := List.mem_range.mp hx
        have hex_y : ∃ y < 4 * D.n, y / 4 ≠ v ∧ c y = j' := by
          by_cases hxv : x / 4 = v
          · rcases hv_darts x hxv with rfl | rfl | rfl | rfl
            · exact (hj'_ne hcx.symm).elim
            · have hsame := (hce p2 (List.mem_range.mpr hp2_lt) x1 hx).mpr ⟨1, hfD_p2⟩
              exact ⟨p2, hp2_lt, hp2_ne_v, hsame.trans hcx⟩
            · have hsame := (hce p3 (List.mem_range.mpr hp3_lt) x2 hx).mpr ⟨1, hfD_p3⟩
              exact ⟨p3, hp3_lt, hp3_ne_v, hsame.trans hcx⟩
            · have hsame := (hce p2 (List.mem_range.mpr hp2_lt) x3 hx).mpr ⟨2, by show fD (fD p2) = x3; rw [hfD_p2, hfD_x1]⟩
              exact ⟨p2, hp2_lt, hp2_ne_v, hsame.trans hcx⟩
          · exact ⟨x, hx_lt, hxv, hcx⟩
        obtain ⟨y, hy_lt, hyv, hcy⟩ := hex_y
        refine ⟨skipDart v y, List.mem_range.mpr (skipDart_lt hv hy_lt hyv), ?_⟩
        dsimp only [dropC]
        rw [unskipDart_skipDart hyv, hcy]
        dsimp only [j']; split <;> (try split) <;> omega
      · intro d1 hd1 d2 hd2
        have h1 := List.mem_range.mp hd1
        have h2 := List.mem_range.mp hd2
        have hu1 := unskipDart_lt (n := D.n) (v := v) h1
        have hu2 := unskipDart_lt (n := D.n) (v := v) h2
        dsimp only
        rw [horb_iff d1 h1 d2 h2, ← hce _ (List.mem_range.mpr hu1) _ (List.mem_range.mpr hu2)]
        have hne1 := hc_ne_m _ hu1 (unskipDart_div_ne v d1)
        have hne2 := hc_ne_m _ hu2 (unskipDart_div_ne v d2)
        constructor
        · intro h; dsimp only [dropC] at h; split at h <;> split at h <;> omega
        · intro h; rw [h] }

theorem Diagram.deleteCurl_n (D : Diagram) (v : Nat) (hn : 1 < D.n) (hc : D.IsCurl v) :
    (D.deleteCurl v hn hc).n = D.n - 1 := rfl

/-! ### Complexity monotonicity and swap commutation under curl deletion -/

/-- Boolean triangle inequality for side transitions. -/
theorem bne_triangle (a b c : Bool) :
    (if (a != c) then 1 else 0) ≤ (if (a != b) then 1 else 0) + (if (b != c) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem bne_triangle_eq (a b c : Bool)
    (heq : (if (a != c) then 1 else 0) = (if (a != b) then 1 else 0) + (if (b != c) then 1 else 0)) :
    b = a ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp at heq ⊢

/-- Deleting a curl never increases complexity, and if complexity is preserved then
every Seifert circle of `D` with `circleTrans ≥ 4` keeps its exact `circleTrans`
and `curlPassIn D v` is not a singleton run on it. -/
theorem Diagram.deleteCurl_cpx_and_pass {D : Diagram} {v : Nat} (hn : 1 < D.n) (hc : D.IsCurl v) :
    let D' := D.deleteCurl v hn hc
    let a_in := curlPassIn D v
    let p_in := D.seifertPrev a_in
    let w_in := D.seifertNext a_in
    D'.cpx ≤ D.cpx ∧
    (D'.cpx = D.cpx →
      (4 ≤ D.circleTrans a_in →
        side D.sign a_in = side D.sign p_in ∨ side D.sign a_in = side D.sign w_in) ∧
      (∀ d ∈ D'.inDarts, D'.circleTrans d = D.circleTrans (unskipDart v d) ∨
        D.circleTrans (unskipDart v d) ≤ 3)) := by
  dsimp only
  let D' := D.deleteCurl v hn hc
  let a_in := curlPassIn D v
  let l_in := curlLoopIn D v
  let p_in := D.seifertPrev a_in
  let w_in := D.seifertNext a_in
  have hv := hc.1
  have hl_spec := curlLoopIn_spec hc
  have ha_spec := curlPassIn_spec hv
  have ha_in : a_in ∈ D.inDarts := ha_spec.1
  have hp_in : p_in ∈ D.inDarts := D.seifertPrev_mem ha_in
  have hw_in : w_in ∈ D.inDarts := D.seifertNext_mem ha_in
  have hext := curl_nonloop_external hn hc
  have hp_ne_v : p_in / 4 ≠ v := by
    show smoothIn D.sign (D.mate a_in) / 4 ≠ v
    rw [smoothIn_div]; exact hext.1
  have hw_ne_v : w_in / 4 ≠ v := hext.2
  have hp_ne_a : p_in ≠ a_in := fun h => hp_ne_v (h ▸ ha_spec.2.1)
  have hw_ne_a : w_in ≠ a_in := fun h => hw_ne_v (h ▸ ha_spec.2.1)
  -- Relationship between D'.inDarts and D.inDarts \ {l_in, a_in}
  have hin_unskip : ∀ d, d ∈ D'.inDarts ↔ d < 4 * (D.n - 1) ∧ unskipDart v d ∈ D.inDarts := by
    intro d
    rw [Diagram.mem_inDarts_iff, Diagram.mem_inDarts_iff]
    constructor
    · rintro ⟨hd, hib⟩
      exact ⟨hd, unskipDart_lt hd, (isInBool_unskip D.sign v d).symm.trans hib⟩
    · rintro ⟨hd, _, hib⟩
      exact ⟨hd, (isInBool_unskip D.sign v d).trans hib⟩
  have hin_skip : ∀ y ∈ D.inDarts, y / 4 ≠ v → skipDart v y ∈ D'.inDarts := by
    intro y hy hyv
    rw [hin_unskip, unskipDart_skipDart hyv]
    exact ⟨skipDart_lt hv (D.mem_inDarts_iff.mp hy).1 hyv, hy⟩
  -- Relationship between D'.seifertNext and D.seifertNext
  have hsn_eq : ∀ d ∈ D'.inDarts,
      unskipDart v (D'.seifertNext d) =
        if unskipDart v d = p_in then w_in else D.seifertNext (unskipDart v d) := by
    intro d hd
    have ⟨hd_lt, hud_in⟩ := (hin_unskip d).mp hd
    have hud_lt := (D.mem_inDarts_iff.mp hud_in).1
    have hud_ib := (D.mem_inDarts_iff.mp hud_in).2
    have hsm_u : unskipDart v (smoothOut D'.sign d) = smoothOut D.sign (unskipDart v d) :=
      smoothOut_unskip D.sign v d
    have hsm_lt : smoothOut D'.sign d < 4 * (D.n - 1) := smoothOut_lt D'.sign hd_lt
    have hne_v : delMateRaw D v (smoothOut D.sign (unskipDart v d)) / 4 ≠ v := by
      have : D'.mate (smoothOut D'.sign d) < 4 * (D.n - 1) := D'.mate_lt _ hsm_lt
      -- directly from hraw_ne_v
      have hsm_v : smoothOut D.sign (unskipDart v d) / 4 ≠ v := by
        rw [smoothOut_div]; exact unskipDart_div_ne v d
      -- use the fact that unskipDart (D'.mate x) = delMateRaw (unskipDart x)
      -- Wait: prove it directly!
      unfold delMateRaw
      by_cases h1 : smoothOut D.sign (unskipDart v d) = D.mate a_in
      · rw [h1]; simp only [a_in, beq_self_eq_true, ↓reduceIte]; exact hext.2
      · by_cases h2 : smoothOut D.sign (unskipDart v d) = D.mate (smoothOut D.sign a_in)
        · rw [h2]
          have hne_uw : D.mate (smoothOut D.sign a_in) ≠ D.mate a_in := fun heq => by
            have := congrArg D.mate heq
            have ha_lt := (D.mem_inDarts_iff.mp ha_in).1
            rw [D.mate_inv _ (smoothOut_lt D.sign ha_lt), D.mate_inv _ ha_lt] at this
            have h1' := isIn_iff_not_isOut D.sign a_in
            rw [(D.mem_inDarts_iff.mp ha_in).2, ← this, smoothOut_isOut D.sign (D.mem_inDarts_iff.mp ha_in).2] at h1'
            cases h1'
          simp only [a_in] at hne_uw ⊢
          simp only [beq_false_of_ne hne_uw, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          exact hext.1
        · simp only [a_in] at h1 h2
          simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
          intro hmv
          have hl_mate := curlLoopIn_mate hc
          have hl_sn' := curlLoopIn_mate_out hc
          rcases darts_at_v D v (D.mate (smoothOut D.sign (unskipDart v d))) hmv with h | h | h | h
          · have := congrArg D.mate h; rw [D.mate_inv _ (smoothOut_lt D.sign hud_lt), hl_mate] at this
            exact hsm_v (by rw [this, smoothOut_div, hl_spec.2.1])
          · have := congrArg D.mate h; rw [D.mate_inv _ (smoothOut_lt D.sign hud_lt), hl_sn'] at this
            exact hsm_v (by rw [this, hl_spec.2.1])
          · have := congrArg D.mate h; rw [D.mate_inv _ (smoothOut_lt D.sign hud_lt)] at this; exact h1 this
          · have := congrArg D.mate h; rw [D.mate_inv _ (smoothOut_lt D.sign hud_lt)] at this; exact h2 this
    show unskipDart v (skipDart v (delMateRaw D v (unskipDart v (smoothOut D'.sign d)))) = _
    rw [hsm_u, unskipDart_skipDart hne_v]
    unfold delMateRaw
    by_cases hdp : unskipDart v d = p_in
    · have hso_p : smoothOut D.sign p_in = D.mate a_in := by
        simp only [p_in, Diagram.seifertPrev]
        have ha_lt := (D.mem_inDarts_iff.mp ha_in).1
        have hu_out : isOutBool D.sign (D.mate a_in) = true := by
          have := (D.mate_alt _ (D.mate_lt _ ha_lt)).1
          rw [D.mate_inv _ ha_lt] at this; exact this.mpr (D.mem_inDarts_iff.mp ha_in).2
        exact smoothOut_smoothIn D.sign hu_out
      rw [hdp, hso_p]; simp only [a_in, w_in, Diagram.seifertNext, beq_self_eq_true, ↓reduceIte]
    · have hne_u : smoothOut D.sign (unskipDart v d) ≠ D.mate a_in := fun h => hdp (by
        have := congrArg (smoothIn D.sign) h
        rwa [smoothIn_smoothOut D.sign hud_ib] at this)
      have hne_w : smoothOut D.sign (unskipDart v d) ≠ D.mate (smoothOut D.sign a_in) := fun h => by
        have h1 := smoothOut_isOut D.sign hud_ib
        have h2 := (D.mem_inDarts_iff.mp hw_in).2
        rw [isIn_iff_not_isOut] at h2
        rw [h] at h1; simp [w_in, Diagram.seifertNext, h1] at h2
      simp only [a_in] at hne_u hne_w
      simp only [hdp, beq_false_of_ne hne_u, beq_false_of_ne hne_w, Bool.false_eq_true, ↓reduceIte, Diagram.seifertNext]
  -- Compare orbits of D' vs D:
  -- For any d1, d2 ∈ D'.inDarts, SameOrbit D'.seifertNext d1 d2 ↔ SameOrbit D.seifertNext (unskipDart v d1) (unskipDart v d2)
  have horb_iff : ∀ d1 ∈ D'.inDarts, ∀ d2 ∈ D'.inDarts,
      SameOrbit D'.seifertNext d1 d2 ↔
      SameOrbit D.seifertNext (unskipDart v d1) (unskipDart v d2) := by
    intro d1 hd1 d2 hd2
    have hstep_D : ∀ d ∈ D'.inDarts,
        SameOrbit D.seifertNext (unskipDart v d) (unskipDart v (D'.seifertNext d)) := by
      intro d hd
      rw [hsn_eq d hd]
      split
      · rename_i hdp
        rw [hdp]
        exact ⟨2, by show D.seifertNext (D.seifertNext p_in) = w_in; rw [D.seifertNext_prev ha_in]⟩
      · exact ⟨1, rfl⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [← hk]; clear hd2 hk d2
      induction k with
      | zero => exact sameOrbit_refl D.seifertNext _
      | succ k ih =>
        have hk := repeat_mem (fun x hx => D'.seifertNext_mem hx) hd1 k
        exact sameOrbit_trans ih (hstep_D _ hk)
    · rintro ⟨k, hk⟩
      suffices hjump : ∀ k y, y ∈ D.inDarts → y / 4 ≠ v →
          Nat.repeat D.seifertNext k y = unskipDart v d2 →
          SameOrbit D'.seifertNext (skipDart v y) d2 by
        have := hjump k (unskipDart v d1) ((hin_unskip d1).mp hd1).2 (unskipDart_div_ne v d1) hk
        rwa [skipDart_unskipDart] at this
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro y hy hyv hky
        cases k with
        | zero =>
          simp only [Nat.repeat] at hky
          rw [hky, skipDart_unskipDart]; exact sameOrbit_refl D'.seifertNext _
        | succ k' =>
          have hstep : Nat.repeat D.seifertNext k' (D.seifertNext y) = unskipDart v d2 := by
            rw [← repeat_succ_left]; exact hky
          have hsy_in := D.seifertNext_mem hy
          by_cases hyp : y = p_in
          · have hsya : D.seifertNext y = a_in := by rw [hyp]; exact D.seifertNext_prev ha_in
            rw [hsya] at hstep
            cases k' with
            | zero =>
              simp only [Nat.repeat] at hstep
              exact (unskipDart_div_ne v d2 (by rw [← hstep, ha_spec.2.1])).elim
            | succ k'' =>
              have hstep2 : Nat.repeat D.seifertNext k'' w_in = unskipDart v d2 := by
                rw [← repeat_succ_left]; exact hstep
              have h1step : D'.seifertNext (skipDart v y) = skipDart v w_in := by
                have h := hsn_eq (skipDart v y) (hin_skip y hy hyv)
                rw [unskipDart_skipDart hyv] at h
                simp only [hyp, ↓reduceIte] at h
                have := congrArg (skipDart v) h
                rw [skipDart_unskipDart] at this
                rw [hyp]; exact this
              exact sameOrbit_trans ⟨1, h1step⟩ (ih k'' (by omega) w_in hw_in hw_ne_v hstep2)
          · have hsy_ne_v : D.seifertNext y / 4 ≠ v := by
              intro hmv
              rcases inDarts_at_v D v (D.seifertNext y) hsy_in hmv with h | h
              · have := congrArg D.seifertPrev h
                rw [D.seifertPrev_next hy, ← hl_spec.2.2, D.seifertPrev_next hl_spec.1] at this
                exact hyv (by rw [this, hl_spec.2.1])
              · have := congrArg D.seifertPrev h
                rw [D.seifertPrev_next hy] at this
                exact hyp this
            have h1step : D'.seifertNext (skipDart v y) = skipDart v (D.seifertNext y) := by
              have h := hsn_eq (skipDart v y) (hin_skip y hy hyv)
              rw [unskipDart_skipDart hyv] at h
              simp only [hyp, ↓reduceIte] at h
              have := congrArg (skipDart v) h
              rwa [skipDart_unskipDart] at this
            exact sameOrbit_trans ⟨1, h1step⟩ (ih k' (by omega) _ hsy_in hsy_ne_v hstep)
  -- Now compare circleTrans for every d ∈ D'.inDarts!
  -- Case 1: unskipDart v d is NOT in the orbit of a_in → exact equality of circleTrans!
  -- Case 2: unskipDart v d IS in the orbit of a_in:
  --   Subcase 2a: p_in = w_in → D.circleTrans ≤ 2 and D'.circleTrans = 0
  --   Subcase 2b: p_in ≠ w_in → D'.circleTrans + (trans p_in + trans a_in) = D.circleTrans + (side p_in != side w_in)
  have htr_cmp : ∀ d ∈ D'.inDarts,
      (¬ SameOrbit D.seifertNext a_in (unskipDart v d) →
        D'.circleTrans d = D.circleTrans (unskipDart v d)) ∧
      (SameOrbit D.seifertNext a_in (unskipDart v d) →
        D'.circleTrans d ≤ D.circleTrans (unskipDart v d) ∧
        (D'.circleTrans d < D.circleTrans (unskipDart v d) →
          p_in = w_in ∨
          (D'.circleTrans d + 2 = D.circleTrans (unskipDart v d) ∧
           side D.sign a_in ≠ side D.sign p_in ∧ side D.sign a_in ≠ side D.sign w_in)) ∧
        (D'.circleTrans d = D.circleTrans (unskipDart v d) →
          p_in ≠ w_in →
          side D.sign a_in = side D.sign p_in ∨ side D.sign a_in = side D.sign w_in)) := by
    intro d hd
    have hud_in := ((hin_unskip d).mp hd).2
    have hsn_sym : ∀ x ∈ D.inDarts, ∀ y ∈ D.inDarts, SameOrbit D.seifertNext x y → SameOrbit D.seifertNext y x :=
      fun _ hx _ _ h =>
      sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu) hx h
    have ⟨hm1, hnd1⟩ := D'.orbitList_exact hd
    have ⟨hm2, hnd2⟩ := D.orbitList_exact hud_in
    have hside' : ∀ x, side D'.sign x = side D.sign (unskipDart v x) :=
      fun x => side_unskip D.sign v x
    have hsum_trans : ∀ (E : Diagram) (x : Nat),
        E.circleTrans x = ((E.orbitList x).map fun u => if E.isTrans u then 1 else 0).sum := by
      intro E x
      unfold Diagram.circleTrans
      generalize E.orbitList x = L
      induction L with
      | nil => rfl
      | cons u t ih =>
        by_cases ht : E.isTrans u = true
        · simp [ht, ih]; omega
        · have hf : E.isTrans u = false := by cases h : E.isTrans u <;> simp_all
          simp [hf, ih]
    constructor
    · intro hnot
      -- Bijection between D'.orbitList d and D.orbitList (unskipDart v d) via unskipDart v / skipDart v
      have hsum := sum_bijection_eq hnd1 hnd2 (unskipDart v) (skipDart v)
        (fun u => if D'.isTrans u then 1 else 0)
        (fun u => if D.isTrans u then 1 else 0)
        (fun u hu => (hm2 _).mpr ((horb_iff d hd u (by
          obtain ⟨k, rfl⟩ := (hm1 u).mp hu
          exact repeat_mem (fun z hz => D'.seifertNext_mem hz) hd k)).mp ((hm1 u).mp hu)))
        (fun y hy => by
          have hy_orb := (hm2 y).mp hy
          have hy_in : y ∈ D.inDarts := by
            obtain ⟨k, rfl⟩ := hy_orb; exact repeat_mem (fun z hz => D.seifertNext_mem hz) hud_in k
          have hyv : y / 4 ≠ v := by
            intro hmv
            rcases inDarts_at_v D v y hy_in hmv with rfl | rfl
            · have hsym := hsn_sym _ hud_in _ hl_spec.1 hy_orb
              obtain ⟨k, hk⟩ := hsym
              have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
                intro j; induction j with
                | zero => rfl
                | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
              rw [hfix k] at hk
              exact unskipDart_div_ne v d (hk ▸ hl_spec.2.1)
            · exact hnot (hsn_sym _ hud_in _ ha_in hy_orb)
          have hsy_in := hin_skip y hy_in hyv
          exact (hm1 _).mpr ((horb_iff d hd _ hsy_in).mpr (by rwa [unskipDart_skipDart hyv])))
        (fun u _ => skipDart_unskipDart v u)
        (fun y hy => by
          have hy_orb := (hm2 y).mp hy
          have hy_in : y ∈ D.inDarts := by
            obtain ⟨k, rfl⟩ := hy_orb; exact repeat_mem (fun z hz => D.seifertNext_mem hz) hud_in k
          have hyv : y / 4 ≠ v := by
            intro hmv
            rcases inDarts_at_v D v y hy_in hmv with rfl | rfl
            · obtain ⟨k, hk⟩ := hsn_sym _ hud_in _ hl_spec.1 hy_orb
              have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
                intro j; induction j with
                | zero => rfl
                | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
              rw [hfix k] at hk
              exact unskipDart_div_ne v d (hk ▸ hl_spec.2.1)
            · exact hnot (hsn_sym _ hud_in _ ha_in hy_orb)
          exact unskipDart_skipDart hyv)
        (fun u hu => by
          have hu_in : u ∈ D'.inDarts := by
            obtain ⟨k, rfl⟩ := (hm1 u).mp hu
            exact repeat_mem (fun z hz => D'.seifertNext_mem hz) hd k
          have hne_p : unskipDart v u ≠ p_in := fun h => by
            have h1 := (horb_iff d hd u hu_in).mp ((hm1 u).mp hu)
            have h2 : SameOrbit D.seifertNext (unskipDart v u) a_in :=
              ⟨1, by rw [h]; exact D.seifertNext_prev ha_in⟩
            exact hnot (hsn_sym _ hud_in _ ha_in (sameOrbit_trans h1 h2))
          have hsn := hsn_eq u hu_in
          simp only [hne_p, ↓reduceIte] at hsn
          show (if (side D.sign (unskipDart v u) != side D.sign (D.seifertNext (unskipDart v u))) then 1 else 0) =
               (if (side D'.sign u != side D'.sign (D'.seifertNext u)) then 1 else 0)
          rw [hside' u, hside' (D'.seifertNext u), hsn])
      rw [hsum_trans D' d, hsum_trans D (unskipDart v d), hsum]
    · intro horb_a
      -- unskipDart v d is in the orbit of a_in (so same orbit as p_in)
      have horb_dp : SameOrbit D.seifertNext (unskipDart v d) p_in :=
        sameOrbit_trans (hsn_sym _ ha_in _ hud_in horb_a)
          (hsn_sym _ hp_in _ ha_in ⟨1, D.seifertNext_prev ha_in⟩)
      have hp_mem2 : p_in ∈ D.orbitList (unskipDart v d) := (hm2 p_in).mpr horb_dp
      have ha_mem2 : a_in ∈ D.orbitList (unskipDart v d) :=
        (hm2 a_in).mpr (hsn_sym _ ha_in _ hud_in horb_a)
      have hsp_in : skipDart v p_in ∈ D'.inDarts := hin_skip p_in hp_in hp_ne_v
      have hsp_mem1 : skipDart v p_in ∈ D'.orbitList d :=
        (hm1 _).mpr ((horb_iff d hd _ hsp_in).mpr (by rwa [unskipDart_skipDart hp_ne_v]))
      -- Erase p_in and a_in from D.orbitList, and skipDart v p_in from D'.orbitList:
      -- the remaining elements biject with identical isTrans!
      let L1_rest := (D'.orbitList d).erase (skipDart v p_in)
      let L2_rest := ((D.orbitList (unskipDart v d)).erase a_in).erase p_in
      have hsum_er : ∀ (M : List Nat) (z : Nat) (w : Nat → Nat), z ∈ M →
          (M.map w).sum = w z + ((M.erase z).map w).sum := by
        intro M z w hz
        induction M with
        | nil => cases hz
        | cons b bs ihm =>
          by_cases hbz : b = z
          · subst hbz; simp [List.erase_cons_head]
          · have hne : ¬((b == z) = true) := by simp [hbz]
            have hzbs : z ∈ bs := (List.mem_cons.mp hz).resolve_left (Ne.symm hbz)
            rw [List.erase_cons_tail hne, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihm hzbs]
            omega
      have hp_mem_er : p_in ∈ (D.orbitList (unskipDart v d)).erase a_in :=
        (List.mem_erase_of_ne hp_ne_a).mpr hp_mem2
      have hrest_eq : (L1_rest.map fun u => if D'.isTrans u then 1 else 0).sum =
                      (L2_rest.map fun u => if D.isTrans u then 1 else 0).sum := by
        apply sum_bijection_eq (hnd1.erase _) ((hnd2.erase _).erase _) (unskipDart v) (skipDart v)
        · intro u hu
          have hu1 : u ∈ D'.orbitList d := List.mem_of_mem_erase hu
          have hu_in : u ∈ D'.inDarts := by
            obtain ⟨k, rfl⟩ := (hm1 u).mp hu1
            exact repeat_mem (fun z hz => D'.seifertNext_mem hz) hd k
          have hu_ne_sp : u ≠ skipDart v p_in := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hu)
          have hu_ne_p : unskipDart v u ≠ p_in := fun h => hu_ne_sp (by rw [← h, skipDart_unskipDart])
          have hu_ne_a : unskipDart v u ≠ a_in := fun h =>
            unskipDart_div_ne v u (by rw [h, ha_spec.2.1])
          have hmem2 := (hm2 _).mpr ((horb_iff d hd u hu_in).mp ((hm1 u).mp hu1))
          exact (List.mem_erase_of_ne hu_ne_p).mpr ((List.mem_erase_of_ne hu_ne_a).mpr hmem2)
        · intro y hy
          have hy_ne_p : y ≠ p_in := fun h => (List.Nodup.not_mem_erase (hnd2.erase _)) (h ▸ hy)
          have hy1 : y ∈ (D.orbitList (unskipDart v d)).erase a_in := List.mem_of_mem_erase hy
          have hy_ne_a : y ≠ a_in := fun h => (List.Nodup.not_mem_erase hnd2) (h ▸ hy1)
          have hy2 : y ∈ D.orbitList (unskipDart v d) := List.mem_of_mem_erase hy1
          have hy_orb := (hm2 y).mp hy2
          have hy_in : y ∈ D.inDarts := by
            obtain ⟨k, rfl⟩ := hy_orb; exact repeat_mem (fun z hz => D.seifertNext_mem hz) hud_in k
          have hyv : y / 4 ≠ v := by
            intro hmv
            rcases inDarts_at_v D v y hy_in hmv with rfl | rfl
            · obtain ⟨k, hk⟩ := hsn_sym _ hud_in _ hl_spec.1 hy_orb
              have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
                intro j; induction j with
                | zero => rfl
                | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
              rw [hfix k] at hk
              exact unskipDart_div_ne v d (hk ▸ hl_spec.2.1)
            · exact hy_ne_a rfl
          have hsy_ne : skipDart v y ≠ skipDart v p_in := fun h => hy_ne_p (by
            have := congrArg (unskipDart v) h; rwa [unskipDart_skipDart hyv, unskipDart_skipDart hp_ne_v] at this)
          have hsy_in := hin_skip y hy_in hyv
          exact (List.mem_erase_of_ne hsy_ne).mpr ((hm1 _).mpr ((horb_iff d hd _ hsy_in).mpr (by rwa [unskipDart_skipDart hyv])))
        · intro u _; exact skipDart_unskipDart v u
        · intro y hy
          have hy1 := List.mem_of_mem_erase hy
          have hy_ne_a : y ≠ a_in := fun h => (List.Nodup.not_mem_erase hnd2) (h ▸ hy1)
          have hy2 := List.mem_of_mem_erase hy1
          have hy_orb := (hm2 y).mp hy2
          have hy_in : y ∈ D.inDarts := by
            obtain ⟨k, rfl⟩ := hy_orb; exact repeat_mem (fun z hz => D.seifertNext_mem hz) hud_in k
          have hyv : y / 4 ≠ v := by
            intro hmv
            rcases inDarts_at_v D v y hy_in hmv with rfl | rfl
            · obtain ⟨k, hk⟩ := hsn_sym _ hud_in _ hl_spec.1 hy_orb
              have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
                intro j; induction j with
                | zero => rfl
                | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
              rw [hfix k] at hk
              exact unskipDart_div_ne v d (hk ▸ hl_spec.2.1)
            · exact hy_ne_a rfl
          exact unskipDart_skipDart hyv
        · intro u hu
          have hu1 := List.mem_of_mem_erase hu
          have hu_in : u ∈ D'.inDarts := by
            obtain ⟨k, rfl⟩ := (hm1 u).mp hu1
            exact repeat_mem (fun z hz => D'.seifertNext_mem hz) hd k
          have hu_ne_sp : u ≠ skipDart v p_in := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ hu)
          have hu_ne_p : unskipDart v u ≠ p_in := fun h => hu_ne_sp (by rw [← h, skipDart_unskipDart])
          have hsn := hsn_eq u hu_in
          simp only [hu_ne_p, ↓reduceIte] at hsn
          show (if (side D.sign (unskipDart v u) != side D.sign (D.seifertNext (unskipDart v u))) then 1 else 0) =
               (if (side D'.sign u != side D'.sign (D'.seifertNext u)) then 1 else 0)
          rw [hside' u, hside' (D'.seifertNext u), hsn]
      -- Compute the difference at p_in and a_in
      have h1 := hsum_trans D' d
      have h2 := hsum_trans D (unskipDart v d)
      rw [hsum_er _ (skipDart v p_in) _ hsp_mem1] at h1
      rw [hsum_er _ a_in _ ha_mem2, hsum_er _ p_in _ hp_mem_er] at h2
      have htr_sp : (if D'.isTrans (skipDart v p_in) then 1 else 0) =
          (if (side D.sign p_in != side D.sign w_in) then 1 else 0) := by
        show (if (side D'.sign (skipDart v p_in) != side D'.sign (D'.seifertNext (skipDart v p_in))) then 1 else 0) = _
        rw [hside' (skipDart v p_in), hside' (D'.seifertNext (skipDart v p_in)),
            hsn_eq _ hsp_in, unskipDart_skipDart hp_ne_v]
        simp
      have htr_p : (if D.isTrans p_in then 1 else 0) =
          (if (side D.sign p_in != side D.sign a_in) then 1 else 0) := by
        show (if (side D.sign p_in != side D.sign (D.seifertNext p_in)) then 1 else 0) = _
        rw [D.seifertNext_prev ha_in]
      have htr_a : (if D.isTrans a_in then 1 else 0) =
          (if (side D.sign a_in != side D.sign w_in) then 1 else 0) := rfl
      dsimp only [L1_rest, L2_rest] at hrest_eq
      rw [htr_sp, hrest_eq] at h1
      rw [htr_p, htr_a] at h2
      have htri := bne_triangle (side D.sign p_in) (side D.sign a_in) (side D.sign w_in)
      refine ⟨by omega, fun hlt => ?_, fun heqc hpw => ?_⟩
      · by_cases hpw : p_in = w_in
        · exact Or.inl hpw
        · right
          cases hs1 : side D.sign p_in <;> cases hs2 : side D.sign a_in <;> cases hs3 : side D.sign w_in <;>
            simp [hs1, hs2, hs3] at h1 h2 hlt ⊢ <;> omega
      · cases hs1 : side D.sign p_in <;> cases hs2 : side D.sign a_in <;> cases hs3 : side D.sign w_in <;>
          simp [hs1, hs2, hs3] at h1 h2 heqc ⊢ <;> omega
  -- Now sum over orbit representatives to get D'.cpx ≤ D.cpx and the equality consequences!
  -- Biject `reps D'` with `(reps D).erase (D.orbitMin l_in)`!
  let reps' := D'.inDarts.filter fun d => d == D'.orbitMin d
  let reps := D.inDarts.filter fun d => d == D.orbitMin d
  have hnd_in' : D'.inDarts.Nodup := (List.nodup_range).filter _
  have hnd_in : D.inDarts.Nodup := (List.nodup_range).filter _
  have hnd_reps' : reps'.Nodup := hnd_in'.filter _
  have hnd_reps : reps.Nodup := hnd_in.filter _
  -- Show l_in is its own orbitMin (since its orbit is {l_in})
  have hl_min : D.orbitMin l_in = l_in := by
    have hs := D.orbitMin_spec hl_spec.1
    obtain ⟨k, hk⟩ := hs.1
    have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
    rw [hfix k] at hk; exact hk.symm
  have hl_rep : l_in ∈ reps :=
    List.mem_filter.mpr ⟨hl_spec.1, beq_iff_eq.mpr hl_min.symm⟩
  have hl_tr0 : D.circleTrans l_in = 0 := by
    have ⟨hm, _⟩ := D.orbitList_exact hl_spec.1
    have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
    have hfil : (D.orbitList l_in).filter D.isTrans = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨k, rfl⟩ := (hm x).mp hx
      rw [hfix k]
      change ¬(side D.sign l_in != side D.sign (D.seifertNext l_in)) = true
      rw [hl_spec.2.2]; simp [l_in]
    simp [Diagram.circleTrans, hfil]
  -- Bijection φ_r : reps' → reps.erase l_in sending r ↦ D.orbitMin (unskipDart v r)
  let φ_r (r : Nat) : Nat := D.orbitMin (unskipDart v r)
  -- Inverse ψ_r : reps.erase l_in → reps' sending x ↦ D'.orbitMin (skipDart v (if x = a_in then p_in else x))
  let pickOut (x : Nat) : Nat := if x = a_in then p_in else x
  let ψ_r (x : Nat) : Nat := D'.orbitMin (skipDart v (pickOut x))
  have hpick_spec : ∀ x ∈ reps.erase l_in,
      pickOut x ∈ D.inDarts ∧ pickOut x / 4 ≠ v ∧ SameOrbit D.seifertNext x (pickOut x) := by
    intro x hx
    have hx_ne_l : x ≠ l_in := fun h => (List.Nodup.not_mem_erase hnd_reps) (h ▸ hx)
    have hx_rep : x ∈ reps := List.mem_of_mem_erase hx
    have hx_in : x ∈ D.inDarts := (List.mem_filter.mp hx_rep).1
    by_cases hxa : x = a_in
    · refine ⟨by simp [pickOut, hxa, hp_in], by simp [pickOut, hxa, hp_ne_v], ?_⟩
      simp only [pickOut, hxa, ↓reduceIte]
      exact sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu)
        hp_in ⟨1, D.seifertNext_prev ha_in⟩
    · have hxv : x / 4 ≠ v := by
        intro hmv
        rcases inDarts_at_v D v x hx_in hmv with h | h
        · exact hx_ne_l h
        · exact hxa h
      exact ⟨by simp [pickOut, hxa, hx_in], by simp [pickOut, hxa, hxv], by simp [pickOut, hxa]; exact sameOrbit_refl _ x⟩
  have hφ_mem : ∀ r ∈ reps', φ_r r ∈ reps.erase l_in := by
    intro r hr
    have hr_in : r ∈ D'.inDarts := (List.mem_filter.mp hr).1
    have hur_in := ((hin_unskip r).mp hr_in).2
    have hms := D.orbitMin_spec hur_in
    have hmin_in : φ_r r ∈ D.inDarts := by
      obtain ⟨k, hk⟩ := hms.1
      change D.orbitMin (unskipDart v r) ∈ D.inDarts
      rw [← hk]
      exact repeat_mem (fun u hu => D.seifertNext_mem hu) hur_in k
    have hmin_min : D.orbitMin (φ_r r) = φ_r r :=
      (D.orbitMin_eq_of_sameOrbit hur_in hmin_in hms.1).symm
    have hne_l : φ_r r ≠ l_in := fun h => by
      have horb' : SameOrbit D.seifertNext (unskipDart v r) l_in := h ▸ hms.1
      have hsym := sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu)
        hur_in horb'
      obtain ⟨k, hk⟩ := hsym
      have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
      rw [hfix k] at hk
      exact unskipDart_div_ne v r (hk ▸ hl_spec.2.1)
    exact (List.mem_erase_of_ne hne_l).mpr (List.mem_filter.mpr ⟨hmin_in, beq_iff_eq.mpr hmin_min.symm⟩)
  have hψ_mem : ∀ x ∈ reps.erase l_in, ψ_r x ∈ reps' := by
    intro x hx
    obtain ⟨hp_in', hp_v', _⟩ := hpick_spec x hx
    have hs_in := hin_skip _ hp_in' hp_v'
    have hms := D'.orbitMin_spec hs_in
    have hmin_in : ψ_r x ∈ D'.inDarts := by
      obtain ⟨k, hk⟩ := hms.1
      change D'.orbitMin (skipDart v (pickOut x)) ∈ D'.inDarts
      rw [← hk]
      exact repeat_mem (fun u hu => D'.seifertNext_mem hu) hs_in k
    have hmin_min : D'.orbitMin (ψ_r x) = ψ_r x :=
      (D'.orbitMin_eq_of_sameOrbit hs_in hmin_in hms.1).symm
    exact List.mem_filter.mpr ⟨hmin_in, beq_iff_eq.mpr hmin_min.symm⟩
  have hφψ : ∀ r ∈ reps', ψ_r (φ_r r) = r := by
    intro r hr
    have hr_in : r ∈ D'.inDarts := (List.mem_filter.mp hr).1
    have hr_min : D'.orbitMin r = r := (eq_of_beq (List.mem_filter.mp hr).2).symm
    have hur_in := ((hin_unskip r).mp hr_in).2
    have hφm := hφ_mem r hr
    obtain ⟨hp_in', hp_v', horb_p⟩ := hpick_spec (φ_r r) hφm
    have hms := D.orbitMin_spec hur_in
    have horb_D : SameOrbit D.seifertNext (unskipDart v r) (pickOut (φ_r r)) :=
      sameOrbit_trans hms.1 horb_p
    have hs_in := hin_skip _ hp_in' hp_v'
    have horb_D' : SameOrbit D'.seifertNext r (skipDart v (pickOut (φ_r r))) :=
      (horb_iff r hr_in _ hs_in).mpr (by rwa [unskipDart_skipDart hp_v'])
    have := D'.orbitMin_eq_of_sameOrbit hr_in hs_in horb_D'
    exact this.symm.trans hr_min
  have hψφ : ∀ x ∈ reps.erase l_in, φ_r (ψ_r x) = x := by
    intro x hx
    have hx_rep : x ∈ reps := List.mem_of_mem_erase hx
    have hx_in : x ∈ D.inDarts := (List.mem_filter.mp hx_rep).1
    have hx_min : D.orbitMin x = x := (eq_of_beq (List.mem_filter.mp hx_rep).2).symm
    obtain ⟨hp_in', hp_v', horb_p⟩ := hpick_spec x hx
    have hs_in := hin_skip _ hp_in' hp_v'
    have hms := D'.orbitMin_spec hs_in
    have hψ_in : ψ_r x ∈ D'.inDarts := (List.mem_filter.mp (hψ_mem x hx)).1
    have horb_D : SameOrbit D.seifertNext (pickOut x) (unskipDart v (ψ_r x)) := by
      have := (horb_iff _ hs_in _ hψ_in).mp hms.1
      rwa [unskipDart_skipDart hp_v'] at this
    have horb_x := sameOrbit_trans horb_p horb_D
    have := D.orbitMin_eq_of_sameOrbit hx_in ((hin_unskip _).mp hψ_in).2 horb_x
    exact this.symm.trans hx_min
  -- Helper: sum of f ≤ sum of g under a bijection if f r ≤ g (φ r), and equality implies pointwise equality!
  have hsum_le_bijection : ∀ (L1 L2 : List Nat) (h1 : L1.Nodup) (h2 : L2.Nodup)
      (φ ψ : Nat → Nat) (w1 w2 : Nat → Nat),
      (∀ x ∈ L1, φ x ∈ L2) → (∀ y ∈ L2, ψ y ∈ L1) →
      (∀ x ∈ L1, ψ (φ x) = x) → (∀ y ∈ L2, φ (ψ y) = y) →
      (∀ x ∈ L1, w1 x ≤ w2 (φ x)) →
      (L1.map w1).sum ≤ (L2.map w2).sum ∧
      ((L1.map w1).sum = (L2.map w2).sum → ∀ x ∈ L1, w1 x = w2 (φ x)) := by
    intro L1 L2 h1 h2 φ ψ w1 w2 hφ hψ hφψ hψφ hle
    have heq2 : (L2.map w2).sum = (L1.map (fun x => w2 (φ x))).sum :=
      (sum_bijection_eq h1 h2 φ ψ (fun x => w2 (φ x)) w2 hφ hψ hφψ hψφ (fun _ _ => rfl)).symm
    rw [heq2]
    clear h1 h2 ψ hφ hψ hφψ hψφ heq2 L2
    induction L1 with
    | nil => exact ⟨Nat.le_refl 0, fun _ _ hx => by cases hx⟩
    | cons a t ih =>
      have ha := hle a (List.mem_cons_self ..)
      have ⟨ht_le, ht_eq⟩ := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons]
      refine ⟨by omega, fun heq x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · omega
      · exact ht_eq (by omega) x hxt
  -- Pointwise inequality for each r ∈ reps'
  have hpt_le : ∀ r ∈ reps', D'.circleTrans r / 2 - 1 ≤ D.circleTrans (φ_r r) / 2 - 1 := by
    intro r hr
    have hr_in : r ∈ D'.inDarts := (List.mem_filter.mp hr).1
    have hur_in := ((hin_unskip r).mp hr_in).2
    have hms := D.orbitMin_spec hur_in
    have hφ_in : φ_r r ∈ D.inDarts := (List.mem_filter.mp (List.mem_of_mem_erase (hφ_mem r hr))).1
    have hct_eq := D.circleTrans_eq_of_sameOrbit hur_in hφ_in hms.1
    rw [← hct_eq]
    have hcmp := htr_cmp r hr_in
    by_cases horb : SameOrbit D.seifertNext a_in (unskipDart v r)
    · have := (hcmp.2 horb).1; omega
    · rw [hcmp.1 horb]; exact Nat.le_refl _
  have hbij := hsum_le_bijection reps' (reps.erase l_in) hnd_reps' (hnd_reps.erase _) φ_r ψ_r
    (fun r => D'.circleTrans r / 2 - 1) (fun x => D.circleTrans x / 2 - 1)
    hφ_mem hψ_mem hφψ hψφ hpt_le
  -- Relate D.cpx to ((reps.erase l_in).map ...).sum using hl_tr0
  have hDcpx : D.cpx = ((reps.erase l_in).map fun x => D.circleTrans x / 2 - 1).sum := by
    have hsum_er : ∀ (M : List Nat) (z : Nat) (w : Nat → Nat), z ∈ M →
        (M.map w).sum = w z + ((M.erase z).map w).sum := by
      intro M z w hz
      induction M with
      | nil => cases hz
      | cons b bs ihm =>
        by_cases hbz : b = z
        · subst hbz; simp [List.erase_cons_head]
        · have hne : ¬((b == z) = true) := by simp [hbz]
          have hzbs : z ∈ bs := (List.mem_cons.mp hz).resolve_left (Ne.symm hbz)
          rw [List.erase_cons_tail hne, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihm hzbs]
          omega
    change (reps.map fun x => D.circleTrans x / 2 - 1).sum = _
    rw [hsum_er reps l_in _ hl_rep, hl_tr0]
    simp
  have hD'cpx : D'.cpx = (reps'.map fun r => D'.circleTrans r / 2 - 1).sum := rfl
  change D'.cpx ≤ D.cpx ∧ (D'.cpx = D.cpx →
    (4 ≤ D.circleTrans a_in → side D.sign a_in = side D.sign p_in ∨ side D.sign a_in = side D.sign w_in) ∧
    (∀ d ∈ D'.inDarts, D'.circleTrans d = D.circleTrans (unskipDart v d) ∨ D.circleTrans (unskipDart v d) ≤ 3))
  rw [hD'cpx, hDcpx]
  refine ⟨hbij.1, fun heq => ?_⟩
  have hpt_eq := hbij.2 heq
  have hall_wt : ∀ d ∈ D'.inDarts,
      D'.circleTrans d / 2 - 1 = D.circleTrans (unskipDart v d) / 2 - 1 := by
    intro d hd
    let r := D'.orbitMin d
    have hms' := D'.orbitMin_spec hd
    have hr_in : r ∈ D'.inDarts := by
      obtain ⟨k, hk⟩ := hms'.1
      change D'.orbitMin d ∈ D'.inDarts
      rw [← hk]
      exact repeat_mem (fun u hu => D'.seifertNext_mem hu) hd k
    have hr_rep : r ∈ reps' := by
      refine List.mem_filter.mpr ⟨hr_in, beq_iff_eq.mpr ?_⟩
      exact D'.orbitMin_eq_of_sameOrbit hd hr_in hms'.1
    have h1 := D'.circleTrans_eq_of_sameOrbit hd hr_in hms'.1
    have h2 := hpt_eq r hr_rep
    have hud_in := ((hin_unskip d).mp hd).2
    have hur_in := ((hin_unskip r).mp hr_in).2
    have hφ_in : φ_r r ∈ D.inDarts := (List.mem_filter.mp (List.mem_of_mem_erase (hφ_mem r hr_rep))).1
    have horb_ur : SameOrbit D.seifertNext (unskipDart v d) (φ_r r) :=
      sameOrbit_trans ((horb_iff d hd r hr_in).mp hms'.1) (D.orbitMin_spec hur_in).1
    have h3 := D.circleTrans_eq_of_sameOrbit hud_in hφ_in horb_ur
    rw [h1, h2, ← h3]
  constructor
  · intro hge4
    have hsp_in := hin_skip p_in hp_in hp_ne_v
    have hwt := hall_wt (skipDart v p_in) hsp_in
    rw [unskipDart_skipDart hp_ne_v] at hwt
    have horb_ap : SameOrbit D.seifertNext a_in p_in :=
      sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu)
        hp_in ⟨1, D.seifertNext_prev ha_in⟩
    have hct_ap : D.circleTrans a_in = D.circleTrans p_in :=
      D.circleTrans_eq_of_sameOrbit ha_in hp_in horb_ap
    have hcmp := (htr_cmp (skipDart v p_in) hsp_in).2 (by rwa [unskipDart_skipDart hp_ne_v])
    rw [unskipDart_skipDart hp_ne_v] at hcmp
    have hpw_ne : p_in ≠ w_in := by
      intro hpw
      have hlen : (D.orbitList a_in).length ≤ 2 := by
        have ⟨hm, hnd⟩ := D.orbitList_exact ha_in
        refine nodup_sub_pair_length (a := a_in) (b := p_in) hnd (fun x hx => ?_)
        obtain ⟨k, rfl⟩ := (hm x).mp hx
        have h2 : ∀ j, Nat.repeat D.seifertNext j a_in = a_in ∨ Nat.repeat D.seifertNext j a_in = p_in := by
          intro j; induction j with
          | zero => left; rfl
          | succ j ih =>
            rcases ih with h | h
            · right; show D.seifertNext (Nat.repeat D.seifertNext j a_in) = p_in
              rw [h]; exact hpw.symm
            · left; show D.seifertNext (Nat.repeat D.seifertNext j a_in) = a_in
              rw [h]; exact D.seifertNext_prev ha_in
        exact h2 k
      have hct_le : D.circleTrans a_in ≤ 2 :=
        Nat.le_trans (List.length_filter_le ..) hlen
      omega
    by_cases hlt : D'.circleTrans (skipDart v p_in) < D.circleTrans p_in
    · rcases hcmp.2.1 hlt with h | ⟨hd2, _, _⟩
      · exact (hpw_ne h).elim
      · omega
    · exact hcmp.2.2 (by omega) hpw_ne
  · intro d hd
    have hwt := hall_wt d hd
    have hcmp := htr_cmp d hd
    by_cases horb : SameOrbit D.seifertNext a_in (unskipDart v d)
    · have h2 := hcmp.2 horb
      by_cases hlt : D'.circleTrans d < D.circleTrans (unskipDart v d)
      · rcases h2.2.1 hlt with hpw | ⟨hd2, _, _⟩
        · right
          have horb_da := sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu)
            ha_in horb
          rw [D.circleTrans_eq_of_sameOrbit ((hin_unskip d).mp hd).2 ha_in horb_da]
          have ⟨hm, hnd⟩ := D.orbitList_exact ha_in
          have hlen : (D.orbitList a_in).length ≤ 2 := by
            refine nodup_sub_pair_length (a := a_in) (b := p_in) hnd (fun x hx => ?_)
            obtain ⟨k, rfl⟩ := (hm x).mp hx
            have h2' : ∀ j, Nat.repeat D.seifertNext j a_in = a_in ∨ Nat.repeat D.seifertNext j a_in = p_in := by
              intro j; induction j with
              | zero => left; rfl
              | succ j ih =>
                rcases ih with h | h
                · right; show D.seifertNext (Nat.repeat D.seifertNext j a_in) = p_in
                  rw [h]; exact hpw.symm
                · left; show D.seifertNext (Nat.repeat D.seifertNext j a_in) = a_in
                  rw [h]; exact D.seifertNext_prev ha_in
            exact h2' k
          exact Nat.le_trans (List.length_filter_le ..) (by omega)
        · right; omega
      · left; omega
    · left; exact hcmp.1 horb

theorem Diagram.deleteCurl_cpx_le {D : Diagram} {v : Nat} (hn : 1 < D.n) (hc : D.IsCurl v) :
    (D.deleteCurl v hn hc).cpx ≤ D.cpx :=
  (D.deleteCurl_cpx_and_pass hn hc).1

open Diagram (swapMate)

/-- Pure edge-splicing operator on a dart matching `m`. -/
def splice (m : Nat → Nat) (a b : Nat) (y : Nat) : Nat :=
  if y == a then b else if y == b then a else m y

/-- Pure algebraic commutation of a 2-dart edge splice `(x, xo)` with a 6-dart Figure 11 swap. -/
theorem splice_swapMate {m : Nat → Nat} {p d1 a e1 b q x xo u w y : Nat}
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (hd1e1 : d1 ≠ e1) (hd1q : d1 ≠ q) (he1q : e1 ≠ q)
    (hpd1 : p ≠ d1) (hpe1 : p ≠ e1) (hpq : p ≠ q)
    (had1 : a ≠ d1) (hae1 : a ≠ e1) (haq : a ≠ q)
    (hbd1 : b ≠ d1) (hbe1 : b ≠ e1) (hbq : b ≠ q)
    (hxp : x ≠ p) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxod1 : xo ≠ d1) (hxoe1 : xo ≠ e1) (hxoq : xo ≠ q)
    (hud1 : u ≠ d1) (hue1 : u ≠ e1) (huq : u ≠ q)
    (hwp : w ≠ p) (hwa : w ≠ a) (hwb : w ≠ b)
    (hmp : m p = d1) (hmd1 : m d1 = p)
    (hma : m a = e1) (hme1 : m e1 = a)
    (hmb : m b = q) (hmq : m q = b)
    (hmx : m x = u) (hmu : m u = x)
    (hmxo : m xo = w) (hmw : m w = xo)
    (hdisj : (xo = p → x ≠ d1 ∧ x ≠ e1 ∧ x ≠ q) ∧
             (xo = a → x ≠ d1 ∧ x ≠ e1 ∧ x ≠ q) ∧
             (xo = b → x ≠ d1 ∧ x ≠ e1 ∧ x ≠ q))
    (hyx : y ≠ x) (hyxo : y ≠ xo) :
    let m' := swapMate m p d1 a e1 b q
    splice m' (m' x) (m' xo) y =
      swapMate (splice m u w)
        (if xo = p then u else p) (if x = d1 then w else d1)
        (if xo = a then u else a) (if x = e1 then w else e1)
        (if xo = b then u else b) (if x = q then w else q) y := by
  have hu_ne : (x ≠ d1 → u ≠ p) ∧ (x ≠ e1 → u ≠ a) ∧ (x ≠ q → u ≠ b) :=
    ⟨fun h heq => h (by rw [← hmu, heq, hmp]),
     fun h heq => h (by rw [← hmu, heq, hma]),
     fun h heq => h (by rw [← hmu, heq, hmb])⟩
  have hw_ne : (xo ≠ p → w ≠ d1) ∧ (xo ≠ a → w ≠ e1) ∧ (xo ≠ b → w ≠ q) :=
    ⟨fun h heq => h (by rw [← hmw, heq, hmd1]),
     fun h heq => h (by rw [← hmw, heq, hme1]),
     fun h heq => h (by rw [← hmw, heq, hmq])⟩
  have h1 : xo = p → w = d1 := fun h => by rw [← hmxo, h, hmp]
  have h2 : xo = a → w = e1 := fun h => by rw [← hmxo, h, hma]
  have h3 : xo = b → w = q := fun h => by rw [← hmxo, h, hmb]
  have h4 : x = d1 → u = p := fun h => by rw [← hmx, h, hmd1]
  have h5 : x = e1 → u = a := fun h => by rw [← hmx, h, hme1]
  have h6 : x = q → u = b := fun h => by rw [← hmx, h, hmq]
  dsimp only
  by_cases c1 : xo = p
  · obtain ⟨hxd, hxe, hxq⟩ := hdisj.1 c1
    have hup := hu_ne.1 hxd; have hua := hu_ne.2.1 hxe; have hub := hu_ne.2.2 hxq
    have hwd := h1 c1
    have hm'x : swapMate m p d1 a e1 b q x = u := by
      unfold swapMate; simp [beq_false_of_ne hxp, beq_false_of_ne hxe, beq_false_of_ne hxb,
                             beq_false_of_ne hxd, beq_false_of_ne hxa, beq_false_of_ne hxq, hmx]
    have hm'xo : swapMate m p d1 a e1 b q xo = e1 := by unfold swapMate; simp [c1]
    rw [hm'x, hm'xo]; simp only [c1, hxd, hxe, hxq, hpa, hpb, ↓reduceIte]
    unfold splice swapMate; simp only [beq_iff_eq]
    by_cases hyp : y = p; · exact (hyxo (hyp.trans c1.symm)).elim
    by_cases hye : y = e1; · rw [hye]; simp [hue1.symm]
    by_cases hyb : y = b; · rw [hyb]; simp [hpb.symm, hbe1, hub.symm]
    by_cases hyd : y = d1; · rw [hyd]; simp [hpd1.symm, hd1e1, hbd1.symm, hud1.symm]
    by_cases hya : y = a; · rw [hya]; simp [hpa.symm, hae1, had1, hua.symm]
    by_cases hyq : y = q; · rw [hyq]; simp [hpq.symm, he1q.symm, hbq.symm, hd1q.symm, haq.symm, huq.symm]
    by_cases hyu : y = u; · rw [hyu]; simp
    simp [hyp, hye, hyb, hyd, hya, hyq, hyu, hwd]
  · by_cases c2 : xo = a
    · obtain ⟨hxd, hxe, hxq⟩ := hdisj.2.1 c2
      have hup := hu_ne.1 hxd; have hua := hu_ne.2.1 hxe; have hub := hu_ne.2.2 hxq
      have hwe := h2 c2
      have hm'x : swapMate m p d1 a e1 b q x = u := by
        unfold swapMate; simp [beq_false_of_ne hxp, beq_false_of_ne hxe, beq_false_of_ne hxb,
                               beq_false_of_ne hxd, beq_false_of_ne hxa, beq_false_of_ne hxq, hmx]
      have hm'xo : swapMate m p d1 a e1 b q xo = q := by
        unfold swapMate; simp [c2, beq_false_of_ne hpa.symm, beq_false_of_ne hae1, beq_false_of_ne hab, beq_false_of_ne had1]
      rw [hm'x, hm'xo]; simp only [c2, hpa.symm, hab, hxd, hxe, hxq, ↓reduceIte]
      unfold splice swapMate; simp only [beq_iff_eq]
      by_cases hya : y = a; · exact (hyxo (hya.trans c2.symm)).elim
      by_cases hyp : y = p; · rw [hyp]; simp [hup.symm, hpq]
      by_cases hye : y = e1; · rw [hye]; simp [hue1.symm, he1q, hpe1.symm]
      by_cases hyb : y = b; · rw [hyb]; simp [hub.symm, hbq, hpb.symm, hbe1]
      by_cases hyd : y = d1; · rw [hyd]; simp [hud1.symm, hd1q, hpd1.symm, hd1e1, hbd1.symm]
      by_cases hyq : y = q; · rw [hyq]; simp [huq.symm, hpq.symm, he1q.symm, hbq.symm, hd1q.symm]
      by_cases hyu : y = u; · rw [hyu]; simp [hup, hue1, hub, hud1]
      simp [hyp, hye, hyb, hyd, hya, hyq, hyu, hwe]
    · by_cases c3 : xo = b
      · obtain ⟨hxd, hxe, hxq⟩ := hdisj.2.2 c3
        have hup := hu_ne.1 hxd; have hua := hu_ne.2.1 hxe; have hub := hu_ne.2.2 hxq
        have hwq := h3 c3
        have hm'x : swapMate m p d1 a e1 b q x = u := by
          unfold swapMate; simp [beq_false_of_ne hxp, beq_false_of_ne hxe, beq_false_of_ne hxb,
                                 beq_false_of_ne hxd, beq_false_of_ne hxa, beq_false_of_ne hxq, hmx]
        have hm'xo : swapMate m p d1 a e1 b q xo = d1 := by
          unfold swapMate; simp [c3, beq_false_of_ne hpb.symm, beq_false_of_ne hbe1]
        rw [hm'x, hm'xo]; simp only [c3, hpb.symm, hab.symm, hxd, hxe, hxq, ↓reduceIte]
        unfold splice swapMate; simp only [beq_iff_eq]
        by_cases hyb : y = b; · exact (hyxo (hyb.trans c3.symm)).elim
        by_cases hyp : y = p; · rw [hyp]; simp [hup.symm, hpd1]
        by_cases hye : y = e1; · rw [hye]; simp [hue1.symm, hd1e1.symm, hpe1.symm]
        by_cases hyd : y = d1; · rw [hyd]; simp [hud1.symm, hpd1.symm, hd1e1]
        by_cases hya : y = a; · rw [hya]; simp [hua.symm, had1, hpa.symm, hae1, hab]
        by_cases hyq : y = q; · rw [hyq]; simp [huq.symm, hd1q.symm, hpq.symm, he1q.symm, haq.symm, hbq.symm]
        by_cases hyu : y = u; · rw [hyu]; simp [hup, hue1]
        simp [hyp, hye, hyb, hyd, hya, hyq, hyu, hwq]
      · have hwd1 := hw_ne.1 c1; have hwe1 := hw_ne.2.1 c2; have hwq := hw_ne.2.2 c3
        have hm'xo : swapMate m p d1 a e1 b q xo = w := by
          unfold swapMate; simp [beq_false_of_ne c1, beq_false_of_ne hxoe1, beq_false_of_ne c3,
                                 beq_false_of_ne hxod1, beq_false_of_ne c2, beq_false_of_ne hxoq, hmxo]
        by_cases c4 : x = d1
        · have hup := h4 c4
          have hm'x : swapMate m p d1 a e1 b q x = b := by
            unfold swapMate; simp [c4, beq_false_of_ne hpd1.symm, beq_false_of_ne hd1e1, beq_false_of_ne hbd1.symm]
          rw [hm'x, hm'xo]; simp only [c1, c2, c3, c4, hd1e1, hd1q, ↓reduceIte]
          unfold splice swapMate; simp only [beq_iff_eq]
          by_cases hyd : y = d1; · exact (hyx (hyd.trans c4.symm)).elim
          by_cases hyp : y = p; · rw [hyp]; simp [hpb, hwp.symm]
          by_cases hye : y = e1; · rw [hye]; simp [hbe1.symm, hwe1.symm, hpe1.symm]
          by_cases hyb : y = b; · rw [hyb]; simp [hpb.symm, hbe1]
          by_cases hya : y = a; · rw [hya]; simp [hab, hwa.symm, hpa.symm, hae1, had1]
          by_cases hyq : y = q; · rw [hyq]; simp [hbq.symm, hwq.symm, hpq.symm, he1q.symm, haq.symm, hd1q.symm]
          by_cases hyw : y = w; · rw [hyw]; simp [hwb, hwp, hwe1]
          simp [hyp, hye, hyb, hyd, hya, hyq, hyw, hup]
        · by_cases c5 : x = e1
          · have hua := h5 c5
            have hm'x : swapMate m p d1 a e1 b q x = p := by
              unfold swapMate; simp [c5, beq_false_of_ne hpe1.symm]
            rw [hm'x, hm'xo]; simp only [c1, c2, c3, c5, hd1e1.symm, he1q, ↓reduceIte]
            unfold splice swapMate; simp only [beq_iff_eq]
            by_cases hye : y = e1; · exact (hyx (hye.trans c5.symm)).elim
            by_cases hyp : y = p; · rw [hyp]; simp
            by_cases hyb : y = b; · rw [hyb]; simp [hpb.symm, hwb.symm, hbe1]
            by_cases hyd : y = d1; · rw [hyd]; simp [hpd1.symm, hwd1.symm, hbd1.symm, hd1e1]
            by_cases hya : y = a; · rw [hya]; simp [hpa.symm, hwa.symm, hab, had1, hae1]
            by_cases hyq : y = q; · rw [hyq]; simp [hpq.symm, hwq.symm, hbq.symm, hd1q.symm, haq.symm, he1q.symm]
            by_cases hyw : y = w; · rw [hyw]; simp [hwp]
            simp [hyp, hye, hyb, hyd, hya, hyq, hyw, hua]
          · by_cases c6 : x = q
            · have hub := h6 c6
              have hm'x : swapMate m p d1 a e1 b q x = a := by
                unfold swapMate; simp [c6, beq_false_of_ne hpq.symm, beq_false_of_ne he1q.symm,
                                       beq_false_of_ne hbq.symm, beq_false_of_ne hd1q.symm, beq_false_of_ne haq.symm]
              rw [hm'x, hm'xo]; simp only [c1, c2, c3, c6, hd1q.symm, he1q.symm, ↓reduceIte]
              unfold splice swapMate; simp only [beq_iff_eq]
              by_cases hyq : y = q; · exact (hyx (hyq.trans c6.symm)).elim
              by_cases hyp : y = p; · rw [hyp]; simp [hpa, hwp.symm]
              by_cases hye : y = e1; · rw [hye]; simp [hae1.symm, hwe1.symm, hpe1.symm]
              by_cases hyb : y = b; · rw [hyb]; simp [hab.symm, hwb.symm, hpb.symm, hbe1]
              by_cases hyd : y = d1; · rw [hyd]; simp [had1.symm, hwd1.symm, hpd1.symm, hd1e1, hbd1.symm]
              by_cases hya : y = a; · rw [hya]; simp [hpa.symm, hae1, hab, had1]
              by_cases hyw : y = w; · rw [hyw]; simp [hwa, hwp, hwe1, hwb, hwd1]
              simp [hyp, hye, hyb, hyd, hya, hyq, hyw, hub]
            · have hup := hu_ne.1 c4; have hua := hu_ne.2.1 c5; have hub := hu_ne.2.2 c6
              have hm'x : swapMate m p d1 a e1 b q x = u := by
                unfold swapMate; simp [beq_false_of_ne hxp, beq_false_of_ne c5, beq_false_of_ne hxb,
                                       beq_false_of_ne c4, beq_false_of_ne hxa, beq_false_of_ne c6, hmx]
              rw [hm'x, hm'xo]; simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]
              unfold splice swapMate; simp only [beq_iff_eq]
              by_cases hyp : y = p; · rw [hyp]; simp [hup.symm, hwp.symm]
              by_cases hye : y = e1; · rw [hye]; simp [hue1.symm, hwe1.symm, hpe1.symm]
              by_cases hyb : y = b; · rw [hyb]; simp [hub.symm, hwb.symm, hpb.symm, hbe1]
              by_cases hyd : y = d1; · rw [hyd]; simp [hud1.symm, hwd1.symm, hpd1.symm, hd1e1, hbd1.symm]
              by_cases hya : y = a; · rw [hya]; simp [hua.symm, hwa.symm, hpa.symm, hae1, hab, had1]
              by_cases hyq : y = q; · rw [hyq]; simp [huq.symm, hwq.symm, hpq.symm, he1q.symm, hbq.symm, hd1q.symm, haq.symm]
              by_cases hyu : y = u; · rw [hyu]; simp [hup, hue1, hub, hud1, hua, huq]
              by_cases hyw : y = w; · rw [hyw]; simp [hwp, hwe1, hwb, hwd1, hwa, hwq]
              simp [hyp, hye, hyb, hyd, hya, hyq, hyu, hyw]

/-- Deleting a curl at `v` when complexity is preserved commutes with every
Figure 11 crossing swap: `v` remains a curl after the swap, and deleting `v`
before and after the swap gives diagrams related by a Figure 11 crossing swap. -/
theorem Diagram.deleteCurl_swap_commute {D D' : Diagram} {v : Nat}
    (hn : 1 < D.n) (hc : D.IsCurl v)
    (hcpx : (D.deleteCurl v hn hc).cpx = D.cpx)
    (hsw : D.Fig11Swap D') :
    ∃ hc' : D'.IsCurl v,
      (D.deleteCurl v hn hc).Fig11Swap (D'.deleteCurl v (by rw [hsw.1]; exact hn) hc') := by
  obtain ⟨hn', hsign', d1, d_a, e1, e_b, s, k1, k2,
    hd1, htr, hprev, hk1, hall1, he1, hk2, hall2, hq, hmate'⟩ := hsw
  dsimp only at hmate'
  let D_del := D.deleteCurl v hn hc
  let l_in := curlLoopIn D v
  let l_out := smoothOut D.sign l_in
  let a_in := curlPassIn D v
  let a_out_v := smoothOut D.sign a_in
  let p_a := D.seifertPrev a_in
  let w_a := D.seifertNext a_in
  let p_sw := D.seifertPrev d1
  let p_out := smoothOut D.sign p_sw
  let a_out := smoothOut D.sign d_a
  let b_out := smoothOut D.sign e_b
  let q := D.seifertNext e_b
  have hv : v < D.n := hc.1
  have hl_spec := curlLoopIn_spec hc
  have ha_spec := curlPassIn_spec hv
  have ha_in : a_in ∈ D.inDarts := ha_spec.1
  have hp_a_in : p_a ∈ D.inDarts := D.seifertPrev_mem ha_in
  have hw_a_in : w_a ∈ D.inDarts := D.seifertNext_mem ha_in
  have hext := curl_nonloop_external hn hc
  have hp_a_ne_v : p_a / 4 ≠ v := by
    show smoothIn D.sign (D.mate a_in) / 4 ≠ v; rw [smoothIn_div]; exact hext.1
  have hw_a_ne_v : w_a / 4 ≠ v := hext.2
  have hp_sw_in : p_sw ∈ D.inDarts := D.seifertPrev_mem hd1
  have hda_in : d_a ∈ D.inDarts := hk1 ▸ repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 k1
  have he1_in : e1 ∈ D.inDarts := he1 ▸ D.seifertNext_mem hda_in
  have heb_in : e_b ∈ D.inDarts := hk2 ▸ repeat_mem (fun u hu => D.seifertNext_mem hu) he1_in k2
  have hq_in : q ∈ D.inDarts := D.seifertNext_mem heb_in
  have hsn_sym : ∀ x ∈ D.inDarts, ∀ y ∈ D.inDarts, SameOrbit D.seifertNext x y → SameOrbit D.seifertNext y x :=
    fun _ hx _ _ h => sameOrbit_symm (fun u hu => D.seifertNext_mem hu) (fun u hu => D.seifertPrev_next hu) hx h
  -- All swap incoming darts are on the orbit of d1
  have horb_p_sw : SameOrbit D.seifertNext d1 p_sw :=
    hsn_sym _ hp_sw_in _ hd1 ⟨1, D.seifertNext_prev hd1⟩
  have horb_da : SameOrbit D.seifertNext d1 d_a := ⟨k1, hk1⟩
  have horb_e1 : SameOrbit D.seifertNext d1 e1 := sameOrbit_trans horb_da ⟨1, he1⟩
  have horb_eb : SameOrbit D.seifertNext d1 e_b := sameOrbit_trans horb_e1 ⟨k2, hk2⟩
  have horb_q : SameOrbit D.seifertNext d1 q := sameOrbit_trans horb_eb ⟨1, rfl⟩
  -- l_in is NOT on the orbit of d1 (since circleTrans l_in = 0 < 4 ≤ circleTrans d1)
  have hl_not_orb : ¬ SameOrbit D.seifertNext d1 l_in := by
    intro horb
    have hct := D.circleTrans_eq_of_sameOrbit hd1 hl_spec.1 horb
    have hl_tr0 : D.circleTrans l_in = 0 := by
      have ⟨hm, _⟩ := D.orbitList_exact hl_spec.1
      have hfix : ∀ j, Nat.repeat D.seifertNext j l_in = l_in := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => show D.seifertNext (Nat.repeat D.seifertNext j l_in) = l_in; rw [ih]; exact hl_spec.2.2
      have hfil : (D.orbitList l_in).filter D.isTrans = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; obtain ⟨k, rfl⟩ := (hm x).mp hx; rw [hfix k]
        change ¬(side D.sign l_in != side D.sign (D.seifertNext l_in)) = true
        rw [hl_spec.2.2]; simp [l_in]
      simp [Diagram.circleTrans, hfil]
    change D.circleTrans d1 = D.circleTrans l_in at hct
    omega
  have hl_ne_orb : ∀ x, SameOrbit D.seifertNext d1 x → x ≠ l_in := fun x hx h => hl_not_orb (h ▸ hx)
  -- Helper: smoothOut is injective on inDarts, and outDarts ≠ inDarts
  have hso_ne_in : ∀ x ∈ D.inDarts, ∀ y ∈ D.inDarts, smoothOut D.sign x ≠ y := by
    intro x hx y hy h
    have h1 := smoothOut_isOut D.sign (D.mem_inDarts_iff.mp hx).2
    have h2 := isIn_iff_not_isOut D.sign y
    rw [(D.mem_inDarts_iff.mp hy).2, ← h, h1] at h2; cases h2
  have hso_inj : ∀ x ∈ D.inDarts, ∀ y ∈ D.inDarts, smoothOut D.sign x = smoothOut D.sign y → x = y := by
    intro x hx y hy h
    have := congrArg (smoothIn D.sign) h
    rwa [smoothIn_smoothOut D.sign (D.mem_inDarts_iff.mp hx).2,
         smoothIn_smoothOut D.sign (D.mem_inDarts_iff.mp hy).2] at this
  -- 1. Prove hc' : D'.IsCurl v and curlLoopIn D' v = l_in, curlPassIn D' v = a_in!
  have hl_out_lt : l_out < 4 * D.n := smoothOut_lt D.sign (D.mem_inDarts_iff.mp hl_spec.1).1
  have hl_out_mate' : D'.mate l_out = l_in := by
    rw [hmate' l_out hl_out_lt]
    have h1 : l_out ≠ p_out := fun h => hl_ne_orb p_sw horb_p_sw (hso_inj _ hl_spec.1 _ hp_sw_in h).symm
    have h2 : l_out ≠ e1 := hso_ne_in _ hl_spec.1 _ he1_in
    have h3 : l_out ≠ b_out := fun h => hl_ne_orb e_b horb_eb (hso_inj _ hl_spec.1 _ heb_in h).symm
    have h4 : l_out ≠ d1 := hso_ne_in _ hl_spec.1 _ hd1
    have h5 : l_out ≠ a_out := fun h => hl_ne_orb d_a horb_da (hso_inj _ hl_spec.1 _ hda_in h).symm
    have h6 : l_out ≠ q := hso_ne_in _ hl_spec.1 _ hq_in
    simp only [p_out, p_sw, a_out, b_out, q] at h1 h3 h5 h6
    unfold swapMate
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
               beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6,
               Bool.false_eq_true, ↓reduceIte]
    exact curlLoopIn_mate_out hc
  have hsign'_eq : ∀ d < 4 * D.n, isInBool D'.sign d = isInBool D.sign d ∧
      smoothOut D'.sign d = smoothOut D.sign d ∧ side D'.sign d = side D.sign d := by
    intro d hd
    have hdv : d / 4 < D.n := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold isInBool overIn; rw [hsign' (d / 4) hdv]
    · unfold smoothOut overOut; rw [hsign' (d / 4) hdv]
    · unfold side; rw [hsign' (d / 4) hdv]
  have hc' : D'.IsCurl v := by
    refine ⟨hn'.symm ▸ hv, l_in, ?_, hl_spec.2.1, ?_⟩
    · rw [Diagram.mem_inDarts_iff]
      have h1 := D.mem_inDarts_iff.mp hl_spec.1
      exact ⟨hn'.symm ▸ h1.1, (hsign'_eq l_in h1.1).1.trans h1.2⟩
    · change D'.mate (smoothOut D'.sign l_in) = l_in
      rw [(hsign'_eq l_in (D.mem_inDarts_iff.mp hl_spec.1).1).2.1]
      exact hl_out_mate'
  have hloop_eq : curlLoopIn D' v = l_in := by
    have hn_D' : 1 < D'.n := hn'.symm ▸ hn
    have hspec' := curlLoopIn_spec hc'
    have hext' := curl_nonloop_external hn_D' hc'
    have hpspec' := curlPassIn_spec (hn'.symm ▸ hv)
    -- Both curlLoopIn D' v and l_in are in D'.inDarts at v with seifertNext = self;
    -- by curl_nonloop_external on D', curlPassIn D' v cannot have seifertNext = self!
    have hl_in_D' : l_in ∈ D'.inDarts := by
      rw [Diagram.mem_inDarts_iff]
      have h1 := D.mem_inDarts_iff.mp hl_spec.1
      exact ⟨hn'.symm ▸ h1.1, (hsign'_eq l_in h1.1).1.trans h1.2⟩
    rcases inDarts_at_v D' v l_in hl_in_D' hl_spec.2.1 with h | h
    · exact h.symm
    · -- Impossible: l_in = curlPassIn D' v contradicts hext'.2!
      have hsn_l : D'.mate (smoothOut D'.sign l_in) = l_in := by
        rw [(hsign'_eq l_in (D.mem_inDarts_iff.mp hl_spec.1).1).2.1]; exact hl_out_mate'
      rw [h] at hsn_l
      exact (hext'.2 (by rw [hsn_l, hpspec'.2.1])).elim
  have hpass_eq : curlPassIn D' v = a_in := by
    have h1 : overIn D'.sign v = overIn D.sign v := by unfold overIn; rw [hsign' v hv]
    unfold curlPassIn
    have h0_iff : (D'.seifertNext (4 * v) == 4 * v) = (D.seifertNext (4 * v) == 4 * v) := by
      have hl_unfold : (if (D'.seifertNext (4 * v) == 4 * v) = true then 4 * v else 4 * v + overIn D'.sign v) =
                       (if (D.seifertNext (4 * v) == 4 * v) = true then 4 * v else 4 * v + overIn D.sign v) := hloop_eq
      rw [h1] at hl_unfold
      cases hb1 : (D'.seifertNext (4 * v) == 4 * v) <;> cases hb2 : (D.seifertNext (4 * v) == 4 * v)
      · rfl
      · simp [hb1, hb2, overIn] at hl_unfold; split at hl_unfold <;> omega
      · simp [hb1, hb2, overIn] at hl_unfold; split at hl_unfold <;> omega
      · rfl
    rw [h0_iff, h1]; rfl
  -- 2. Prove d1 ≠ q (from 4 ≤ D.circleTrans d1) and pairwise distinctness of swap darts
  have hd1_ne_q : d1 ≠ q := by
    intro hqeq
    have ⟨hm, hnd⟩ := D.orbitList_exact hd1
    have hsub : ∀ x ∈ (D.orbitList d1).filter D.isTrans, x = d_a ∨ x = e_b := by
      intro x hx
      obtain ⟨hx_orb, hx_tr⟩ := List.mem_filter.mp hx
      obtain ⟨k, rfl⟩ := (hm x).mp hx_orb
      -- Every Nat.repeat D.seifertNext k d1 is in R1 (i ≤ k1) or R2 (j ≤ k2)
      have hcycle : ∀ n, (∃ i ≤ k1, Nat.repeat D.seifertNext n d1 = Nat.repeat D.seifertNext i d1) ∨
                         (∃ j ≤ k2, Nat.repeat D.seifertNext n d1 = Nat.repeat D.seifertNext j e1) := by
        intro n; induction n with
        | zero => left; exact ⟨0, Nat.zero_le _, rfl⟩
        | succ n ih =>
          rcases ih with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
          · show (∃ i ≤ k1, D.seifertNext (Nat.repeat D.seifertNext n d1) = _) ∨ _
            rw [heq]
            by_cases hik : i < k1
            · left; exact ⟨i + 1, by omega, rfl⟩
            · have hi_eq : i = k1 := by omega
              right; refine ⟨0, Nat.zero_le _, ?_⟩
              show D.seifertNext (Nat.repeat D.seifertNext n d1) = e1
              rw [heq, hi_eq, hk1, he1]
          · show _ ∨ (∃ j ≤ k2, D.seifertNext (Nat.repeat D.seifertNext n d1) = _)
            rw [heq]
            by_cases hjk : j < k2
            · right; exact ⟨j + 1, by omega, rfl⟩
            · have hj_eq : j = k2 := by omega
              left; refine ⟨0, Nat.zero_le _, ?_⟩
              show D.seifertNext (Nat.repeat D.seifertNext n d1) = d1
              rw [heq, hj_eq, hk2]; exact hqeq.symm
      rcases hcycle k with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
      · rw [heq] at hx_tr ⊢
        by_cases hik : i < k1
        · exfalso
          have h1 := hall1 i hi
          have h2 := hall1 (i + 1) (by omega)
          change (side D.sign (Nat.repeat D.seifertNext i d1) != side D.sign (Nat.repeat D.seifertNext (i + 1) d1)) = true at hx_tr
          rw [h1, h2] at hx_tr; simp at hx_tr
        · left; rw [show i = k1 by omega, hk1]
      · rw [heq] at hx_tr ⊢
        by_cases hjk : j < k2
        · exfalso
          have h1 := hall2 j hj
          have h2 := hall2 (j + 1) (by omega)
          change (side D.sign (Nat.repeat D.seifertNext j e1) != side D.sign (Nat.repeat D.seifertNext (j + 1) e1)) = true at hx_tr
          rw [h1, h2] at hx_tr; simp at hx_tr
        · right; rw [show j = k2 by omega, hk2]
    have hle := nodup_sub_pair_length (a := d_a) (b := e_b) (hnd.filter D.isTrans) hsub
    exact absurd hle (by unfold Diagram.circleTrans at htr; omega)
  have hd1_side : side D.sign d1 = s := hall1 0 (Nat.zero_le _)
  have hda_side : side D.sign d_a = s := hk1 ▸ hall1 k1 (Nat.le_refl _)
  have he1_side : side D.sign e1 = !s := hall2 0 (Nat.zero_le _)
  have heb_side : side D.sign e_b = !s := hk2 ▸ hall2 k2 (Nat.le_refl _)
  have hd1_ne_e1 : d1 ≠ e1 := fun h => by rw [h, he1_side] at hd1_side; cases s <;> cases hd1_side
  have hq_ne_e1 : q ≠ e1 := fun h => by change side D.sign q = s at hq; rw [h, he1_side] at hq; cases s <;> cases hq
  have hp_sw_ne_da : p_sw ≠ d_a := fun h => by change side D.sign p_sw = !s at hprev; rw [h, hda_side] at hprev; cases s <;> cases hprev
  have hp_sw_ne_eb : p_sw ≠ e_b := fun h => hd1_ne_q (by
    have h1 : D.seifertNext p_sw = d1 := D.seifertNext_prev hd1
    rw [← h1, h])
  have hda_ne_eb : d_a ≠ e_b := fun h => by rw [h, heb_side] at hda_side; cases s <;> cases hda_side
  -- Also distinctness between {p_sw, d_a, e_b} and {d1, e1, q} that we need:
  have hp_sw_ne_d1 : p_sw ≠ d1 := fun h => by change side D.sign p_sw = !s at hprev; rw [h, hd1_side] at hprev; cases s <;> cases hprev
  have hp_sw_ne_q : p_sw ≠ q := fun h => by change side D.sign p_sw = !s at hprev; rw [h, hq] at hprev; cases s <;> cases hprev
  have hda_ne_e1 : d_a ≠ e1 := fun h => by rw [h, he1_side] at hda_side; cases s <;> cases hda_side
  have heb_ne_q : e_b ≠ q := fun h => by change side D.sign q = s at hq; rw [h, hq] at heb_side; cases s <;> cases heb_side
  have hda_ne_q : d_a ≠ q := fun h => by
    cases k1 with
    | zero => simp only [Nat.repeat] at hk1; exact hd1_ne_q (hk1.trans h)
    | succ k1' =>
      have hpre_da : D.seifertPrev d_a = Nat.repeat D.seifertNext k1' d1 := by
        rw [← hk1]; exact D.seifertPrev_next (repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 k1')
      have h1 : side D.sign (D.seifertPrev d_a) = s := by rw [hpre_da]; exact hall1 k1' (by omega)
      have h2 : D.seifertPrev q = e_b := D.seifertPrev_next heb_in
      rw [h, h2, heb_side] at h1; cases s <;> cases h1
  have heb_ne_d1 : e_b ≠ d1 := fun h => by rw [h, hd1_side] at heb_side; cases s <;> cases heb_side
  have hp_sw_ne_e1 : p_sw ≠ e1 := fun h => by
    cases k2 with
    | zero => simp only [Nat.repeat] at hk2; exact hp_sw_ne_eb (h.trans hk2)
    | succ k2' =>
      have h1 := hall2 1 (by omega)
      have h2 : Nat.repeat D.seifertNext 1 e1 = d1 := by
        show D.seifertNext e1 = d1; rw [← h]; exact D.seifertNext_prev hd1
      rw [h2, hd1_side] at h1; cases s <;> cases h1
  -- 3. Non-singleton property of a_in when a_in is on the orbit of d1!
  have hpass_info := (D.deleteCurl_cpx_and_pass hn hc).2 hcpx
  have ha_nonsingle : SameOrbit D.seifertNext d1 a_in →
      side D.sign a_in = side D.sign p_a ∨ side D.sign a_in = side D.sign w_a := fun horb => by
    have hct := D.circleTrans_eq_of_sameOrbit hd1 ha_in horb
    change D.circleTrans d1 = D.circleTrans a_in at hct
    exact hpass_info.1 (show 4 ≤ D.circleTrans (curlPassIn D v) by change 4 ≤ D.circleTrans a_in; omega)
  -- Helper lemmas for D_del.inDarts, D_del.seifertNext, D_del.seifertPrev
  have hin_unskip : ∀ d, d ∈ D_del.inDarts ↔ d < 4 * (D.n - 1) ∧ unskipDart v d ∈ D.inDarts := by
    intro d; rw [Diagram.mem_inDarts_iff, Diagram.mem_inDarts_iff]
    constructor
    · rintro ⟨hd, hib⟩; exact ⟨hd, unskipDart_lt hd, (isInBool_unskip D.sign v d).symm.trans hib⟩
    · rintro ⟨hd, _, hib⟩; exact ⟨hd, (isInBool_unskip D.sign v d).trans hib⟩
  have hin_skip : ∀ y ∈ D.inDarts, y / 4 ≠ v → skipDart v y ∈ D_del.inDarts := fun y hy hyv => by
    rw [hin_unskip, unskipDart_skipDart hyv]
    exact ⟨skipDart_lt hv (D.mem_inDarts_iff.mp hy).1 hyv, hy⟩
  have hside_del : ∀ y, y / 4 ≠ v → side D_del.sign (skipDart v y) = side D.sign y := fun y hyv => by
    change side (fun u => D.sign (unskipIdx v u)) (skipDart v y) = side D.sign y
    rw [side_unskip D.sign v (skipDart v y), unskipDart_skipDart hyv]
  have hdel_mate_raw : ∀ y < 4 * D.n, y / 4 ≠ v →
      unskipDart v (D_del.mate (skipDart v y)) = delMateRaw D v y := by
    intro y hy hyv
    have hlt : skipDart v y < 4 * (D.n - 1) := skipDart_lt hv hy hyv
    have hmlt : D_del.mate (skipDart v y) < 4 * (D.n - 1) := D_del.mate_lt _ hlt
    -- Since D_del.mate (skipDart v y) = skipDart v (delMateRaw D v y), apply unskipDart
    have hne : delMateRaw D v y / 4 ≠ v := by
      unfold delMateRaw
      by_cases h1 : y = D.mate a_in
      · rw [h1]; simp only [a_in, beq_self_eq_true, ↓reduceIte]; exact hext.2
      · by_cases h2 : y = D.mate a_out_v
        · rw [h2]
          have hne_uw : D.mate a_out_v ≠ D.mate a_in := fun h => by
            have ha_lt := (D.mem_inDarts_iff.mp ha_in).1
            have := congrArg D.mate h; rw [D.mate_inv _ (smoothOut_lt D.sign ha_lt), D.mate_inv _ ha_lt] at this
            exact hso_ne_in _ ha_in _ ha_in this
          simp only [a_in, a_out_v] at hne_uw ⊢
          simp only [beq_false_of_ne hne_uw, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hext.1
        · simp only [a_in, a_out_v] at h1 h2
          simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
          intro hmv
          rcases darts_at_v D v (D.mate y) hmv with h | h | h | h
          · have := congrArg D.mate h; rw [D.mate_inv y hy, curlLoopIn_mate hc] at this
            exact hyv (by rw [this, smoothOut_div, hl_spec.2.1])
          · have := congrArg D.mate h; rw [D.mate_inv y hy, curlLoopIn_mate_out hc] at this
            exact hyv (by rw [this, hl_spec.2.1])
          · have := congrArg D.mate h; rw [D.mate_inv y hy] at this; exact h1 this
          · have := congrArg D.mate h; rw [D.mate_inv y hy] at this; exact h2 this
    change unskipDart v (skipDart v (delMateRaw D v (unskipDart v (skipDart v y)))) = delMateRaw D v y
    rw [unskipDart_skipDart hyv, unskipDart_skipDart hne]
  have hsn_del : ∀ y ∈ D.inDarts, y / 4 ≠ v →
      D_del.seifertNext (skipDart v y) =
        skipDart v (if y = p_a then w_a else D.seifertNext y) := by
    intro y hy hyv
    have hy_lt := (D.mem_inDarts_iff.mp hy).1
    have hy_ib := (D.mem_inDarts_iff.mp hy).2
    have hsm : unskipDart v (smoothOut D_del.sign (skipDart v y)) = smoothOut D.sign y := by
      change unskipDart v (smoothOut (fun u => D.sign (unskipIdx v u)) (skipDart v y)) = smoothOut D.sign y
      rw [smoothOut_unskip D.sign v (skipDart v y), unskipDart_skipDart hyv]
    have hsm_eq : smoothOut D_del.sign (skipDart v y) = skipDart v (smoothOut D.sign y) := by
      have := congrArg (skipDart v) hsm; rwa [skipDart_unskipDart] at this
    have hsm_lt := smoothOut_lt D.sign hy_lt
    have hsm_v : smoothOut D.sign y / 4 ≠ v := by rw [smoothOut_div]; exact hyv
    have h1 : unskipDart v (D_del.seifertNext (skipDart v y)) = delMateRaw D v (smoothOut D.sign y) := by
      show unskipDart v (D_del.mate (smoothOut D_del.sign (skipDart v y))) = _
      rw [hsm_eq]; exact hdel_mate_raw _ hsm_lt hsm_v
    have h2 : delMateRaw D v (smoothOut D.sign y) = if y = p_a then w_a else D.seifertNext y := by
      unfold delMateRaw
      by_cases hyp : y = p_a
      · have hso_p : smoothOut D.sign p_a = D.mate a_in := by
          simp only [p_a, Diagram.seifertPrev]
          have ha_lt := (D.mem_inDarts_iff.mp ha_in).1
          have hu_out : isOutBool D.sign (D.mate a_in) = true := by
            have := (D.mate_alt _ (D.mate_lt _ ha_lt)).1
            rw [D.mate_inv _ ha_lt] at this; exact this.mpr (D.mem_inDarts_iff.mp ha_in).2
          exact smoothOut_smoothIn D.sign hu_out
        rw [hyp, hso_p]; simp only [a_in, w_a, Diagram.seifertNext, beq_self_eq_true, ↓reduceIte]
      · have hne_u : smoothOut D.sign y ≠ D.mate a_in := fun h => hyp (by
          have := congrArg (smoothIn D.sign) h; rwa [smoothIn_smoothOut D.sign hy_ib] at this)
        have hne_w : smoothOut D.sign y ≠ D.mate a_out_v := hso_ne_in y hy w_a hw_a_in
        simp only [a_in, a_out_v] at hne_u hne_w
        simp only [hyp, beq_false_of_ne hne_u, beq_false_of_ne hne_w, Bool.false_eq_true, ↓reduceIte, Diagram.seifertNext]
    have := congrArg (skipDart v) (h1.trans h2)
    rwa [skipDart_unskipDart] at this
  -- Helper: any dart y on the orbit of d1 with y ≠ a_in has y / 4 ≠ v!
  have horb_ne_v : ∀ y ∈ D.inDarts, SameOrbit D.seifertNext d1 y → y ≠ a_in → y / 4 ≠ v := by
    intro y hy horb hya hmv
    rcases inDarts_at_v D v y hy hmv with rfl | rfl
    · exact hl_ne_orb _ horb rfl
    · exact hya rfl
  -- Helper: strong induction shrinking any same-side run across curl v
  have hrun_del : ∀ (t : Bool) (k x : Nat), x ∈ D.inDarts → x / 4 ≠ v →
      (∀ i ≤ k, side D.sign (Nat.repeat D.seifertNext i x) = t) →
      Nat.repeat D.seifertNext k x / 4 ≠ v →
      SameOrbit D.seifertNext d1 x →
      ∃ k', Nat.repeat D_del.seifertNext k' (skipDart v x) = skipDart v (Nat.repeat D.seifertNext k x) ∧
            ∀ i ≤ k', side D_del.sign (Nat.repeat D_del.seifertNext i (skipDart v x)) = t := by
    intro t k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hx hxv hall hlast horbx
      cases k with
      | zero =>
        refine ⟨0, rfl, fun i hi => ?_⟩
        rw [show i = 0 by omega]; simp only [Nat.repeat]
        rw [hside_del x hxv]; exact hall 0 (Nat.le_refl 0)
      | succ k' =>
        have hx1_in := D.seifertNext_mem hx
        have horb1 : SameOrbit D.seifertNext d1 (D.seifertNext x) := sameOrbit_trans horbx ⟨1, rfl⟩
        by_cases hxp : x = p_a
        · -- D.seifertNext x = a_in, so k' ≥ 1 and next is w_a
          have hsx : D.seifertNext x = a_in := by rw [hxp]; exact D.seifertNext_prev ha_in
          cases k' with
          | zero =>
            simp only [Nat.repeat] at hlast
            rw [hsx] at hlast
            exact (hlast ha_spec.2.1).elim
          | succ k'' =>
            have hstep2 : ∀ i, Nat.repeat D.seifertNext (i + 2) x = Nat.repeat D.seifertNext i w_a := by
              intro i
              rw [repeat_succ_left, repeat_succ_left, hsx]
            have hdel1 : D_del.seifertNext (skipDart v x) = skipDart v w_a := by
              rw [hsn_del x hx hxv]; simp [hxp]
            obtain ⟨m, hm_eq, hm_all⟩ := ih k'' (by omega) w_a hw_a_in hw_a_ne_v
              (fun i hi => by rw [← hstep2 i]; exact hall (i + 2) (by omega))
              (by rw [← hstep2 k'']; exact hlast)
              (sameOrbit_trans horb1 (by rw [hsx]; exact ⟨1, rfl⟩))
            refine ⟨m + 1, ?_, fun i hi => ?_⟩
            · rw [repeat_succ_left, hdel1, hm_eq, ← hstep2 k'']
            · cases i with
              | zero => simp only [Nat.repeat]; rw [hside_del x hxv]; exact hall 0 (Nat.zero_le _)
              | succ i' => rw [repeat_succ_left, hdel1]; exact hm_all i' (by omega)
        · have hx1_ne_a : D.seifertNext x ≠ a_in := fun h => hxp (by
            have := congrArg D.seifertPrev h; rwa [D.seifertPrev_next hx] at this)
          have hx1_ne_v : D.seifertNext x / 4 ≠ v := horb_ne_v _ hx1_in horb1 hx1_ne_a
          have hdel1 : D_del.seifertNext (skipDart v x) = skipDart v (D.seifertNext x) := by
            rw [hsn_del x hx hxv]; simp [hxp]
          obtain ⟨m, hm_eq, hm_all⟩ := ih k' (by omega) (D.seifertNext x) hx1_in hx1_ne_v
            (fun i hi => by rw [← repeat_succ_left]; exact hall (i + 1) (by omega))
            (by rw [← repeat_succ_left]; exact hlast)
            horb1
          refine ⟨m + 1, ?_, fun i hi => ?_⟩
          · rw [repeat_succ_left, hdel1, hm_eq, ← repeat_succ_left]
          · cases i with
            | zero => simp only [Nat.repeat]; rw [hside_del x hxv]; exact hall 0 (Nat.zero_le _)
            | succ i' => rw [repeat_succ_left, hdel1]; exact hm_all i' (by omega)
  -- 4. Define the shrunk swap endpoints in D_del
  let d1_raw := if d1 = a_in then w_a else d1
  let da_raw := if d_a = a_in then p_a else d_a
  let e1_raw := if e1 = a_in then w_a else e1
  let eb_raw := if e_b = a_in then p_a else e_b
  let p_sw_raw := if p_sw = a_in then p_a else p_sw
  let q_raw := if q = a_in then w_a else q
  -- Check that if d1 = a_in then k1 ≥ 1 and w_a is in R1, etc.
  have hd1_raw_spec : d1_raw ∈ D.inDarts ∧ d1_raw / 4 ≠ v ∧ SameOrbit D.seifertNext d1 d1_raw ∧
      side D.sign d1_raw = s ∧ (d1 = a_in → d1 ≠ d_a) := by
    by_cases h : d1 = a_in
    · have hns := ha_nonsingle (h ▸ sameOrbit_refl _ d1)
      have hpa : p_a = p_sw := by simp only [p_a, p_sw, h]
      have hwa_side : side D.sign w_a = s := by
        rw [hpa, hprev, ← h, hd1_side] at hns
        rcases hns with h1 | h1
        · cases s <;> cases h1
        · exact h1.symm
      have hne_da : d1 ≠ d_a := fun heq => by
        have : w_a = e1 := by simp only [w_a, ← h, heq, he1]
        rw [this, he1_side] at hwa_side; cases s <;> cases hwa_side
      refine ⟨by simp [d1_raw, h, hw_a_in], by simp [d1_raw, h, hw_a_ne_v],
        by simp only [d1_raw, h, ↓reduceIte]; exact ⟨1, rfl⟩,
        by simp [d1_raw, h, hwa_side], fun _ => hne_da⟩
    · exact ⟨by simp [d1_raw, h, hd1], by simp [d1_raw, h]; exact horb_ne_v d1 hd1 (sameOrbit_refl _ d1) h,
        by simp only [d1_raw, h, ↓reduceIte]; exact sameOrbit_refl _ d1,
        by simp [d1_raw, h, hd1_side], fun h' => (h h').elim⟩
  have hda_raw_spec : da_raw ∈ D.inDarts ∧ da_raw / 4 ≠ v ∧ SameOrbit D.seifertNext d1 da_raw ∧
      side D.sign da_raw = s ∧ (d_a = a_in → d_a ≠ d1) := by
    by_cases h : d_a = a_in
    · have hns := ha_nonsingle (h ▸ horb_da)
      have hwa : w_a = e1 := by simp only [w_a, ← h, he1]
      have hpa_side : side D.sign p_a = s := by
        rw [hwa, he1_side, ← h, hda_side] at hns
        rcases hns with h1 | h1
        · exact h1.symm
        · cases s <;> cases h1
      have hne_d1 : d_a ≠ d1 := fun heq => by
        have : p_a = p_sw := by simp only [p_a, ← h, heq, p_sw]
        rw [this, hprev] at hpa_side; cases s <;> cases hpa_side
      refine ⟨by simp [da_raw, h, hp_a_in], by simp [da_raw, h, hp_a_ne_v],
        by simp only [da_raw, h, ↓reduceIte]; exact sameOrbit_trans (h ▸ horb_da) (hsn_sym _ hp_a_in _ ha_in ⟨1, D.seifertNext_prev ha_in⟩),
        by simp [da_raw, h, hpa_side], fun _ => hne_d1⟩
    · exact ⟨by simp [da_raw, h, hda_in], by simp [da_raw, h]; exact horb_ne_v d_a hda_in horb_da h,
        by simp only [da_raw, h, ↓reduceIte]; exact horb_da,
        by simp [da_raw, h, hda_side], fun h' => (h h').elim⟩
  have he1_raw_spec : e1_raw ∈ D.inDarts ∧ e1_raw / 4 ≠ v ∧ SameOrbit D.seifertNext d1 e1_raw ∧
      side D.sign e1_raw = !s ∧ (e1 = a_in → e1 ≠ e_b) := by
    by_cases h : e1 = a_in
    · have hns := ha_nonsingle (h ▸ horb_e1)
      have hpa : p_a = d_a := by simp only [p_a, ← h, ← he1]; exact D.seifertPrev_next hda_in
      have hwa_side : side D.sign w_a = !s := by
        rw [hpa, hda_side, ← h, he1_side] at hns
        rcases hns with h1 | h1
        · cases s <;> cases h1
        · exact h1.symm
      have hne_eb : e1 ≠ e_b := fun heq => by
        have : w_a = q := by simp only [w_a, ← h, heq, q]
        rw [this, hq] at hwa_side; cases s <;> cases hwa_side
      refine ⟨by simp [e1_raw, h, hw_a_in], by simp [e1_raw, h, hw_a_ne_v],
        by simp only [e1_raw, h, ↓reduceIte]
           have horb_a : SameOrbit D.seifertNext d1 a_in := h ▸ horb_e1
           exact sameOrbit_trans horb_a ⟨1, rfl⟩,
        by simp [e1_raw, h, hwa_side], fun _ => hne_eb⟩
    · exact ⟨by simp [e1_raw, h, he1_in], by simp [e1_raw, h]; exact horb_ne_v e1 he1_in horb_e1 h,
        by simp only [e1_raw, h, ↓reduceIte]; exact horb_e1,
        by simp [e1_raw, h, he1_side], fun h' => (h h').elim⟩
  have heb_raw_spec : eb_raw ∈ D.inDarts ∧ eb_raw / 4 ≠ v ∧ SameOrbit D.seifertNext d1 eb_raw ∧
      side D.sign eb_raw = !s ∧ (e_b = a_in → e_b ≠ e1) := by
    by_cases h : e_b = a_in
    · have hns := ha_nonsingle (h ▸ horb_eb)
      have hwa : w_a = q := by simp only [w_a, ← h, q]
      have hpa_side : side D.sign p_a = !s := by
        rw [hwa, hq, ← h, heb_side] at hns
        rcases hns with h1 | h1
        · exact h1.symm
        · cases s <;> cases h1
      have hne_e1 : e_b ≠ e1 := fun heq => by
        have : p_a = d_a := by simp only [p_a, ← h, heq, ← he1]; exact D.seifertPrev_next hda_in
        rw [this, hda_side] at hpa_side; cases s <;> cases hpa_side
      refine ⟨by simp [eb_raw, h, hp_a_in], by simp [eb_raw, h, hp_a_ne_v],
        by simp only [eb_raw, h, ↓reduceIte]
           have horb_a : SameOrbit D.seifertNext d1 a_in := h ▸ horb_eb
           exact sameOrbit_trans horb_a (hsn_sym _ hp_a_in _ ha_in ⟨1, D.seifertNext_prev ha_in⟩),
        by simp [eb_raw, h, hpa_side], fun _ => hne_e1⟩
    · exact ⟨by simp [eb_raw, h, heb_in], by simp [eb_raw, h]; exact horb_ne_v e_b heb_in horb_eb h,
        by simp only [eb_raw, h, ↓reduceIte]; exact horb_eb,
        by simp [eb_raw, h, heb_side], fun h' => (h h').elim⟩
  have hp_sw_raw_spec : p_sw_raw ∈ D.inDarts ∧ p_sw_raw / 4 ≠ v ∧ side D.sign p_sw_raw = !s := by
    by_cases h : p_sw = a_in
    · have hns := ha_nonsingle (h ▸ horb_p_sw)
      have hwa : w_a = d1 := by simp only [w_a, ← h, p_sw]; exact D.seifertNext_prev hd1
      have hpa_side : side D.sign p_a = !s := by
        rw [hwa, hd1_side, ← h, hprev] at hns
        rcases hns with h1 | h1
        · exact h1.symm
        · cases s <;> cases h1
      exact ⟨by simp [p_sw_raw, h, hp_a_in], by simp [p_sw_raw, h, hp_a_ne_v], by simp [p_sw_raw, h, hpa_side]⟩
    · exact ⟨by simp [p_sw_raw, h, hp_sw_in], by simp [p_sw_raw, h]; exact horb_ne_v p_sw hp_sw_in horb_p_sw h,
        by simp only [p_sw_raw, h, ↓reduceIte]; exact hprev⟩
  have hq_raw_spec : q_raw ∈ D.inDarts ∧ q_raw / 4 ≠ v ∧ side D.sign q_raw = s := by
    by_cases h : q = a_in
    · have hns := ha_nonsingle (h ▸ horb_q)
      have hpa : p_a = e_b := by simp only [p_a, ← h, q]; exact D.seifertPrev_next heb_in
      have hwa_side : side D.sign w_a = s := by
        rw [hpa, heb_side, ← h, hq] at hns
        rcases hns with h1 | h1
        · cases s <;> cases h1
        · exact h1.symm
      exact ⟨by simp [q_raw, h, hw_a_in], by simp [q_raw, h, hw_a_ne_v], by simp [q_raw, h, hwa_side]⟩
    · exact ⟨by simp [q_raw, h, hq_in], by simp [q_raw, h]; exact horb_ne_v q hq_in horb_q h,
        by simp only [q_raw, h, ↓reduceIte]; exact hq⟩
  -- Build the two shrunk runs in D_del via hrun_del
  have hrun1 : ∃ k1', Nat.repeat D_del.seifertNext k1' (skipDart v d1_raw) = skipDart v da_raw ∧
      ∀ i ≤ k1', side D_del.sign (Nat.repeat D_del.seifertNext i (skipDart v d1_raw)) = s := by
    -- Express da_raw as Nat.repeat D.seifertNext m d1_raw with all sides = s!
    by_cases hd1a : d1 = a_in
    · have hne : d1 ≠ d_a := hd1_raw_spec.2.2.2.2 hd1a
      have hda_ne : d_a ≠ a_in := fun h => hne (hd1a.trans h.symm)
      cases k1 with
      | zero => simp only [Nat.repeat] at hk1; exact (hne hk1).elim
      | succ k1' =>
        have hrep : Nat.repeat D.seifertNext k1' w_a = d_a := by
          rw [← hk1, repeat_succ_left]; show Nat.repeat D.seifertNext k1' (D.seifertNext a_in) = _; rw [← hd1a]
        have hall' : ∀ i ≤ k1', side D.sign (Nat.repeat D.seifertNext i w_a) = s := fun i hi => by
          have := hall1 (i + 1) (by omega)
          rwa [repeat_succ_left, show D.seifertNext d1 = w_a by show D.seifertNext d1 = D.seifertNext a_in; rw [hd1a]] at this
        simpa [d1_raw, da_raw, hd1a, hda_ne, hrep] using
          hrun_del s k1' w_a hw_a_in hw_a_ne_v hall' (by rw [hrep]; exact horb_ne_v d_a hda_in horb_da hda_ne)
            (by simpa [d1_raw, hd1a] using hd1_raw_spec.2.2.1)
    · by_cases hdaa : d_a = a_in
      · have hne : d_a ≠ d1 := hda_raw_spec.2.2.2.2 hdaa
        cases k1 with
        | zero => simp only [Nat.repeat] at hk1; exact (hne hk1.symm).elim
        | succ k1' =>
          have hrep : Nat.repeat D.seifertNext k1' d1 = p_a := by
            have := congrArg D.seifertPrev hk1
            have hprev_eq : D.seifertPrev (Nat.repeat D.seifertNext (k1' + 1) d1) = Nat.repeat D.seifertNext k1' d1 :=
              D.seifertPrev_next (repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 k1')
            rw [hprev_eq] at this
            rw [this, hdaa]
          have hall' : ∀ i ≤ k1', side D.sign (Nat.repeat D.seifertNext i d1) = s := fun i hi => hall1 i (by omega)
          simpa [d1_raw, da_raw, hd1a, hdaa, hrep] using
            hrun_del s k1' d1 hd1 (horb_ne_v d1 hd1 (sameOrbit_refl _ d1) hd1a) hall'
              (by rw [hrep]; exact hp_a_ne_v) (sameOrbit_refl _ d1)
      · simpa [d1_raw, da_raw, hd1a, hdaa, hk1] using
          hrun_del s k1 d1 hd1 (horb_ne_v d1 hd1 (sameOrbit_refl _ d1) hd1a) hall1
            (by rw [hk1]; exact horb_ne_v d_a hda_in horb_da hdaa) (sameOrbit_refl _ d1)
  have hrun2 : ∃ k2', Nat.repeat D_del.seifertNext k2' (skipDart v e1_raw) = skipDart v eb_raw ∧
      ∀ j ≤ k2', side D_del.sign (Nat.repeat D_del.seifertNext j (skipDart v e1_raw)) = !s := by
    by_cases he1a : e1 = a_in
    · have hne : e1 ≠ e_b := he1_raw_spec.2.2.2.2 he1a
      have heb_ne : e_b ≠ a_in := fun h => hne (he1a.trans h.symm)
      cases k2 with
      | zero => simp only [Nat.repeat] at hk2; exact (hne hk2).elim
      | succ k2' =>
        have hrep : Nat.repeat D.seifertNext k2' w_a = e_b := by
          rw [← hk2, repeat_succ_left]; show Nat.repeat D.seifertNext k2' (D.seifertNext a_in) = _; rw [← he1a]
        have hall' : ∀ j ≤ k2', side D.sign (Nat.repeat D.seifertNext j w_a) = !s := fun j hj => by
          have := hall2 (j + 1) (by omega)
          rwa [repeat_succ_left, show D.seifertNext e1 = w_a by show D.seifertNext e1 = D.seifertNext a_in; rw [he1a]] at this
        simpa [e1_raw, eb_raw, he1a, heb_ne, hrep] using
          hrun_del (!s) k2' w_a hw_a_in hw_a_ne_v hall' (by rw [hrep]; exact horb_ne_v e_b heb_in horb_eb heb_ne)
            (by simpa [e1_raw, he1a] using he1_raw_spec.2.2.1)
    · by_cases heba : e_b = a_in
      · have hne : e_b ≠ e1 := heb_raw_spec.2.2.2.2 heba
        cases k2 with
        | zero => simp only [Nat.repeat] at hk2; exact (hne hk2.symm).elim
        | succ k2' =>
          have hrep : Nat.repeat D.seifertNext k2' e1 = p_a := by
            have := congrArg D.seifertPrev hk2
            have hprev_eq : D.seifertPrev (Nat.repeat D.seifertNext (k2' + 1) e1) = Nat.repeat D.seifertNext k2' e1 :=
              D.seifertPrev_next (repeat_mem (fun u hu => D.seifertNext_mem hu) he1_in k2')
            rw [hprev_eq] at this
            rw [this, heba]
          have hall' : ∀ j ≤ k2', side D.sign (Nat.repeat D.seifertNext j e1) = !s := fun j hj => hall2 j (by omega)
          simpa [e1_raw, eb_raw, he1a, heba, hrep] using
            hrun_del (!s) k2' e1 he1_in (horb_ne_v e1 he1_in horb_e1 he1a) hall'
              (by rw [hrep]; exact hp_a_ne_v) horb_e1
      · simpa [e1_raw, eb_raw, he1a, heba, hk2] using
          hrun_del (!s) k2 e1 he1_in (horb_ne_v e1 he1_in horb_e1 he1a) hall2
            (by rw [hk2]; exact horb_ne_v e_b heb_in horb_eb heba) horb_e1
  -- Key seifertNext transitions between the boundary points in D_del:
  have hdel_prev_d1 : D_del.seifertPrev (skipDart v d1_raw) = skipDart v p_sw_raw := by
    have hsn_p : D_del.seifertNext (skipDart v p_sw_raw) = skipDart v d1_raw := by
      rw [hsn_del p_sw_raw hp_sw_raw_spec.1 hp_sw_raw_spec.2.1]
      by_cases h1 : p_sw = a_in
      · have hne : d1 ≠ a_in := fun h => hp_sw_ne_d1 (h1.trans h.symm)
        have hpa_ne : p_a ≠ p_a → False := fun h => h rfl
        simp only [p_sw_raw, d1_raw, h1, hne, ↓reduceIte]
        have hwa_d1 : w_a = d1 := by simp only [w_a, ← h1, p_sw]; exact D.seifertNext_prev hd1
        rw [hwa_d1]
      · by_cases h2 : d1 = a_in
        · have hp_eq : p_sw = p_a := by simp only [p_sw, p_a, h2]
          simp [p_sw_raw, d1_raw, h2, hp_eq]
        · have hp_ne : p_sw ≠ p_a := fun h => h2 (by
            have := congrArg D.seifertNext h
            rwa [D.seifertNext_prev hd1, D.seifertNext_prev ha_in] at this)
          simp only [p_sw_raw, d1_raw, h1, h2, hp_ne, ↓reduceIte]
          rw [D.seifertNext_prev hd1]
    have := congrArg D_del.seifertPrev hsn_p
    rw [D_del.seifertPrev_next (hin_skip _ hp_sw_raw_spec.1 hp_sw_raw_spec.2.1)] at this
    exact this.symm
  have hdel_next_da : D_del.seifertNext (skipDart v da_raw) = skipDart v e1_raw := by
    rw [hsn_del da_raw hda_raw_spec.1 hda_raw_spec.2.1]
    by_cases h1 : d_a = a_in
    · have hne : e1 ≠ a_in := fun h => hda_ne_e1 (h1.trans h.symm)
      have hwa_e1 : w_a = e1 := by simp only [w_a, ← h1, he1]
      simp [da_raw, e1_raw, h1, hne, hwa_e1]
    · by_cases h2 : e1 = a_in
      · have hda_eq : d_a = p_a := by simp only [p_a, ← h2, ← he1]; exact (D.seifertPrev_next hda_in).symm
        simp [da_raw, e1_raw, h2, hda_eq]
      · have hda_ne : d_a ≠ p_a := fun h => h2 (by
          have := congrArg D.seifertNext h; rwa [he1, D.seifertNext_prev ha_in] at this)
        simp [da_raw, e1_raw, h1, h2, hda_ne, he1]
  have hdel_next_eb : D_del.seifertNext (skipDart v eb_raw) = skipDart v q_raw := by
    rw [hsn_del eb_raw heb_raw_spec.1 heb_raw_spec.2.1]
    by_cases h1 : e_b = a_in
    · have hne : q ≠ a_in := fun h => heb_ne_q (h1.trans h.symm)
      have hwa_q : w_a = q := by simp only [w_a, ← h1, q]
      simp [eb_raw, q_raw, h1, hne, hwa_q]
    · by_cases h2 : q = a_in
      · have heb_eq : e_b = p_a := by simp only [p_a, ← h2, q]; exact (D.seifertPrev_next heb_in).symm
        simp [eb_raw, q_raw, h2, heb_eq]
      · have heb_ne : e_b ≠ p_a := fun h => h2 (by
          have := congrArg D.seifertNext h; rwa [D.seifertNext_prev ha_in] at this)
        simp [eb_raw, q_raw, h1, h2, heb_ne, q]
  -- 5. Assemble D_del.Fig11Swap (D'.deleteCurl v _ hc')!
  obtain ⟨k1', hk1', hall1'⟩ := hrun1
  obtain ⟨k2', hk2', hall2'⟩ := hrun2
  refine ⟨hc', ?_, ?_, skipDart v d1_raw, skipDart v da_raw, skipDart v e1_raw, skipDart v eb_raw,
    s, k1', k2', hin_skip _ hd1_raw_spec.1 hd1_raw_spec.2.1, ?_, ?_, hk1', hall1', hdel_next_da,
    hk2', hall2', ?_, ?_⟩
  · -- n equality
    show D'.n - 1 = D.n - 1; omega
  · -- sign equality
    intro u hu
    show D'.sign (unskipIdx v u) = D.sign (unskipIdx v u)
    exact hsign' _ (unskipIdx_lt hu)
  · -- 4 ≤ D_del.circleTrans (skipDart v d1_raw)
    have hct_eq := hpass_info.2 (skipDart v d1_raw) (hin_skip _ hd1_raw_spec.1 hd1_raw_spec.2.1)
    rw [unskipDart_skipDart hd1_raw_spec.2.1] at hct_eq
    have hct_d1 := D.circleTrans_eq_of_sameOrbit hd1 hd1_raw_spec.1 hd1_raw_spec.2.2.1
    change D_del.circleTrans (skipDart v d1_raw) = D.circleTrans d1_raw ∨ D.circleTrans d1_raw ≤ 3 at hct_eq
    change 4 ≤ D_del.circleTrans (skipDart v d1_raw)
    omega
  · -- side D_del.sign (D_del.seifertPrev (skipDart v d1_raw)) = !s
    rw [hdel_prev_d1, hside_del _ hp_sw_raw_spec.2.1]; exact hp_sw_raw_spec.2.2
  · -- side D_del.sign (D_del.seifertNext (skipDart v eb_raw)) = s
    rw [hdel_next_eb, hside_del _ hq_raw_spec.2.1]; exact hq_raw_spec.2.2
  · -- Mate equation!
    dsimp only
    intro d hd
    let y := unskipDart v d
    have hy_lt : y < 4 * D.n := unskipDart_lt hd
    have hy_ne_v : y / 4 ≠ v := unskipDart_div_ne v d
    have hdy : d = skipDart v y := (skipDart_unskipDart v d).symm
    -- Simplify the 6 swap darts of D_del to skipDart v of their raw counterparts!
    have hsm_skip : ∀ z, z / 4 ≠ v → smoothOut D_del.sign (skipDart v z) = skipDart v (smoothOut D.sign z) := fun z hzv => by
      have h := smoothOut_unskip D.sign v (skipDart v z)
      rw [unskipDart_skipDart hzv] at h
      have := congrArg (skipDart v) h; rwa [skipDart_unskipDart] at this
    rw [hdel_prev_d1, hdel_next_eb,
        hsm_skip p_sw_raw hp_sw_raw_spec.2.1,
        hsm_skip da_raw hda_raw_spec.2.1,
        hsm_skip eb_raw heb_raw_spec.2.1]
    have hraw_eq : delMateRaw D' v y =
        swapMate (delMateRaw D v) (smoothOut D.sign p_sw_raw) d1_raw
          (smoothOut D.sign da_raw) e1_raw (smoothOut D.sign eb_raw) q_raw y := by
      have ha_lt := (D.mem_inDarts_iff.mp ha_in).1
      have ha_out_lt := smoothOut_lt D.sign ha_lt
      have hdm' : delMateRaw D' v y =
          splice (swapMate D.mate p_out d1 a_out e1 b_out q)
            (swapMate D.mate p_out d1 a_out e1 b_out q a_in)
            (swapMate D.mate p_out d1 a_out e1 b_out q a_out_v) y := by
        unfold delMateRaw splice
        rw [hpass_eq, (hsign'_eq a_in ha_lt).2.1, hmate' a_in ha_lt, hmate' a_out_v ha_out_lt, hmate' y hy_lt]
      have hdm : delMateRaw D v = splice D.mate (D.mate a_in) w_a := by
        funext z; rfl
      have hmp_out : D.mate p_out = d1 := D.seifertNext_prev hd1
      have hmd1 : D.mate d1 = p_out := by
        have := congrArg D.mate hmp_out
        rw [D.mate_inv _ (smoothOut_lt D.sign (D.mem_inDarts_iff.mp hp_sw_in).1)] at this
        exact this.symm
      have hma_out : D.mate a_out = e1 := he1
      have hme1 : D.mate e1 = a_out := by
        have := congrArg D.mate hma_out
        rw [D.mate_inv _ (smoothOut_lt D.sign (D.mem_inDarts_iff.mp hda_in).1)] at this
        exact this.symm
      have hmb_out : D.mate b_out = q := rfl
      have hmq : D.mate q = b_out := by
        have := congrArg D.mate hmb_out
        rw [D.mate_inv _ (smoothOut_lt D.sign (D.mem_inDarts_iff.mp heb_in).1)] at this
        exact this.symm
      have hmu_eq : smoothOut D.sign p_a = D.mate a_in := by
        simp only [p_a, Diagram.seifertPrev]
        have hu_out : isOutBool D.sign (D.mate a_in) = true := by
          have := (D.mate_alt _ (D.mate_lt _ ha_lt)).1
          rw [D.mate_inv _ ha_lt] at this; exact this.mpr (D.mem_inDarts_iff.mp ha_in).2
        exact smoothOut_smoothIn D.sign hu_out
      have hao_p : a_out_v = p_out ↔ p_sw = a_in := ⟨fun h => (hso_inj _ ha_in _ hp_sw_in h).symm, fun h => by simp [a_out_v, p_out, h]⟩
      have hao_a : a_out_v = a_out ↔ d_a = a_in := ⟨fun h => (hso_inj _ ha_in _ hda_in h).symm, fun h => by simp [a_out_v, a_out, h]⟩
      have hao_b : a_out_v = b_out ↔ e_b = a_in := ⟨fun h => (hso_inj _ ha_in _ heb_in h).symm, fun h => by simp [a_out_v, b_out, h]⟩
      have hsm_p : smoothOut D.sign p_sw_raw = if a_out_v = p_out then D.mate a_in else p_out := by
        by_cases h : p_sw = a_in
        · simp [p_sw_raw, h, hao_p.mpr h, hmu_eq]
        · have h' : a_out_v ≠ p_out := fun heq => h (hao_p.mp heq)
          simp [p_sw_raw, h, h', p_out]
      have hsm_a : smoothOut D.sign da_raw = if a_out_v = a_out then D.mate a_in else a_out := by
        by_cases h : d_a = a_in
        · simp [da_raw, h, hao_a.mpr h, hmu_eq]
        · have h' : a_out_v ≠ a_out := fun heq => h (hao_a.mp heq)
          simp [da_raw, h, h', a_out]
      have hsm_b : smoothOut D.sign eb_raw = if a_out_v = b_out then D.mate a_in else b_out := by
        by_cases h : e_b = a_in
        · simp [eb_raw, h, hao_b.mpr h, hmu_eq]
        · have h' : a_out_v ≠ b_out := fun heq => h (hao_b.mp heq)
          simp [eb_raw, h, h', b_out]
      have hd1_r : d1_raw = if a_in = d1 then w_a else d1 := by
        by_cases h : d1 = a_in <;> simp [d1_raw, h, eq_comm]
      have he1_r : e1_raw = if a_in = e1 then w_a else e1 := by
        by_cases h : e1 = a_in <;> simp [e1_raw, h, eq_comm]
      have hq_r : q_raw = if a_in = q then w_a else q := by
        by_cases h : q = a_in
        · simp [q_raw, h]
        · simp [q_raw, h, Ne.symm h]
      rw [hdm', hdm, hsm_p, hsm_a, hsm_b, hd1_r, he1_r, hq_r]
      exact splice_swapMate
        (fun h => hp_sw_ne_da (hso_inj _ hp_sw_in _ hda_in h))
        (fun h => hp_sw_ne_eb (hso_inj _ hp_sw_in _ heb_in h))
        (fun h => hda_ne_eb (hso_inj _ hda_in _ heb_in h))
        hd1_ne_e1 hd1_ne_q hq_ne_e1.symm
        (hso_ne_in _ hp_sw_in _ hd1) (hso_ne_in _ hp_sw_in _ he1_in) (hso_ne_in _ hp_sw_in _ hq_in)
        (hso_ne_in _ hda_in _ hd1) (hso_ne_in _ hda_in _ he1_in) (hso_ne_in _ hda_in _ hq_in)
        (hso_ne_in _ heb_in _ hd1) (hso_ne_in _ heb_in _ he1_in) (hso_ne_in _ heb_in _ hq_in)
        (hso_ne_in _ hp_sw_in _ ha_in).symm (hso_ne_in _ hda_in _ ha_in).symm (hso_ne_in _ heb_in _ ha_in).symm
        (hso_ne_in _ ha_in _ hd1) (hso_ne_in _ ha_in _ he1_in) (hso_ne_in _ ha_in _ hq_in)
        (by rw [← hmu_eq]; exact hso_ne_in _ hp_a_in _ hd1)
        (by rw [← hmu_eq]; exact hso_ne_in _ hp_a_in _ he1_in)
        (by rw [← hmu_eq]; exact hso_ne_in _ hp_a_in _ hq_in)
        (hso_ne_in _ hp_sw_in _ hw_a_in).symm (hso_ne_in _ hda_in _ hw_a_in).symm (hso_ne_in _ heb_in _ hw_a_in).symm
        hmp_out hmd1 hma_out hme1 hmb_out hmq
        rfl (D.mate_inv _ ha_lt) rfl (D.mate_inv _ ha_out_lt)
        ⟨fun h => let h' := hao_p.mp h; ⟨fun e => hp_sw_ne_d1 (h'.trans e), fun e => hp_sw_ne_e1 (h'.trans e), fun e => hp_sw_ne_q (h'.trans e)⟩,
         fun h => let h' := hao_a.mp h; ⟨fun e => (hda_raw_spec.2.2.2.2 h') (h'.trans e), fun e => hda_ne_e1 (h'.trans e), fun e => hda_ne_q (h'.trans e)⟩,
         fun h => let h' := hao_b.mp h; ⟨fun e => heb_ne_d1 (h'.trans e), fun e => (heb_raw_spec.2.2.2.2 h') (h'.trans e), fun e => heb_ne_q (h'.trans e)⟩⟩
        (fun h => hy_ne_v (by rw [h]; exact ha_spec.2.1))
        (fun h => hy_ne_v (by rw [h, smoothOut_div]; exact ha_spec.2.1))
    -- Lift hraw_eq via skipDart v!
    have hbeq_skip : ∀ z, z / 4 ≠ v → (d == skipDart v z) = (y == z) := fun z hzv => by
      by_cases h : y = z
      · rw [h, beq_self_eq_true, hdy, h, beq_self_eq_true]
      · have hne : d ≠ skipDart v z := fun heq => h (by
          have := congrArg (unskipDart v) heq; rwa [unskipDart_skipDart hzv] at this)
        rw [beq_false_of_ne h, beq_false_of_ne hne]
    show skipDart v (delMateRaw D' v y) = _
    rw [hraw_eq]
    unfold swapMate
    rw [hbeq_skip _ (by rw [smoothOut_div]; exact hp_sw_raw_spec.2.1),
        hbeq_skip _ he1_raw_spec.2.1,
        hbeq_skip _ (by rw [smoothOut_div]; exact heb_raw_spec.2.1),
        hbeq_skip _ hd1_raw_spec.2.1,
        hbeq_skip _ (by rw [smoothOut_div]; exact hda_raw_spec.2.1),
        hbeq_skip _ hq_raw_spec.2.1]
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    rfl
