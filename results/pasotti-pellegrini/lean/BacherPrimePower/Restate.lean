import BacherPrimePower.ReflectionSwitch
import BacherPrimePower.Semiprime
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum.Prime

/-!
# Independent `Sym2 (Fin v)` (`K_v`) Restatement of Main Theorems

Restates our main theorems directly in terms of unordered edges `Sym2 (Fin v)` of the complete
graph `K_v` and `Multiset ℕ` edge-length lists, with no `ZMod` or `Fin n → ℕ` encoding in the
statements.

-/

namespace BacherPrimePower.Restate

open BacherPrimePower

/-- `|x - y|` on naturals, independent of `if`. -/
def absd (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- Pasotti–Pellegrini cyclic edge length `min(|x - y|, v - |x - y|)` on `K_v` (`Fin v`). -/
def len (v : ℕ) : Sym2 (Fin v) → ℕ :=
  Sym2.lift ⟨fun x y => min (absd x y) (v - absd x y), fun x y => by simp only [absd, Nat.add_comm]⟩

/-- Near `1`-factor of `K_v` (`v = 2 * n + 1`): `n` pairwise vertex-disjoint non-diagonal edges. -/
def IsNearOneFactor (v n : ℕ) (F : Finset (Sym2 (Fin v))) : Prop :=
  F.card = n ∧ (∀ e ∈ F, ¬ e.IsDiag) ∧ ∀ e ∈ F, ∀ f ∈ F, ∀ x, x ∈ e → x ∈ f → e = f

/-- `K_v` admits a near `1`-factor realizing cyclic edge-length multiset `L`. -/
def Realizes (v n : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ F, IsNearOneFactor v n F ∧ F.val.map (len v) = L

theorem bridge {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (pairs : Fin n → Fin (2 * n) × Fin (2 * n))
    (hinj : Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s))
    (h : ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (v - diff) = L j) :
    Realizes v n (Finset.univ.val.map L) := by
  subst hv
  let e : Fin n → Sym2 (Fin (2 * n + 1)) := fun j => s((pairs j).1.succ, (pairs j).2.succ)
  have key : ∀ i j x, x ∈ e i → x ∈ e j → i = j := by
    intro i j x hi hj
    simp only [e, Sym2.mem_iff] at hi hj
    have c : ∀ s t : Fin n ⊕ Fin n, Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s =
      Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) t → s = t := fun s t h => hinj h
    rcases hi with rfl | rfl <;> rcases hj with h | h <;> have h := Fin.succ_injective _ h
    · simpa using c (.inl i) (.inl j) h
    · simpa using c (.inl i) (.inr j) h
    · simpa using c (.inr i) (.inl j) h
    · simpa using c (.inr i) (.inr j) h
  have einj : Function.Injective e := fun i j hij =>
    key i j (pairs i).1.succ (by simp [e]) (by rw [← hij]; simp [e])
  refine ⟨Finset.univ.map ⟨e, einj⟩, ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hf
    intro hd
    have h2 : (pairs j).1 = (pairs j).2 := Fin.succ_injective _ (by simpa [e] using hd)
    have := @hinj (.inl j) (.inr j) h2
    simp at this
  · intro f hf g hg x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hg
    have := key i j x hx hy
    rw [this]
  · rw [Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    have hj := h j
    dsimp only at hj
    change min (absd (pairs j).1.succ.1 (pairs j).2.succ.1)
      (2 * n + 1 - absd (pairs j).1.succ.1 (pairs j).2.succ.1) = L j
    rw [← hj]
    have : absd (pairs j).1.succ.1 (pairs j).2.succ.1 =
      if (pairs j).1.succ.1 ≤ (pairs j).2.succ.1 then (pairs j).2.succ.1 - (pairs j).1.succ.1
      else (pairs j).1.succ.1 - (pairs j).2.succ.1 := by unfold absd; split_ifs <;> omega
    rw [this]

theorem exists_fn {n : ℕ} (L : Multiset ℕ) (h : L.card = n) :
    ∃ f : Fin n → ℕ, Finset.univ.val.map f = L := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = L := ⟨_, L.coe_toList⟩
  have h : l.length = n := by simpa using h
  subst h
  refine ⟨l.get, ?_⟩
  have h2 : (Finset.univ : Finset (Fin l.length)).val = (List.finRange l.length : Multiset _) := rfl
  rw [h2, Multiset.map_coe, List.map_get_finRange]

/-- Divisor admissibility condition: `#{x ∈ L : d ∣ x} ≤ (v - d) / 2`, stated without division. -/
def Adm (v : ℕ) (L : Multiset ℕ) : Prop := ∀ d, d ∣ v → 2 * (L.filter (d ∣ ·)).card + d ≤ v

theorem adm_fn {v n : ℕ} (f : Fin n → ℕ) (h : Adm v (Finset.univ.val.map f)) (d : ℕ) (hd : d ∣ v) :
    (Finset.univ.filter fun j : Fin n => d ∣ f j).card ≤ (v - d) / 2 := by
  have h1 := h d hd
  rw [Multiset.filter_map, Multiset.card_map] at h1
  have h2 : (Finset.univ.filter fun j : Fin n => d ∣ f j).card =
    (Multiset.filter ((d ∣ ·) ∘ f) Finset.univ.val).card := rfl
  omega

/-- **Theorem SP (`K_{p * q}` restatement):** Full Pasotti–Pellegrini conjecture (sufficiency)
for every odd semiprime `v = p * q` (`p, q` odd primes, equal or distinct), including all
mixed-gcd multisets. -/
theorem PP_semiprime {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hv : p * q = 2 * n + 1)
    (L : Multiset ℕ) (hc : L.card = n) (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) (ha : Adm (p * q) L) :
    Realizes (p * q) n L := by
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨pairs, hi, hdist⟩ :=
    pasotti_pellegrini_semiprime hp hq hv f (fun j => hr _ (by simp)) (adm_fn f ha)
  exact bridge hv f pairs hi hdist

/-- **Theorem B+ (`K_v` restatement):** Sufficiency for divisibility chains of gcds. -/
theorem PP_chain {v n : ℕ} (hv : v = 2 * n + 1) (L : Multiset ℕ) (hc : L.card = n)
    (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) (ha : Adm v L)
    (hch : ∀ a ∈ L, ∀ b ∈ L, a.gcd v ∣ b.gcd v ∨ b.gcd v ∣ a.gcd v) : Realizes v n L := by
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨p, hi, hp⟩ := pasotti_pellegrini_divisibility_chain hv f (fun j => hr _ (by simp))
    (adm_fn f ha) (fun i j => hch _ (by simp) _ (by simp))
  exact bridge hv f p hi hp

/-- **Theorem C (`K_v` restatement):** Sufficiency for a single non-unit gcd `g ∣ v`. -/
theorem PP_single {v n g : ℕ} (hv : v = 2 * n + 1) (L : Multiset ℕ) (hc : L.card = n)
    (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) (ha : Adm v L)
    (hg : ∀ a ∈ L, a.gcd v = 1 ∨ a.gcd v = g) : Realizes v n L := by
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨p, hi, hp⟩ := pasotti_pellegrini_single_divisor hv f (fun j => hr _ (by simp))
    (adm_fn f ha) (fun i => hg _ (by simp))
  exact bridge hv f p hi hp

/-- **Theorem B (`K_{p^r}` restatement):** Full Pasotti–Pellegrini conjecture (sufficiency)
for every odd prime power `v = p ^ r`. -/
theorem PP_prime_power {p r n : ℕ} (hp : p.Prime) (hv : p ^ r = 2 * n + 1) (L : Multiset ℕ)
    (hc : L.card = n) (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) (ha : Adm (p ^ r) L) : Realizes (p ^ r) n L := by
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨q, hi, hq⟩ := pasotti_pellegrini_prime_power hp hv f (fun j => hr _ (by simp)) (adm_fn f ha)
  exact bridge hv f q hi hq

/-- **Theorem A (`K_v` restatement):** Bacher's Conjecture (unit subcase) for all odd `v`. -/
theorem Bacher {v n : ℕ} (hv : v = 2 * n + 1) (L : Multiset ℕ) (hc : L.card = n)
    (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) (hu : ∀ d ∈ L, IsUnit (d : ZMod v)) : Realizes v n L := by
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨q, hi, hq⟩ := pasotti_pellegrini_units_all_odd hv f (fun j => hr _ (by simp))
    (fun j => (ZMod.isUnit_iff_coprime _ _).mp (hu _ (by simp)))
  exact bridge hv f q hi hq

/-- **Karasev–Petrov Conjecture 1 form:** residues `d_j ∈ (ZMod v)ˣ`, `x_j - y_j = ± d_j`,
partitioning `ZMod v \ {0}`. -/
theorem KP {v n : ℕ} (hv : v = 2 * n + 1) (d : Fin n → (ZMod v)ˣ) :
    ∃ x y : Fin n → ZMod v, Function.Injective (Sum.elim x y) ∧ (∀ s, Sum.elim x y s ≠ 0) ∧
      ∀ j, x j - y j = d j ∨ y j - x j = d j := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨p, hi, hp⟩ := bacher_all_odd hv (fun j => (d j : ZMod v).val)
    (fun j => ZMod.val_coe_unit_coprime (d j))
  have cinj : ∀ a b : Fin (2 * n), ((a.succ : ℕ) : ZMod v) = ((b.succ : ℕ) : ZMod v) → a = b := by
    intro a b h
    have h := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.succ_injective _ (Fin.ext h)
  have cne : ∀ a : Fin (2 * n), ((a.succ : ℕ) : ZMod v) ≠ 0 := by
    intro a h
    have h := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h
    simp at h
  refine ⟨fun j => ((p j).1.succ : ℕ), fun j => ((p j).2.succ : ℕ), ?_, ?_, ?_⟩
  · intro s t h
    apply hi
    rcases s with s | s <;> rcases t with t | t <;> exact cinj _ _ h
  · rintro (s | s) <;> exact cne _
  · intro j
    have := hp j
    simp only [ZMod.natCast_zmod_val] at this
    rcases this with h | h
    · right; dsimp only; rw [h]; ring
    · left; dsimp only; rw [h]; ring

-- Boundary and non-vacuity checks (including mixed-gcd `v = 15 = 3 * 5`!)
example : Realizes 1 0 0 := Bacher rfl 0 rfl (by simp) (by simp)

example : Realizes 9 4 {1, 3, 3, 3} :=
  PP_prime_power (p := 3) (r := 2) (by norm_num) (by norm_num) _ (by decide) (by decide)
    (by
      intro d hd
      have : d ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨by simpa using hd, by norm_num⟩
      have h2 : d = 1 ∨ d = 3 ∨ d = 9 := by
        have h3 : Nat.divisors 9 = {1, 3, 9} := by decide
        rw [h3] at this; simpa using this
      rcases h2 with rfl | rfl | rfl <;> decide)

example : ¬ Adm 9 {3, 3, 3, 3} := fun h => absurd (h 3 (by norm_num)) (by decide)

/-- Non-vacuity check on a genuine mixed-gcd semiprime instance (`v = 15 = 3 * 5`,
`L = {3, 3, 3, 5, 5, 5, 5}`, NOT covered by `PP_chain`!). -/
example : Realizes 15 7 {3, 3, 3, 5, 5, 5, 5} :=
  PP_semiprime (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) _ (by decide) (by decide)
    (by
      intro d hd
      have : d ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨by simpa using hd, by norm_num⟩
      have h2 : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by
        have h3 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
        rw [h3] at this; simpa using this
      rcases h2 with rfl | rfl | rfl | rfl <;> decide)

end BacherPrimePower.Restate
