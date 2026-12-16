import Std

namespace Potts
namespace Network

variable {α : Type}

private theorem prod_pos_and_dvd (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) :
    0 < ds.prod ∧ ∀ d ∈ ds, d ∣ ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hpos, hdiv⟩ := ih (fun a ha => h a (List.mem_cons_of_mem d ha))
    rw [List.prod_cons]
    refine ⟨Nat.mul_pos (h d (by simp)) hpos, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with heq | ha
    · subst a
      exact Nat.dvd_mul_right d ds.prod
    · exact Nat.dvd_trans (hdiv a ha) (Nat.dvd_mul_left ds.prod d)

private theorem scale_eq_intCast (q : Rat) {H : Nat} (h : q.den ∣ H) :
    ∃ z : Int, (H : Rat) * q = (z : Rat) := by
  obtain ⟨k, rfl⟩ := h
  have hden : (q.den : Rat) ≠ 0 :=
    fun hzero => q.den_nz (Rat.natCast_eq_zero_iff.mp hzero)
  have hcancel : q * (q.den : Rat) = (q.num : Rat) := by
    have hq : q = (q.num : Rat) / (q.den : Rat) :=
      (Rat.mkRat_self q).symm.trans (Rat.mkRat_eq_div q.num q.den)
    calc
      q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) :=
        congrArg (fun r : Rat => r * (q.den : Rat)) hq
      _ = _ := Rat.div_mul_cancel hden
  refine ⟨(k : Int) * q.num, ?_⟩
  rw [Rat.natCast_mul, Rat.mul_comm (q.den : Rat), Rat.mul_assoc,
    Rat.mul_comm (q.den : Rat) q, hcancel, Rat.intCast_mul, Rat.intCast_natCast]

theorem clear (xs : List α) (p : α → Rat) :
    ∃ H m : Nat, 0 < H ∧ ∃ f : α → Fin (m+1), ∀ x ∈ xs, ∀ y ∈ xs,
      ((f y).val : Rat) - ((f x).val : Rat) = H * (p y - p x) := by
  let ds := xs.map fun x => (p x).den
  let H := ds.prod
  obtain ⟨hH, hdiv⟩ := prod_pos_and_dvd ds (by
    intro d hd
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    exact (p x).den_pos)
  let z (x : α) : Int := ((H : Rat) * p x).floor
  have hz (x : α) (hx : x ∈ xs) : (z x : Rat) = (H : Rat) * p x := by
    have hd : (p x).den ∣ H := hdiv _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨i, hi⟩ := scale_eq_intCast (p x) hd
    simp only [z, hi, Rat.floor_intCast]
  let scaled := xs.map z
  let lo := scaled.min?.getD 0
  have hlo (x : α) (hx : x ∈ xs) : lo ≤ z x := by
    have hmem : z x ∈ scaled := List.mem_map.mpr ⟨x, hx, rfl⟩
    cases hmin : scaled.min? with
    | none =>
      rw [List.min?_eq_none_iff.mp hmin] at hmem
      simp at hmem
    | some l =>
      simpa [lo, hmin] using (List.min?_eq_some_iff.mp hmin).2 (z x) hmem
  let n (x : α) : Nat := (z x - lo).toNat
  have hn (x : α) (hx : x ∈ xs) :
      (n x : Rat) = (H : Rat) * p x - (lo : Rat) := by
    have hcast : (n x : Int) = z x - lo :=
      Int.toNat_of_nonneg (Int.sub_nonneg.mpr (hlo x hx))
    rw [← Rat.intCast_natCast, hcast, Rat.intCast_sub, hz x hx]
  let shifted := xs.map n
  let m := shifted.max?.getD 0
  have hmax (x : α) (hx : x ∈ xs) : n x ≤ m := by
    have hmem : n x ∈ shifted := List.mem_map.mpr ⟨x, hx, rfl⟩
    cases hmaximum : shifted.max? with
    | none =>
      rw [List.max?_eq_none_iff.mp hmaximum] at hmem
      simp at hmem
    | some b =>
      simpa [m, hmaximum] using (List.max?_eq_some_iff.mp hmaximum).2 (n x) hmem
  let f (x : α) : Fin (m + 1) :=
    if h : n x ≤ m then ⟨n x, Nat.lt_succ_of_le h⟩ else 0
  have hf (x : α) (hx : x ∈ xs) : (f x).val = n x := by
    simp [f, hmax x hx]
  refine ⟨H, m, hH, f, ?_⟩
  intro x hx y hy
  rw [hf x hx, hf y hy, hn x hx, hn y hy]
  grind

end Network
end Potts
