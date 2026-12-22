import Hierarchy

/-! Positive passes at one lattice site. A pass is identified by level
and colour. One axis accounts for each high-level charge. On re-entry
the two passes of the current level have their own allowance. -/

namespace Sandpile.Charges
open Sandpile.Delay Sandpile.Hierarchy Classical

abbrev Pass := Nat × Bool

theorem incompatible (x Q R : Int) (hq : 0 < Q / 2) (hd : Q ∣ R)
    (half : Q ∣ R / 2) (a : x % Q = Q / 2) (b : x % R = R / 2) : False := by
  have h := Int.emod_emod_of_dvd x hd
  rw [b, a, Int.emod_eq_zero_of_dvd half] at h
  omega

variable {I V : Type}

private theorem erase_one (L : List I) (P : I → Prop) (i : I) (hi : i ∈ L) (h : P i) :
    total (bit (fun a => P a ∧ a ≠ i)) L + 1 ≤ total (bit P) L := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases eq : x = i
    · subst x
      have le := total_mono L (f := bit (fun a => P a ∧ a ≠ i)) (g := bit P)
        (fun y _ => bit_mono _ _ _ (fun hy => hy.1))
      simp only [total, List.map_cons, List.sum_cons] at le ⊢
      simp [bit,h] at le ⊢
      omega
    · specialize ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))
      have le := bit_mono (fun a => P a ∧ a ≠ i) P x (fun hy => hy.1)
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem zero_le (L : List I) (P : I → Prop) : 0 ≤ total (bit P) L := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    have h : 0 ≤ bit P x := by unfold bit; split <;> omega
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- `extra` allows neither colour at the top and both on re-entry.
The assignment of each pass to a residue class is in `Q`. -/
theorem cost (L : List I) (coord : I → Int) (Q : Pass → Int)
    (pos : ∀ a, 0 < Q a / 2)
    (chain : ∀ a b, a ≠ b → (Q a ∣ Q b ∧ Q a ∣ Q b / 2) ∨
      (Q b ∣ Q a ∧ Q b ∣ Q a / 2))
    (axis : Pass → I) (j : Nat) (bills : List Pass)
    (nd : bills.Nodup) (whereAt : ∀ a ∈ bills, axis a ∈ L ∧
      coord (axis a) % Q a = Q a / 2)
    (P : I → Prop) (extra : Bool → Prop)
    (pay : ∀ a ∈ bills, P (axis a) ∨ (a.1 = j ∧ extra a.2)) :
    (bills.length : Int) ≤ total (bit P) L + total (bit extra) [false,true] := by
  induction bills generalizing P extra with
  | nil =>
    have := zero_le L P
    have := zero_le [false,true] extra
    simp only [List.length_nil]
    omega
  | cons a bills ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have mt : ∀ b ∈ bills, b ∈ a :: bills := fun b hb => List.mem_cons_of_mem _ hb
    specialize ih ht (fun b hb => whereAt b (mt b hb))
    obtain ⟨hi,hq⟩ := whereAt a (by simp)
    simp only [List.length_cons]
    rcases pay a (by simp) with hp | ⟨hj,he⟩
    · have sub := erase_one L P _ hi hp
      specialize ih (fun i => P i ∧ i ≠ axis a) extra (by
        intro b hb
        apply Or.imp _ id (pay b (mt b hb))
        intro p
        refine ⟨p, ?_⟩
        intro eq
        have hbq := (whereAt b (mt b hb)).2
        rw [eq] at hbq
        rcases chain a b (fun h => hn (h ▸ hb)) with h|h
        · exact incompatible _ _ _ (pos a) h.1 h.2 hq hbq
        · exact incompatible _ _ _ (pos b) h.1 h.2 hbq hq)
      omega
    · have mem : a.2 ∈ [false,true] := by cases a.2 <;> simp
      have sub := erase_one _ extra _ mem he
      specialize ih P (fun c => extra c ∧ c ≠ a.2) (by
        intro b hb
        apply Or.imp id _ (pay b (mt b hb))
        intro h
        refine ⟨h.1,h.2,fun eq => hn ?_⟩
        have eqab : b = a := Prod.ext (h.1.trans hj.symm) eq
        rwa [← eqab])
      omega

theorem retained_bound (G : Grid V I) (η : V → Int) (r j : Nat) (x : V)
    (coord : I → Int) (Q : Pass → Int)
    (pos : ∀ a, 0 < Q a / 2)
    (chain : ∀ a b, a ≠ b → (Q a ∣ Q b ∧ Q a ∣ Q b / 2) ∨
      (Q b ∣ Q a ∧ Q b ∣ Q a / 2))
    (axis : Pass → I) (bills : List Pass) (nd : bills.Nodup)
    (whereAt : ∀ a ∈ bills, axis a ∈ G.axes ∧ coord (axis a) % Q a = Q a / 2)
    (level : ∀ a ∈ bills, j ≤ a.1)
    (incident : ∀ a ∈ bills, ∀ p, p ≤ a.1 → G.incident 0 p x (axis a))
    (base : (nb G x).length ≤ η x + (r : Int) + bills.length) :
    lower G η r j 0 x ∧ lower G η r (j+1) 2 x := by
  have f := cost G.axes coord Q pos chain axis j bills nd whereAt
  have top := f (G.incident 0 j x) (fun _ => False)
    (fun a ha => .inl (incident a ha _ (level a ha)))
  have ret := f (G.incident 0 (j+1) x) (fun _ => True) (by
    intro a ha
    by_cases e : a.1 = j
    · exact .inr ⟨e,trivial⟩
    · have := level a ha
      exact .inl (incident a ha _ (by omega)))
  have e0 : total (bit (fun _ : Bool => False)) [false,true] = 0 := by simp [total,bit]
  have e2 : total (bit (fun _ : Bool => True)) [false,true] = 2 := by simp [total, bit]
  rw [e0] at top
  rw [e2] at ret
  unfold lower
  omega

#print axioms retained_bound
end Sandpile.Charges
