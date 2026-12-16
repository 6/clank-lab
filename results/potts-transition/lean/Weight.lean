import Flip

namespace Potts

private theorem splitProduct {α : Type} {a : α} {l : List α}
    {f g : α → Nat} (ha : a ∈ l) (hn : l.Nodup)
    (hagree : ∀ b ∈ l, b ≠ a → f b = g b) :
    ∃ k : Nat, (l.map f).prod = f a * k ∧ (l.map g).prod = g a * k := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hbnot, htail⟩ := List.nodup_cons.mp hn
    by_cases hb : b = a
    · subst b
      have hmap : l.map f = l.map g := by
        apply List.map_congr_left
        intro z hz
        exact hagree z (List.mem_cons_of_mem _ hz)
          (fun heq => hbnot (heq ▸ hz))
      exact ⟨(l.map g).prod,
        by simp only [List.map_cons, List.prod_cons, hmap],
        by simp only [List.map_cons, List.prod_cons]⟩
    · have hat : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hb)
      obtain ⟨k, hf, hg⟩ := ih hat htail
        (fun z hz hza => hagree z (List.mem_cons_of_mem _ hz) hza)
      have hhead : g b = f b := (hagree b List.mem_cons_self hb).symm
      refine ⟨f b * k, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, hf]
        ac_rfl
      · simp only [List.map_cons, List.prod_cons, hg, hhead]
        ac_rfl

theorem flipWeight {d q N : Nat} {x : V d} (hx : x ∈ cube d N) (i : Fin d)
    (hn : (cube d N).Nodup)
    (hw : ∀ z ∈ cube d N, wrap N z = z)
    (t : Odds) (f : State d q) (ho : (f x).2 i = true) :
    t.v * weight t N f ≤ t.u * weight t N (flipBond N x i f) := by
  let g := flipBond N x i f
  let bond (s : State d q) (z : V d) (j : Fin d) : Nat :=
    if (s z).2 j then
      if (s z).1 = (s (step z j 1)).1 then t.u else 0
    else t.v
  let site (s : State d q) (z : V d) : Nat :=
    ((List.finRange d).map (bond s z)).prod
  have hspin (z : V d) : (g z).1 = (f z).1 := rfl
  have hsite (z : V d) (hz : z ∈ cube d N) (hne : z ≠ x) :
      site f z = site g z := by
    have hstate : g z = f z := by
      simp [g, flipBond, hw z hz, hne]
    unfold site
    congr 1
    apply List.map_congr_left
    intro j _
    simp [bond, hstate, hspin]
  have hbits (j : Fin d) :
      (g x).2 j = if j = i then !(f x).2 j else (f x).2 j := by
    simp [g, flipBond, hw x hx, flipVec]
  have hbond (j : Fin d) (_ : j ∈ List.finRange d) (hne : j ≠ i) :
      bond f x j = bond g x j := by
    simp [bond, hbits, hne, hspin]
  have hclosed : bond g x i = t.v := by
    simp [bond, hbits, ho]
  have hbound : bond f x i ≤ t.u := by
    simp only [bond, ho, ite_true]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  obtain ⟨outer, houterf, houterg⟩ := splitProduct hx hn hsite
  obtain ⟨inner, hinnerf, hinnerg⟩ :=
    splitProduct (List.mem_finRange i) (List.nodup_finRange d) hbond
  change site f x = bond f x i * inner at hinnerf
  change site g x = bond g x i * inner at hinnerg
  change t.v * ((cube d N).map (site f)).prod ≤
    t.u * ((cube d N).map (site g)).prod
  rw [houterf, houterg, hinnerf, hinnerg, hclosed]
  calc
    t.v * ((bond f x i * inner) * outer) =
        (t.v * bond f x i) * (inner * outer) := by ac_rfl
    _ ≤ (t.v * t.u) * (inner * outer) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbound)
    _ = t.u * ((t.v * inner) * outer) := by ac_rfl

end Potts
