import HomWeightedGraphHardness

open HomTransfer HomHardness HomExplicitSAT HomRelCode
namespace HomGraphComposite

private theorem getVert_concat_le {V : Type} {G : SimpleGraph V}
    {a b c : V} (q : G.Walk a b) (h : G.Adj b c) (i : ℕ) (hi : i ≤ q.length) :
    (q.concat h).getVert i = q.getVert i := by
  induction q generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst i
    rfl
  | cons h' q ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih h i (by simpa using hi)

theorem degree_cast_one_iff (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (n : ZMod p) = 1 ↔ n % p = 1 := by
  calc
    (n : ZMod p) = 1 ↔ n % p = 1 % p := by simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' n 1 p
    _ ↔ n % p = 1 := by rw [Nat.mod_eq_of_lt hp.one_lt]

/- Covers every nonempty terminal-path witness, including the one-edge case;
interior degree-one constraints are converted literally from indexed vertices. -/
theorem classified_path_hard {h : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (p : ℕ) (hprime : p.Prime)
    (hH : H.IsAcyclic)
    (bad : ∀ s, List (Row simpleGraphSignature s h))
    (hbad : target bad = simpleGraphRelations H)
    {x y : Fin h} (r : H.Walk x y) (hr : r.IsPath) (hlen : 0 < r.length)
    (hx : H.degree x % p ≠ 1) (hy : H.degree y % p ≠ 1)
    (hmid : ∀ i, 0 < i → i < r.length → H.degree (r.getVert i) % p = 1) :
    PolyTuringLe (satProblem p) (pinnedProblem (σ := simpleGraphSignature) [()] bad p) := by
  have ha : (H.degree x : ZMod p) ≠ 1 := fun he => hx ((degree_cast_one_iff p hprime _).mp he)
  have hd : (H.degree y : ZMod p) ≠ 1 := fun he => hy ((degree_cast_one_iff p hprime _).mp he)
  cases r with
  | nil => simp at hlen
  | @cons x b y hL t =>
    cases t with
    | nil => exact weighted_edge_hard H p hprime hH bad hbad hL ha hd
    | @cons b c y h2 t =>
      obtain ⟨c',q,hR,he⟩ := SimpleGraph.Walk.exists_cons_eq_concat h2 t
      have heq : (t.cons h2).cons hL = ((q.cons hL).concat hR) := by
        rw [he]; rfl
      rw [heq] at hr hmid
      apply weighted_path_hard H p hprime hH bad hbad hL hR q hr _ ha hd
      intro z hz
      obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      apply (degree_cast_one_iff p hprime _).mpr
      have hil' : i+1 < ((q.cons hL).concat hR).length := by
        simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
        omega
      have hm := hmid (i+1) (by omega) hil'
      rw [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.getVert_cons_succ,
        getVert_concat_le q hR i hil, hi] at hm
      exact hm

end HomGraphComposite
