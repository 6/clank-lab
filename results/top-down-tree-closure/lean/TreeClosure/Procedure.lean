import TreeClosure.Reduction
import TreeClosure.Search
import TreeClosure.CriterionProof
/-! The decision procedure `decideClosure` and its correctness. The statement is in `Automata.lean`. -/
namespace DTD
open OneLayer (Definable)

variable {s n : Nat} {rk : Fin s → Nat} (step : (f : Fin s) → (Fin (rk f) → Fin n) → Fin n) (fin : Fin n → Bool)

/-! ### States that are values of trees -/

/-- All vectors of length `k`. -/
def vecs (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [fun i => i.elim0]
  | k+1 => (vecs n k).flatMap fun g => (List.finRange n).map fun x => Fin.cases (motive := fun _ => Fin n) x g

theorem mem_vecs : ∀ (k : Nat) (g : Fin k → Fin n), g ∈ vecs n k
  | 0, _ => List.mem_singleton.2 (funext fun i => i.elim0)
  | k+1, g => List.mem_flatMap.2 ⟨fun i => g i.succ, mem_vecs k _, List.mem_map.2 ⟨g 0, List.mem_finRange _, by
      funext i; exact Fin.cases rfl (fun _ => rfl) i⟩⟩

/-- The vectors with all entries in `G`. -/
def vecsIn (G : Sub n) (k : Nat) : List (Fin k → Fin n) := (vecs n k).filter fun g => (List.finRange k).all fun i => G[g i]

theorem mem_vecsIn (G : Sub n) (k : Nat) (g : Fin k → Fin n) : g ∈ vecsIn G k ↔ ∀ i, G[g i] = true := by
  simp [vecsIn, mem_vecs]

/-- One round: add the values of all symbols on `G`. -/
def grow (G : Sub n) : Sub n :=
  let vals := (List.finRange s).flatMap fun f => (vecsIn G (rk f)).map (step f)
  Vector.ofFn fun x => G[x] || vals.contains x

theorem grow_iff (G : Sub n) (x : Fin n) :
    (grow step G)[x] = true ↔ G[x] = true ∨ ∃ f g, (∀ i, G[g i] = true) ∧ step f g = x := by
  simp only [grow, Fin.getElem_fin, Vector.getElem_ofFn, Bool.or_eq_true, List.contains_iff_mem, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map]
  exact or_congr Iff.rfl (exists_congr fun f => exists_congr fun g => and_congr_left fun _ => mem_vecsIn G _ g)

def reachSets : List (Sub n) :=
  search (fun a b => decide (a = b)) (fun G => [grow step G]) (n + 1) [] [Vector.ofFn fun _ => false]

/-- The set of states that are values of trees. -/
def reachable : Sub n :=
  let l := reachSets step
  Vector.ofFn fun x => l.any fun G => G[x]

theorem reachable_iff (x : Fin n) : (reachable step)[x] = true ↔ ∃ t : Tree rk, runT step t = x := by
  obtain ⟨h1, h2, h3⟩ := search_spec (fun a b : Sub n => decide (a = b)) (fun G => [grow step G]) (n + 1) id
    (bdd_sub n) (Nat.pow_lt_pow_right (by omega) (by omega)) (by simp) [Vector.ofFn fun _ => false]
  simp only [id_eq] at h1 h2
  have e : (reachable step)[x] = true ↔ ∃ G, G ∈ reachSets step ∧ G[x] = true := by simp [reachable]
  rw [e]
  constructor
  · rintro ⟨G, hG, hx⟩
    refine h3 (fun G => ∀ x : Fin n, G[x] = true → ∃ t : Tree rk, runT step t = x) ?_ ?_ G hG x hx
    · intro G hG x hx; cases List.mem_singleton.1 hG; simp at hx
    · intro G k G' hG' x hx
      cases List.mem_singleton.1 hG'
      rcases (grow_iff step G x).1 hx with hx | ⟨f, g, hg, rfl⟩
      · exact k x hx
      · have := fun i => k _ (hg i)
        exact ⟨.node f fun i => Classical.choose (this i), by
          simp only [runT]; congr 1; funext i; exact Classical.choose_spec (this i)⟩
  · let it : Nat → Sub n := fun k => Nat.repeat (grow step) k (Vector.ofFn fun _ => false)
    have mem : ∀ k, it k ∈ reachSets step := by
      intro k
      induction k with
      | zero => obtain ⟨y, hy, e⟩ := h1 _ (List.mem_singleton.2 rfl); subst e; exact hy
      | succ k ih => obtain ⟨y, hy, e⟩ := h2 _ ih _ (List.mem_singleton.2 rfl); subst e; exact hy
    have mono : ∀ k j (x : Fin n), (it k)[x] = true → (it (k + j))[x] = true := by
      intro k j x h
      induction j with
      | zero => exact h
      | succ j ih => exact (grow_iff step _ x).2 (.inl ih)
    have all : ∀ t : Tree rk, ∃ k, (it k)[runT step t] = true := by
      intro t
      induction t with
      | node f c ih =>
        have common : ∀ m, m ≤ rk f → ∃ k, ∀ i : Fin (rk f), i.val < m → (it k)[runT step (c i)] = true := by
          intro m
          induction m with
          | zero => intro _; exact ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
          | succ m im =>
            intro hm
            obtain ⟨k, hk⟩ := im (by omega)
            obtain ⟨k', hk'⟩ := ih ⟨m, hm⟩
            refine ⟨k + k', fun i hi => ?_⟩
            by_cases q : i.val < m
            · exact mono _ _ _ (hk i q)
            · have : i = ⟨m, hm⟩ := Fin.ext (by simp; omega)
              subst this
              rw [Nat.add_comm]; exact mono _ _ _ hk'
        obtain ⟨k, hk⟩ := common (rk f) (Nat.le_refl _)
        exact ⟨k + 1, (grow_iff step _ _).2 (.inr ⟨f, _, fun i => hk i i.isLt, rfl⟩)⟩
    rintro ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := all t
    exact ⟨_, mem k, hk⟩

/-! ### Equivalent states and representatives -/

/-- `x` and `y` put into the same one-symbol contexts, with side values in `G`. -/
def contexts (G : Sub n) (q : Fin n × Fin n) : List (Fin n × Fin n) :=
  (List.finRange s).flatMap fun f => (vecsIn G (rk f)).flatMap fun g => (List.finRange (rk f)).map fun i =>
    (step f (upd g i q.1), step f (upd g i q.2))

def equiv (G : Sub n) (x y : Fin n) : Bool :=
  (search (fun a b => decide (a = b)) (contexts step G) (n * n) [] [(x, y)]).all fun q => fin q.1 == fin q.2

theorem bdd_pairs (n : Nat) : Bdd (Fin n × Fin n) (n * n) :=
  ⟨(List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y),
    by simpa using length_flatMap_le n (fun x => (List.finRange n).map fun y => (x, y)) (by simp) (List.finRange n),
    fun (x, y) => by simp⟩

theorem equiv_iff (x y : Fin n) : equiv step fin (reachable step) x y = true ↔ Eqv step fin x y := by
  obtain ⟨h1, h2, h3⟩ := search_spec (fun a b : Fin n × Fin n => decide (a = b)) (contexts step (reachable step)) (n * n)
    id (bdd_pairs n) Nat.lt_two_pow_self (by simp) [(x, y)]
  simp only [id_eq] at h1 h2
  simp only [equiv, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h x' y' k
    refine h (x', y') ?_
    induction k with
    | refl => obtain ⟨z, hz, e⟩ := h1 _ (List.mem_singleton.2 rfl); exact e ▸ hz
    | step f i c _ ih =>
      obtain ⟨z, hz, e⟩ := h2 _ ih (_, _) (List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_flatMap.2
        ⟨fun j => runT step (c j), (mem_vecsIn _ _ _).2 fun j => (reachable_iff step _).2 ⟨c j, rfl⟩,
          List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩⟩)
      exact e ▸ hz
  · intro h q hq
    refine h _ _ (h3 (fun q => PReach step x y q.1 q.2) ?_ ?_ q hq)
    · intro q hq; cases List.mem_singleton.1 hq; exact .refl
    · intro q k q' hq'
      simp only [contexts, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, mem_vecsIn, reachable_iff] at hq'
      obtain ⟨f, g, hg, i, rfl⟩ := hq'
      have : g = fun j => runT step (Classical.choose (hg j)) := funext fun j => (Classical.choose_spec (hg j)).symm
      rw [this]
      exact .step f i _ k

/-- The first state in `G` equivalent to `x`. -/
def look (G : Sub n) (x : Fin n) : Option (Fin n) := (List.finRange n).find? fun y => G[y] && equiv step fin G x y

/-- Representatives; states equivalent to no value of a tree go to the class of `d`. -/
def repr (G : Sub n) (d x : Fin n) : Fin n := ((look step fin G x).or (look step fin G d)).getD d

theorem repr_spec (d : Fin n) (hd : (reachable step)[d] = true) : Repr step fin (repr step fin (reachable step) d) := by
  have some_of : ∀ x y, look step fin (reachable step) x = some y → (reachable step)[y] = true ∧ Eqv step fin x y := by
    intro x y h
    have := List.find?_some h
    simpa only [Bool.and_eq_true, equiv_iff] using this
  have look_eq : ∀ x y, Eqv step fin x y → look step fin (reachable step) x = look step fin (reachable step) y := by
    intro x y h
    unfold look
    congr 1; funext z
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, equiv_iff]
    exact and_congr_right fun _ => ⟨(h.symm step fin).trans step fin, h.trans step fin⟩
  have found : ∀ x, (reachable step)[x] = true → ∃ y, look step fin (reachable step) x = some y := by
    intro x hx
    cases h : look step fin (reachable step) x with
    | some y => exact ⟨y, rfl⟩
    | none =>
      have := List.find?_eq_none.1 h x (List.mem_finRange x)
      simp only [Bool.and_eq_true, equiv_iff] at this
      exact (this ⟨hx, Eqv.rfl' step fin⟩).elim
  have val : ∀ x y, look step fin (reachable step) x = some y → repr step fin (reachable step) d x = y := by
    intro x y h; simp [repr, h]
  have tr : ∀ t : Tree rk, ∃ y, repr step fin (reachable step) d (runT step t) = y ∧ (reachable step)[y] = true ∧
      Eqv step fin (runT step t) y := by
    intro t
    obtain ⟨y, hy⟩ := found _ ((reachable_iff step _).2 ⟨t, rfl⟩)
    exact ⟨y, val _ _ hy, some_of _ _ hy⟩
  refine ⟨fun x => ?_, fun t => ?_, fun t => ?_, fun t t' h => ?_⟩
  · cases h : look step fin (reachable step) x with
    | some y =>
      obtain ⟨hy, k⟩ := some_of _ _ h
      obtain ⟨t, rfl⟩ := (reachable_iff step y).1 hy
      exact ⟨t, by unfold repr; rw [look_eq _ _ k]⟩
    | none =>
      obtain ⟨t, rfl⟩ := (reachable_iff step d).1 hd
      exact ⟨t, by simp [repr, h]⟩
  · obtain ⟨y, e, hy, _⟩ := tr t
    rw [e]; exact (reachable_iff step y).1 hy
  · obtain ⟨y, e, _, k⟩ := tr t
    rw [e]; exact k.symm step fin
  · unfold repr; rw [look_eq _ _ h]

/-! ### Vectors of states as numbers -/

def enc : (k : Nat) → (Fin k → Fin n) → Fin (n ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k+1, v => ⟨(v 0).val + n * (enc k fun i => v i.succ).val, by
      have h := (enc k fun i => v i.succ).isLt
      have h0 := (v 0).isLt
      calc _ < n + n * (enc k fun i => v i.succ).val := Nat.add_lt_add_right h0 _
        _ = n * ((enc k fun i => v i.succ).val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ n * n ^ k := Nat.mul_le_mul_left n h
        _ = n ^ (k+1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem pos_of_lt {x n k : Nat} (h : x < n ^ (k+1)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with e | e
  · rw [e, Nat.pow_succ, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
  · exact e
theorem div_lt {x n k : Nat} (h : x < n ^ (k+1)) : x / n < n ^ k :=
  (Nat.div_lt_iff_lt_mul (pos_of_lt h)).2 h

def dec : (k : Nat) → Fin (n ^ k) → Fin k → Fin n
  | 0, _, i => i.elim0
  | k+1, x, i =>
    Fin.cases (motive := fun _ => Fin n) ⟨x.val % n, Nat.mod_lt _ (pos_of_lt x.isLt)⟩ (dec k ⟨x.val / n, div_lt x.isLt⟩) i

theorem dec_enc : ∀ (k : Nat) (v : Fin k → Fin n), dec k (enc k v) = v
  | 0, _ => funext fun i => i.elim0
  | k+1, v => by
      have h0 := (v 0).isLt
      have hn : 0 < n := by omega
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · apply Fin.ext
        simp [dec, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      · have : (⟨(enc (k+1) v).val / n, div_lt (enc (k+1) v).isLt⟩ : Fin (n ^ k)) =
            enc k fun i => v i.succ := by
          apply Fin.ext
          simp [enc, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0]
        simp only [dec, Fin.cases_succ]
        rw [this, dec_enc k]

/-! ### The procedure -/

def maxRank {s : Nat} (rk : Fin s → Nat) : Nat := ((List.finRange s).map rk).foldr max 0

theorem le_maxRank (rk : Fin s → Nat) (f : Fin s) : rk f ≤ maxRank rk - 2 + 2 := by
  have : ∀ (l : List Nat) x, x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x h; simp at h
    | cons a l ih =>
      intro x h
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)
  have := this _ _ (List.mem_map.2 ⟨f, List.mem_finRange f, rfl⟩ : rk f ∈ (List.finRange s).map rk)
  unfold maxRank; omega

/-- **The decision procedure.** Find the states that are values of trees. If there are none, there are no trees: yes.
Otherwise choose representatives of the minimal automaton, form the binary algebra of `Reduction.lean` and test
(S) and (N) on it. -/
def decideClosure : Procedure := fun _ rk A =>
  let G := reachable A.step
  match (List.finRange A.n).find? fun x => G[x] with
  | none => true
  | some d =>
    let ρ := tab (repr A.step A.final G d)
    let R := maxRank rk - 2
    decCond (opB R (le_maxRank rk) (enc (R+1)) (dec (R+1)) A.step fun x => ρ[x])

theorem runT_eq {s : Nat} {rk : Fin s → Nat} (A : BottomUp rk) (t : Tree rk) : runT A.step t = A.run t := by
  induction t with
  | node f c ih => simp only [runT, BottomUp.run, ih]

/-- **Main theorem**: `decideClosure` answers `true` exactly for the Boolean combinations of DTDA languages. -/
theorem decideClosure_correct : Decides decideClosure := by
  intro s rk A
  have lang : A.lang = fun t => A.final (runT A.step t) = true := funext fun t => by rw [runT_eq]; rfl
  rw [lang]
  unfold decideClosure
  simp only
  split
  · next h =>
    have no : Tree rk → False := fun t =>
      List.find?_eq_none.1 h (runT A.step t) (List.mem_finRange _) ((reachable_iff A.step _).2 ⟨t, rfl⟩)
    have e : (fun t => A.final (runT A.step t) = true) = fun _ : Tree rk => True := funext fun t => (no t).elim
    rw [e]; exact ⟨fun _ => .full, fun _ => rfl⟩
  · next d h =>
    have hd : (reachable A.step)[d] = true := List.find?_some (p := fun x => (reachable A.step)[x]) h
    have e : (fun x => (tab (repr A.step A.final (reachable A.step) d))[x]) = repr A.step A.final (reachable A.step) d :=
      fn_tab _
    rw [e, decCond_iff, ← full]
    exact (closure_iff_definable _ (le_maxRank rk) _ _ A.step A.final _ (repr_spec A.step A.final d hd)
      (dec_enc _) (enc _ fun _ => d)).symm

end DTD
