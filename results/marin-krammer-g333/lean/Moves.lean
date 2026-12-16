import Model

namespace Marin

variable {G : Type}

private theorem prod_append (m : Model G) {α : Type} (f : α → G) (p s : List α) :
    m.prod f (p ++ s) = m.mul (m.prod f p) (m.prod f s) := by
  induction p with
  | nil => simp only [List.nil_append, Model.prod, m.one_mul]
  | cons x p ih => simp only [List.cons_append, Model.prod, ih, m.assoc]

private theorem path_append (m : Model G) (p s : List Factor) :
    m.path (p ++ s) = m.mul (m.path p) (m.path s) :=
  prod_append m m.simple p s

private theorem path_nil (m : Model G) : m.path [] = m.one := rfl

private theorem path_cons (m : Model G) (x : Factor) (s : List Factor) :
    m.path (x :: s) = m.mul (m.simple x) (m.path s) := rfl

private theorem path_singleton (m : Model G) (x : Factor) : m.path [x] = m.simple x :=
  m.mul_one (m.simple x)

private theorem eval_append_letter (m : Model G) (w : Word) (x : Letter) :
    m.eval (w ++ [x]) = m.mul (m.eval w) (m.letter x) := by
  simp only [Model.eval, prod_append, Model.prod, m.mul_one]

private theorem path_pair (m : Model G) (p s : List Factor) (x y : Factor) :
    m.path (p ++ x :: y :: s) =
      m.mul (m.path p) (m.mul (m.mul (m.simple x) (m.simple y)) (m.path s)) := by
  simp only [path_append, path_cons, m.assoc]

private theorem slide_power (m : Model G) (i : Int)
    (turn : ∀ x, m.mul (m.simple x) (m.delta i) =
      m.mul (m.delta i) (m.simple (dualRotate x))) (p : List Factor) :
    m.mul (m.path p) (m.delta i) = m.mul (m.delta i) (m.path (p.map dualRotate)) := by
  induction p with
  | nil => simp only [path_nil, List.map_nil, m.one_mul, m.mul_one]
  | cons x p ih =>
    simp only [List.map_cons, path_cons]
    rw [m.assoc, ih, ← m.assoc (m.simple x), turn, m.assoc]

private theorem collect_power (m : Model G) (i j : Int)
    (turn : ∀ x, m.mul (m.simple x) (m.delta i) =
      m.mul (m.delta i) (m.simple (dualRotate x))) (p : List Factor) (z : G) :
    m.mul (m.delta j) (m.mul (m.path p) (m.mul (m.delta i) z)) =
      m.mul (m.delta (j + i)) (m.mul (m.path (p.map dualRotate)) z) := by
  rw [← m.assoc (m.path p), slide_power m i turn p, m.power_add]
  simp only [m.assoc]

private theorem replace_pair {m : Model G} {w : Word} {j : Int} {p s r : List Factor}
    {x y : Factor} (hn : m.normal w j (p ++ x :: y :: s))
    (eq : m.mul (m.simple x) (m.simple y) = m.path r) :
    m.normal w j (p ++ (r ++ s)) := by
  calc
    m.eval w = m.mul (m.delta j) (m.path (p ++ x :: y :: s)) := hn
    _ = m.mul (m.delta j) (m.path (p ++ (r ++ s))) := by
      rw [path_pair, eq, path_append m p, path_append m r]

private theorem replace_pair_with_delta {m : Model G} (h : Local m)
    {w : Word} {j : Int} {p s r : List Factor} {x y : Factor}
    (hn : m.normal w j (p ++ x :: y :: s))
    (eq : m.mul (m.simple x) (m.simple y) = m.mul (m.delta 1) (m.path r)) :
    m.normal w (j + 1) (p.map dualRotate ++ (r ++ s)) := by
  calc
    m.eval w = m.mul (m.delta j) (m.path (p ++ x :: y :: s)) := hn
    _ = m.mul (m.delta (j + 1)) (m.path (p.map dualRotate ++ (r ++ s))) := by
      rw [path_pair, eq, m.assoc (m.delta 1), collect_power m 1 j h.turn]
      simp only [path_append]

private def finExistsDecidable : (n : Nat) → (p : Fin n → Prop) →
    [DecidablePred p] → Decidable (∃ i, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, p, _ =>
    letI := finExistsDecidable n (fun i => p i.succ)
    decidable_of_iff _ Fin.exists_fin_succ.symm

attribute [local instance] finExistsDecidable

private def transferDecidable (x y : Factor) : Decidable (dualTransfer x y) := by
  obtain ⟨_ | _, a⟩ := x
  all_goals obtain ⟨_ | _, b⟩ := y
  all_goals unfold dualTransfer dualTriple; dsimp only; infer_instance

theorem moves_of_local {m : Model G} (h : Local m) : Moves permitted m.normal where
  empty := by
    change m.one = m.mul (m.delta 0) m.one
    rw [m.power_zero, m.one_mul]
  append_pos w j l g hn := by
    calc
      m.eval (w ++ [(g, true)]) =
          m.mul (m.mul (m.delta j) (m.path l)) (m.simple (dualAtom (dualGenerator g))) := by
        rw [eval_append_letter, hn, h.pos]
      _ = m.mul (m.delta j) (m.path (l ++ [dualAtom (dualGenerator g)])) := by
        rw [m.assoc, path_append, path_singleton]
  append_neg w j l g hn := by
    calc
      m.eval (w ++ [(g, false)]) =
          m.mul (m.delta j) (m.mul (m.path l) (m.mul (m.delta (-1)) (m.path (dualInverseSuffix g)))) := by
        rw [eval_append_letter, hn, h.neg, m.assoc]
      _ = m.mul (m.delta (j - 1)) (m.path (l.map dualRotate ++ dualInverseSuffix g)) := by
        rw [Int.sub_eq_add_neg, collect_power m (-1) j h.back, path_append]
  transfer_of_illegal x y hi := by
    letI := transferDecidable x y
    exact Decidable.byContradiction hi
  atom_atom w j p s a b c ht hn := by
    apply replace_pair (r := [dualCoatom c]) hn
    rw [path_singleton, h.atom a b c ht]
  atom_coatom w j p s a b first rest c hac hfb hn := by
    apply replace_pair (r := [dualCoatom c, dualAtom rest]) hn
    simp only [path_cons, path_nil, m.mul_one]
    rw [← h.atom a first c hac, m.assoc, dualAtom, ← h.alias false rest,
      h.atom first rest b hfb, dualCoatom, ← h.alias true b]
  coatom_atom w j p s a b hab hn := by
    have step := replace_pair_with_delta h (r := []) hn (by
      rw [h.coatom a b hab, path_nil, m.mul_one])
    exact step
  coatom_coatom w j p s a b rest hab hn := by
    apply replace_pair_with_delta h (r := [dualAtom rest]) hn
    rw [path_singleton, dualAtom, ← h.alias false rest, h.alias true b,
      ← show m.mul (m.simple (false, a)) (m.simple (false, rest)) =
        m.simple (true, dualLabel b) from h.atom a rest b hab,
      ← m.assoc, h.coatom a a rfl]

end Marin
