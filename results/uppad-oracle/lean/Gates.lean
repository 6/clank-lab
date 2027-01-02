import SyntaxBB

namespace BlackBox
open Function
open scoped Classical
noncomputable section

def code : Word → ℕ
  | [] => 0
  | x::xs => 2 * code xs + 1 + x.toNat

theorem code_inj : Injective code := by
  intro a
  induction a with
  | nil =>
    rintro (_|⟨y,ys⟩) h
    · rfl
    · simp only [code] at h; omega
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · simp only [code] at h; omega
    · cases x <;> cases y <;> simp [code] at h ⊢ <;> first | omega | apply ih; omega

theorem short (xs : Word) : code xs + 1 < 2^(xs.length+1) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.length_cons,pow_succ,code]
    cases x <;> simp <;> omega

variable {w : ℕ}
abbrev Cell (w : ℕ) := Fin (w+1) → Word → Bool ⊕ Word
structure Net (w : ℕ) where
  gates : List (Cell w)
  out : Fin (w+1) → Word → Fin (w+1)

/-- Each gate can compute an arbitrary local bit or an address from
the vertex and preceding gate values (newest first). -/
def eval (O : Language) (v : Fin (w+1)) : List (Cell w) → Word → Word
  | [], s => s
  | g::gs, s => eval O v gs (Sum.elim id O (g v s) :: s)

def Net.val (a : Net w) (O : Language) (v : Fin (w+1)) :=
  a.out v (eval O v a.gates [])

def Net.lower (a : Net w) : Gate w := fun v u =>
  let s := invFun code u
  match a.gates.drop s.length with
  | [] => .inl (a.out v s)
  | g::_ => match g v s with
    | .inl b => .inr ([],fun _ => code (b::s))
    | .inr x => .inr (x,fun b => code (b::s))

lemma lower_aux (a : Net w) (O : Language) (v : Fin (w+1))
    (gs : List (Cell w)) (s : Word) (t : ℕ) (h : a.gates.drop s.length = gs)
    (ht : gs.length < t) :
    fire a.lower O v t (code s) = a.out v (eval O v gs s) := by
  induction gs generalizing s t with
  | nil =>
    cases t with
    | zero => omega
    | succ t => simp only [fire,Net.lower,leftInverse_invFun code_inj s,h,eval]
  | cons g gs ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hd : a.gates.drop (s.length+1) = gs := by
        rw [← List.drop_drop,h]; rfl
      simp only [fire,Net.lower,leftInverse_invFun code_inj s,h,eval]
      cases hg : g v s <;> apply ih <;> first | exact hd | simpa using ht

theorem lower_correct (a : Net w) (O : Language) (v : Fin (w+1)) (T : ℕ)
    (h : a.gates.length ≤ T) : fire a.lower O v (T+1) 0 = a.val O v :=
  lower_aux a O v a.gates [] (T+1) (by simp) (by omega)

#print axioms lower_correct
end
end BlackBox
