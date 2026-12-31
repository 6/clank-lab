import Words


open Complex
namespace Graham.Axes
variable {S : Type}

lemma Words.projection {k : S → ℂ} {l} (h : Words k l) {v : ℂ} {c : ℝ}
    (small : ∀ s, |(k s*v).re| ≤ c) : |(l.sum*v).re| ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨s,e⟩ := h a (by simp)
    have ha : |(a*v).re| ≤ c := by
      rcases e with rfl|rfl <;> simpa only [neg_mul,neg_re,abs_neg] using small s
    have hi := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.sum_cons,add_mul,add_re,List.length_cons]
    push_cast
    linarith [abs_add_le (a*v).re (l.sum*v).re]

/-- A lower bound uniform over assignments with the same d,M. -/
theorem uniform_projection (k : S → ℂ) {d M : ℕ} (hd : 0 < d) (hm : 0 < M)
    (words : ∀ z : ℂ, z = 1 ∨ z = I → ∃ l, Words k l ∧ l.length ≤ M ∧ l.sum = d*z)
    (v : ℂ) (hv : ‖v‖ = 1) : ∃ s, 1 / (4*M:ℝ) ≤ |(k s*v).re| := by
  by_contra! small
  have bound (z : ℂ) (hz : z = 1 ∨ z = I) : |(z*v).re| ≤ 1/4 := by
    obtain ⟨l,h,n,e⟩ := words z hz
    have a := h.projection fun s => (small s).le
    rw [e,mul_assoc,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at a
    have b : (1:ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ d * |(z*v).re| := le_mul_of_one_le_left (abs_nonneg _) b
      _ ≤ _ := a
      _ ≤ M * (1 / (4*M:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast n) (by positivity)
      _ = _ := by field_simp
  have hr : |v.re| ≤ 1/4 := by simpa using bound 1 (.inl rfl)
  have hi : |v.im| ≤ 1/4 := by simpa using bound I (.inr rfl)
  linarith [Complex.norm_le_abs_re_add_abs_im v]

/-- P x j means the cost is at most jH. This relation allows infinite
cost elsewhere. Inputs may be negative and may equal ±p. -/
theorem signed_cost (P : ℝ → ℕ → Prop)
    (mono : ∀ {x i j}, P x i → i ≤ j → P x j) (zero : P 0 0)
    (sub : ∀ {a b i j}, b ≤ a → P a i → P b j → P (a-b) (i+j))
    {p : ℝ} (hp : P p 1) (l : List ℝ)
    (inputs : ∀ x ∈ l, |x| ≤ p ∧ P |x| 1)
    {z : ℝ} (lo : 0 ≤ z) (hi : z < p) (sum : ∃ n : ℤ, l.sum = z + n*p) :
    P z (4*l.length) := by
  induction l generalizing z with
  | nil =>
    obtain ⟨n,h⟩ := sum
    rw [List.sum_nil] at h
    rcases le_or_gt 0 n with a|a
    · have b : 0 ≤ (n:ℝ)*p := mul_nonneg (by exact_mod_cast a) (lo.trans hi.le)
      rw [show z = 0 by linarith]
      exact zero
    · have b : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
  | cons x l ih =>
    obtain ⟨n,h⟩ := sum
    rw [List.sum_cons] at h
    obtain ⟨hx,px⟩ := inputs x (by simp)
    have step : ∃ b : ℝ, 0 ≤ b ∧ b ≤ p ∧ P b 2 ∧ ∃ m : ℤ, l.sum + b = z + m*p := by
      rcases le_total 0 x with a|a
      · rw [abs_of_nonneg a] at hx px
        exact ⟨x,a,hx,mono px (by decide),n,by linarith⟩
      rw [abs_of_nonpos a] at hx px
      exact ⟨p- -x,by linarith,by linarith,sub hx hp px,n+1,by push_cast; linarith⟩
    obtain ⟨b,hb,bp,pb,m,e⟩ := step
    have rest : ∀ {z : ℝ}, 0 ≤ z → z < p → (∃ n : ℤ, l.sum = z+n*p) → P z (4*l.length) := @ih (fun y hy => inputs y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons]
    rcases le_or_gt b z with u|u
    · have pa := rest (sub_nonneg.mpr u) (by linarith) ⟨m,by linarith⟩
      have r := sub (show b ≤ p-(z-b) by linarith) (sub (by linarith) hp pa) pb
      have t := sub (show p-(z-b)-b ≤ p by linarith) hp r
      rw [show p-(p-(z-b)-b) = z by ring] at t
      exact mono t (by omega)
    · have pa := rest (show 0 ≤ z+(p-b) by linarith) (by linarith)
        ⟨m-1, by push_cast; linarith⟩
      have r := sub (show p-b ≤ z+(p-b) by linarith) pa (sub bp hp pb)
      rw [add_sub_cancel_right] at r
      exact mono r (by omega)

#print axioms uniform_projection
#print axioms signed_cost
end Graham.Axes
