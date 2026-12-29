import Rectangle.Order

namespace Rectangle

variable {a b B w w₀ f t v h d p q r u : ℝ}

/-- A wall constraint independent of which wall we start from. -/
def Cut (B w f : ℝ) : Prop :=
  ∀ {a b}, b < B → ∀ z : Ordered a b, z.x 3 ≤ w → f ≤ z.x 4

def Wall (a B w : ℝ) : Prop :=
  ∀ {b}, b < B → ∀ z : Ordered a b, w ≤ z.x 3

theorem cut (p q u r : ℝ) (hp : w^2+p^2 ≤ 1) (hq : f^2+q^2 ≤ 1)
    (hu : u ≤ 0 ∨ (B-2*p)^2+u^2 ≤ 1) (hr : (f-u)^2+r^2 ≤ 1)
    (he : B ≤ 3*p+q) (hi : B ≤ 2*p+q+r) : Cut B w f :=
  fun hb z => z.fifth hb hp hq hu hr he hi

theorem simpleCut (p q : ℝ) (hp : w^2+p^2 ≤ 1) (hq : f^2+q^2 ≤ 1)
    (he : B ≤ 3*p+q) (hi : B ≤ 2*p+2*q) : Cut B w f :=
  cut p q 0 q hp hq (.inl le_rfl) (by simpa) he (by linarith)

theorem fourWall (hB : 0 ≤ B) (h : w^2+(B/3)^2 ≤ 1) : Wall a B w := by
  intro b hb z
  have e := z.span (m:=3) 0 3 (by decide) (by decide) hb hB (by norm_num; exact h)
  linarith only [e,(z.hx 0).1]

theorem sixWall (f : ℝ) (hc : Cut B w f)
    (h : (a-f)^2+(B/5)^2 ≤ 1) : Wall a B w := by
  intro b hb z
  by_contra! e
  have hf := hc hb z e.le
  have e' := z.sixth hf (hf.trans (z.inc (show 4 ≤ (6 : Fin 10) by decide))) h h
  linarith only [e',hb]

theorem boost (w₀ t f d e : ℝ) (hB : 0 ≤ B) (h₀ : Wall a B w₀)
    (ht : t^2+(B/3)^2 ≤ 1) (hc : Cut B w f)
    (hd : (a-f)^2+d^2 ≤ 1) (he : (a-(w₀+t))^2+e^2 ≤ 1)
    (h : B ≤ 4*d+e) : Wall a B w := by
  intro b hb z
  by_contra! hw
  have hs := z.span (m:=3) 3 6 (by decide) (by decide) hb hB (by norm_num; exact ht)
  exact hb.not_ge (h.trans (z.sixth (hc hb z hw.le) (by linarith [h₀ hb z]) hd he))

def Block (a B s f t g : ℝ) : Prop :=
  ∀ {b}, b < B → ∀ z : Ordered a b, s ≤ z.x 3 → f ≤ z.x 4 →
    t ≤ a-z.x 6 → g ≤ a-z.x 5 → False

theorem block {s g : ℝ} (p q r : ℝ)
    (hp : (a-s-t)^2+p^2 ≤ 1) (hq : (a-s-g)^2+q^2 ≤ 1)
    (hr : (a-f-t)^2+r^2 ≤ 1) (hpq : p ≤ q) (hpr : p ≤ r) (h : B ≤ p+q+r) :
    Block a B s f t g :=
  fun hb z hs hf ht hg => hb.not_ge (h.trans (z.central hs hf ht hg hp hq hr hpq hpr))

theorem sides (z : Ordered a b) (hb : b < B) (w v h d : ℝ)
    (hB : 0 ≤ B) (hw : Wall a B w) (cv : Cut B v h) (hd : d^2+(B/4)^2 ≤ 1)
    (xx : Block a B w h w h) (xy : Block a B w h v d) (yy : Block a B v d v d) :
    False := by
  have split (y : Ordered a b) : (w ≤ y.x 3 ∧ h ≤ y.x 4) ∨ (v ≤ y.x 3 ∧ d ≤ y.x 4) := by
    rcases le_total (y.x 3) v with hz|hz
    · exact .inl ⟨hw hb y,cv hb y hz⟩
    have e := y.span (m:=4) 0 4 (by decide) (by decide) hb hB (by norm_num; exact hd)
    exact .inr ⟨hz,by linarith [(y.hx 0).1]⟩
  rcases split z with ⟨l,l'⟩|⟨l,l'⟩ <;> rcases split z.reflect with ⟨r,r'⟩|⟨r,r'⟩
  · exact xx hb z l l' r r'
  · exact xy hb z l l' r r'
  · apply xy hb z.reflect r r'
    · change v ≤ a-(a-z.x 3); linarith
    · change d ≤ a-(a-z.x 4); linarith
  · exact yy hb z l l' r r'

end Rectangle
