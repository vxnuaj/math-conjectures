import EvenKhintchine.ShiftReflection

noncomputable section
namespace EK.Five
open Real Set
variable {p a b : ℝ}

def linear (p a b : ℝ) := b*p*a^(p-1)
def quadratic (p a b : ℝ) :=
  3*((a+b)^p-a^p)-2*linear p a b-linear p (a+b) b
def cubic (p a b : ℝ) :=
  linear p (a+b) b+linear p a b-2*((a+b)^p-a^p)

def f0 (p a b l : ℝ) :=
  shiftErr a b (a^p) (linear p a b) (quadratic p a b+l) (cubic p a b-2*l) l p 1
def f1 (p a b l : ℝ) :=
  shiftErr a b (linear p a b) (2*(quadratic p a b+l)) (3*(cubic p a b-2*l))
    (4*l) 0 (p-1) (1*b*p)
def f2 (p a b l : ℝ) :=
  shiftErr a b (2*(quadratic p a b+l)) (2*(3*(cubic p a b-2*l)))
    (3*(4*l)) (4*0) 0 (p-1-1) (1*b*p*b*(p-1))
def f3 (p a b l : ℝ) :=
  shiftErr a b (2*(3*(cubic p a b-2*l))) (2*(3*(4*l))) (3*(4*0)) (4*0)
    0 (p-1-1-1) (1*b*p*b*(p-1)*b*(p-1-1))

theorem shift_data (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (l : ℝ) :
    D0 (f0 p a b l) (f1 p a b l) ∧ D0 (f1 p a b l) (f2 p a b l) ∧
    D (f2 p a b l) (f3 p a b l) ∧ f0 p a b l 0 = 0 ∧ f0 p a b l 1 = 0 ∧
    f1 p a b l 0 = 0 ∧ f1 p a b l 1 = 0 := by
  refine ⟨fun t _ => shift_deriv _ _ _ _ _ _ _ _ _ (.inr (by linarith : 1 ≤ p)),
    fun t _ => shift_deriv _ _ _ _ _ _ _ _ _ (.inr (by linarith : 1 ≤ p-1)),
    fun t ht => shift_deriv _ _ _ _ _ _ _ _ _ (.inl (by positivity : a+b*t ≠ 0)),?_⟩
  simp only [f0,f1,shiftErr,poly,cubic,quadratic,linear,mul_zero,add_zero,mul_one]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem shift_third (p a b l z : ℝ) :
    f3 p a b l z = 6*cubic p a b+12*l*(2*z-1)-
      b^3*p*(p-1)*(p-2)*(a+b*z)^(p-3) := by
  unfold f3 shiftErr poly
  rw [show p-1-1-1=p-3 by ring]
  ring

theorem shift_mono (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (hu : p < 3)
    {l : ℝ} (hl : 0 < l) : StrictMonoOn (f3 p a b l) (Ioi 0) := by
  intro x hx y hy hxy
  have h0 : 0 < x := hx
  have h1 := rpow_lt_rpow_of_neg (by positivity : 0 < a+b*x)
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy hb) a) (by linarith : p-3 < 0)
  have h2 : 0 < b^3*p*(p-1)*(p-2) := by
    have h3 : 0 < p-1 := by linarith
    have h4 : 0 < p-2 := by linarith
    positivity
  rw [shift_third,shift_third]
  linarith only [mul_lt_mul_of_pos_left h1 h2,mul_lt_mul_of_pos_left hxy hl]

theorem cubic_lower (ha : 0 ≤ a) (hb : 0 < b) (hp : 2 < p) (hu : p < 3) :
    b^3*p*(p-1)*(p-2)*(a+b)^(p-3) ≤ 6*cubic p a b := by
  obtain ⟨d0,d1,d2,h0,h1,h2,h3⟩ := shift_data ha hb hp 0
  obtain ⟨t,ht,he⟩ := d0.twice d1 d2 h0 h1 h2 h3
  have ht0 := ht.1
  have h4 := rpow_le_rpow_of_nonpos (by positivity : 0 < a+b*t)
    (by nlinarith [ht.2] : a+b*t ≤ a+b) (by linarith : p-3 ≤ 0)
  have h5 : 0 < b^3*p*(p-1)*(p-2) := by
    have h6 : 0 < p-1 := by linarith
    have h7 : 0 < p-2 := by linarith
    positivity
  rw [shift_third] at he
  linarith only [he,mul_le_mul_of_nonneg_left h4 h5.le]

end EK.Five
