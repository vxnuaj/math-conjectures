import SmallCaps.GridDerivative

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def crossing (x y : ℝ) := |x+y|-|x|-polarity x*y-(if x=0 then |y| else 0)
def caper (x : ℝ) := exp x+exp (-x)
def atomMean (β : Fin n → ℕ) (w : Vec n) :=
  E (fun x => if lin (coeffs β) x=0 then |lin w x| else 0)

theorem central (hk : 0 < size β) (hu : theta β ≤ 1) :
    QI.Central (coeffs β) (1/√(size β:ℝ)) := by
  refine ⟨by positivity,?_⟩
  intro t ht
  have h1 : fourth (coeffs β) ≤ 2*size β := by
    rw [theta,div_le_iff₀ (by positivity),H_eq] at hu
    linarith only [hu]
  have h2 := QI.diss_min (coeffs β) t
  rw [size_norm] at h2
  have h3 : t^2 ≤ 1/4 := by
    linarith only [sq_abs t,pow_le_pow_left₀ (abs_nonneg t) ht 2]
  rw [one_div,div_inv_eq_mul,mul_pow,sq_sqrt (by positivity)]
  linarith only [h2,mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h3 (sq_nonneg _) (by positivity)) (sq_nonneg t),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (size β)) (sq_nonneg t)]

theorem exp_bound (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1) :
    √(size β:ℝ)*E (fun x => caper (lin w x)*QI.bump (lin (coeffs β) x)) ≤ 2880 := by
  have h1 := (central hk hu).tilted hw zero_lt_one le_rfl
  have h2 := (central hk hu).tilted (w := -w) (by simpa [normSq] using hw) zero_lt_one le_rfl
  have he (x) : lin (-w) x = -lin w x := by simp [lin,neg_mul,sum_neg_distrib]
  simp only [one_mul,div_one,he] at h1 h2
  simp only [caper,add_mul,E_add]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sqrt_nonneg _))
  field_simp
  norm_num

theorem caper_pos (x : ℝ) : 0 < caper x := by unfold caper; positivity

theorem power3 (x : ℝ) : |x|^3 ≤ 27*caper x := by
  have h : |x|/3 ≤ exp (|x|/3) := by linarith only [add_one_le_exp (|x|/3)]
  have hh := pow_le_pow_left₀ (by positivity) h 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(|x|/3)=|x| by push_cast; ring] at hh
  have he : exp |x| ≤ caper x := by
    unfold caper
    rcases le_total 0 x with h1|h1
    · rw [abs_of_nonneg h1]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h1]; exact le_add_of_nonneg_left (exp_pos _).le
  linarith only [he,hh]

theorem cross_small (hs : |y| ≤ |x|) : crossing x y = 0 := by
  unfold crossing polarity
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [if_neg (not_lt.mpr hx.le),if_pos hx,if_neg hx.ne,abs_of_neg hx]
    rw [abs_of_neg hx] at hs
    rw [abs_of_nonpos (by linarith only [hs,le_abs_self y] : x+y ≤ 0)]
    ring
  · simp [hx]
  rw [if_pos hx,if_neg hx.ne',abs_of_pos hx]
  rw [abs_of_pos hx] at hs
  rw [abs_of_nonneg (by linarith only [hs,neg_le_abs y] : 0 ≤ x+y)]
  ring

theorem cross_large (hx : 1 ≤ |x|) (hy : |x| ≤ |y|) :
    |crossing x y| ≤ 4*|y|^3*QI.bump x := by
  have h0 : x ≠ 0 := abs_pos.mp (by linarith only [hx])
  have h1 : |polarity x| ≤ 1 := by unfold polarity; split_ifs <;> norm_num
  have h2 : |crossing x y| ≤ 2*|y| := by
    rw [crossing,if_neg h0,sub_zero]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have he := abs_abs_sub_abs_le_abs_sub (x+y) x
    rw [add_sub_cancel_left] at he
    linarith only [he,mul_le_of_le_one_left (abs_nonneg y) h1]
  apply h2.trans
  rw [QI.bump,mul_one_div,le_div_iff₀ (by positivity)]
  have h3 : 1+x^2 ≤ 2*|y|^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2,pow_le_pow_left₀ (abs_nonneg _) hy 2,sq_abs x]
  linarith only [mul_le_mul_of_nonneg_left h3 (abs_nonneg y)]


theorem cross_int (l : ℤ) (ha : 0 ≤ a) (v : ℝ) :
    |crossing l (a*v)| ≤ (108*a^3)*(caper v*QI.bump l) := by
  have h0 : 0 ≤ (108*a^3)*(caper v*QI.bump l) := by
    have := caper_pos v
    have := QI.bump_pos l
    positivity
  by_cases hz : l = 0
  · simpa [hz,crossing,polarity] using h0
  rcases le_total |a*v| |(l:ℝ)| with H|H
  · rw [cross_small H,abs_zero]
    exact h0
  have he : 1 ≤ |(l:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |l| by have := abs_pos.mpr hz; omega)
  apply le_trans (cross_large he H)
  rw [abs_mul,abs_of_nonneg ha,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (power3 v) (mul_nonneg
    (pow_nonneg ha 3) (QI.bump_pos (l:ℝ)).le)]

theorem abs_mean (f : Cube n → ℝ) : |E f| ≤ E (fun x => |f x|) := by
  rw [E,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

def addRow (β : Fin n → ℕ) (a : ℝ) (w : Vec n) : Vec n := fun i => coeffs β i + a*w i

theorem add_lin (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (x : Cube n) :
    lin (addRow β a w) x = lin (coeffs β) x+a*lin w x := by
  simp only [addRow,lin,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem crossings (hp : phaseParity o (lift β)) (hk : 0 < size β)
    (hu : theta β ≤ 1) (hw : normSq w ≤ 1) (ha : 0 ≤ a) :
    √(size β:ℝ)*|moment (addRow β a w)-moment (coeffs β)-
      linShift β (fun i => a*w i)-a*atomMean β w| ≤ 400000*a^3 := by
  have he (x : Cube n) : |lin (addRow β a w) x|-|lin (coeffs β) x|-
      polarity (lin (coeffs β) x)*lin (fun i => a*w i) x-
      a*(if lin (coeffs β) x = 0 then |lin w x| else 0) =
      crossing (lin (coeffs β) x) (a*lin w x) := by
    rw [crossing,add_lin,QI.lin_scaled,abs_mul,abs_of_nonneg ha,mul_ite,mul_zero]
  rw [moment,moment,linShift,atomMean,← E_mul,← E_sub,← E_sub,← E_sub]
  simp_rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_mean _) (sqrt_nonneg _))
  have h := exp_bound hk hu hw
  apply le_trans _ (show √(size β:ℝ)*E (fun x => (108*a^3)*(caper (lin w x)*
      QI.bump (lin (coeffs β) x))) ≤ 400000*a^3 by
    rw [E_mul]
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg ha 3),pow_nonneg ha 3])
  refine mul_le_mul_of_nonneg_left (E_le ?_) (sqrt_nonneg _)
  intro x
  obtain ⟨l,hl,_⟩ := integral_value hp x
  rw [row_eq] at hl
  rw [hl]
  exact cross_int l ha _

theorem odd_atom (hp : phaseParity true (lift β)) (w : Vec n) : atomMean β w = 0 := by
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro x _
  obtain ⟨l,hl,ho⟩ := integral_value hp x
  rw [row_eq] at hl
  have h : (l:ℝ) ≠ 0 := by obtain ⟨j,hj⟩ := (show Odd l from ho); exact_mod_cast (show l ≠ 0 by omega)
  rw [hl,if_neg h]

end SmallCaps.Grid

