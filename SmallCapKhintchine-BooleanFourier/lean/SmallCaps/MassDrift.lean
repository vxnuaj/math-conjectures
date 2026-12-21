import SmallCaps.MassBudget

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def drift (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (x : ℝ) :=
  2*((size β:ℝ)/x)*a^2 + a^4/x - nonlinear β a w

structure Zone (A : Vec n) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (x y s : ℝ) : Prop
    extends Form A β a w where
  ge : 1 ≤ x
  fixed : x*fourth A=1
  cap : (size β:ℝ)/x ≤ 2
  off : 0 < y
  span : y ≤ 2
  large : 1 ≤ s
  small : a ≤ 1
  heavy : H β ≤ 40*s^5
  move : a ≤ 40*y/s^3

theorem Zone.xp (p : Zone A β a w x y s) : 0 < x := zero_lt_one.trans_le p.ge
theorem Zone.sp (p : Zone A β a w x y s) : 0 < s := zero_lt_one.trans_le p.large

theorem Zone.equation (p : Zone A β a w x y s) :
    (((size β:ℝ)+H β)/x)*(x-((size β:ℝ)-H β)) =
    H β^2/x - 4*a*linearTerm β w + drift β a w x := by
  rw [p.toForm.shift p.xp p.fixed,drift]
  ring

theorem Zone.weight (p : Zone A β a w x y s) : 0 ≤ ((size β:ℝ)+H β)/x :=
  div_nonneg (add_nonneg (by positivity) (H_nn β)) p.xp.le

theorem Zone.err (p : Zone A β a w x y s) : |drift β a w x| ≤ 260000/s*y := by
  have hx := p.xp
  have hs := p.sp
  have hy := p.off
  have ha := p.nn
  have hm := nonlinear_bounds p.toForm p.small
  have hh : √(H β) ≤ 8*s^3 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,p.heavy.trans ?_⟩
    linarith only [pow_le_pow_right₀ p.large (show 5 ≤ 6 by decide),
      show 0 ≤ s^6 by positivity]
  have hq : a^4/x ≤ a^2 := by
    rw [div_le_iff₀ hx]
    exact (pow_le_pow_of_le_one ha p.small (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_right (sq_nonneg _) p.ge)
  have h1 : |drift β a w x| ≤ (16+8*√(H β))*a^2 := by
    apply abs_le.mpr
    unfold drift
    constructor
    · linarith only [hm.2,sq_nonneg a,show 0 ≤ 2*((size β:ℝ)/x)*a^2+a^4/x by positivity]
    linarith only [hm.1,hq,mul_le_mul_of_nonneg_right p.cap (sq_nonneg a),
      sq_nonneg a,show 0 ≤ √(H β)*a^2 by positivity]
  apply h1.trans
  have ht : 16+8*√(H β) ≤ 80*s^3 := by
    linarith only [hh,one_le_pow₀ p.large (n:=3)]
  apply (mul_le_mul ht (pow_le_pow_left₀ ha p.move 2) (sq_nonneg _) (by positivity)).trans
  field_simp
  linarith only [p.span,one_le_pow₀ p.large (n:=2)]

theorem zone_odd (hs : 1 ≤ s) (hy : 0 < y) (he : x*y^2=s^10)
    (ha : 0 ≤ a) (hp : x*a^2 ≤ 40*s^4) :
    a ≤ 40*y/s^3 := by
  have ht := zero_lt_one.trans_le hs
  rw [le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg y)
  have hq : s^10*a^2 ≤ 40*s^4*y^2 := by
    rw [← he]
    linarith only [hh]
  apply le_of_mul_le_mul_left _ (show 0 < s^4 by positivity)
  linarith only [hq,show 0 ≤ s^4*y^2 by positivity]

theorem zone_even (hs : 1 ≤ s) (hy : 0 < y) (he : x*y=s^8)
    (hp : x*a ≤ 40*s^5) :
    a ≤ 40*y/s^3 := by
  have ht := zero_lt_one.trans_le hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < s^5 by positivity)
  have hq : s^8*a ≤ 40*s^5*y := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right hp hy.le]
  linarith only [hq]

end SmallCaps.Grid

