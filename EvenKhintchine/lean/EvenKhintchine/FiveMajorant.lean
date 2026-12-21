import EvenKhintchine.Hermite

noncomputable section
namespace EK.Five
open Real Set
variable {x d : ℝ}

def c1 (r t : ℝ) := -r*t-16*r/3+t^2/36+5*t-16/9
def c2 (r t : ℝ) := 11*r*t/4+12*r-t^2/12-53*t/4+28/3
def c3 (r t : ℝ) := -21*r*t/8-28*r/3+13*t^2/144+12*t-88/9
def c4 (r t : ℝ) := r*t+3*r-t^2/24-17*t/4+11/3
def c5 (r t : ℝ) := -r*t/8-r/3+t^2/144+t/2-4/9

def Q (r t : ℝ) := poly (c1 r t) (c2 r t) (c3 r t) (c4 r t) (c5 r t) 0
def nodal (x : ℝ) := (x-1)^2*(x-2)^2*(x-4)

theorem two_scale (d : ℝ) : (2:ℝ)^(1+d) = 2*2^d := by
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]

theorem Q_nodes (d t : ℝ) (he : t = 2*2^d) :
    Q (1+d) t 1 = 1 ∧ Q (1+d) t 2 = 2^d ∧ Q (1+d) t 4 = 4^d := by
  rw [he,show (4:ℝ)^d=(2^d)^2 by rw [show (4:ℝ)=2*2 by norm_num,
    mul_rpow (by norm_num) (by norm_num),sq]]
  unfold Q poly c1 c2 c3 c4 c5
  constructor
  · ring
  constructor <;> ring

theorem Q_upper (hd : 0 < d) (hu : d < 1) (t : ℝ) (he : t = 2*2^d)
    (hx : 0 < x) (hx' : x ≤ 4) : x^d ≤ Q (1+d) t x := by
  obtain ⟨h1,h2,h4⟩ := Q_nodes d t he
  by_cases hx1 : x = 1
  · rw [hx1,one_rpow,h1]
  by_cases hx2 : x = 2
  · rw [hx2,h2]
  rcases hx'.eq_or_lt with h|h
  · rw [h,h4]
  by_contra! hneg
  let K := (Q (1+d) t x - x^d)/nodal x
  have hN : nodal x < 0 := mul_neg_of_pos_of_neg
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx2))) (sub_neg.mpr h)
  have hk : 0 < K := div_pos_of_neg_of_neg (sub_neg.mpr hneg) hN
  let A := c1 (1+d) t +16*K
  let B := c2 (1+d) t -52*K
  let C := c3 (1+d) t +64*K
  let L := c4 (1+d) t -37*K
  let E := c5 (1+d) t +10*K
  let F := -K
  let f := err A B C L E F d 1
  let g := err B (2*C) (3*L) (4*E) (5*F) 0 (d-1) (1*d)
  have hf (y : ℝ) : f y = Q (1+d) t y - y^d - K*nodal y := by
    unfold f err poly Q A B C L E F nodal
    unfold poly;ring
  have f1 : f 1 = 0 := by rw [hf,h1];simp [nodal]
  have f2 : f 2 = 0 := by rw [hf,h2];norm_num [nodal]
  have f4 : f 4 = 0 := by rw [hf,h4];norm_num [nodal]
  have fx : f x = 0 := by rw [hf,show K*nodal x=_ from div_mul_cancel₀ _ hN.ne,sub_self]
  have g1 : g 1 = 0 := by
    unfold g err poly B C L E F c2 c3 c4 c5
    rw [one_rpow];ring
  have g2 : g 2 = 0 := by
    unfold g err poly B C L E F c2 c3 c4 c5
    rw [rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),he];ring
  obtain ⟨y,hy,hz⟩ := D.hermite (err_D A B C L E F d 1) (err_D _ _ _ _ _ _ _ _) (err_D _ _ _ _ _ _ _ _)
    (err_D _ _ _ _ _ _ _ _) (err_D _ _ _ _ _ _ _ _) f1 f2 f4 g1 g2 hx h hx1 hx2 fx
  have hpos : 0 < 1*d*(d-1)*(d-1-1)*(d-1-1-1)*(d-1-1-1-1) :=
    mul_pos (mul_pos (mul_pos zero_lt_one hd) (mul_pos_of_neg_of_neg (by linarith : d-1 < 0)
      (by linarith : d-1-1 < 0))) (mul_pos_of_neg_of_neg (by linarith : d-1-1-1 < 0) (by linarith : d-1-1-1-1 < 0)) |>.trans_eq
        (by ring)
  unfold err poly F at hz
  linarith only [hk,hz,mul_pos hpos (rpow_pos_of_pos hy (d-1-1-1-1-1))]

theorem power_upper (hd : 0 < d) (hu : d < 1) (hx : 0 ≤ x) (hx' : x ≤ 4) :
    x^(1+d) ≤ x*Q (1+d) (2^(1+d)) x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [zero_rpow (by positivity : (1:ℝ)+d ≠ 0)]
  rw [rpow_add h,rpow_one]
  exact mul_le_mul_of_nonneg_left (Q_upper hd hu _ (two_scale d) h hx') hx

end EK.Five
