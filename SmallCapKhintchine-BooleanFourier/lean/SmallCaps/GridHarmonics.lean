import SmallCaps.GridAverage

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}

def tilt (o : Bool) (t : ℝ) := if o then cos t else 1
def polarity (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def sine (o : Bool) (x t : ℝ) := tilt (!o) t*sin (x*t)/sin t
def magnitude (o : Bool) (x t : ℝ) := (1-tilt o t*cos (x*t))/sin t^2
def color (o : Bool) (j : ℤ) := if o then Odd j else Even j

theorem odd_sine (j : ℕ) : Law (sine true (2*j+1)) 1 := by
  induction j with
  | zero =>
    apply (constant 1).congr _ rfl
    intro t ht
    simp [sine,tilt,(sin_pos ht).ne']
  | succ j ih =>
    have h := integer_cos ((j:ℤ)+1) (by omega)
    apply (ih.add (h.mul 2)).congr _ (by norm_num)
    intro t ht
    have he := sin_sub_sin ((2*((j:ℝ)+1)+1)*t) ((2*j+1)*t)
    rw [show ((2*((j:ℝ)+1)+1)*t+(2*j+1)*t)/2=2*(j+1)*t by ring,
      show ((2*((j:ℝ)+1)+1)*t-(2*j+1)*t)/2=t by ring] at he
    simp only [sine,tilt,Bool.not_true,Bool.false_eq_true,if_false,one_mul]
    push_cast
    have hh := sin_pos ht
    field_simp
    ring_nf at he ⊢; linarith only [he]

theorem even_mag (j : ℕ) : Law (magnitude false (2*j)) (2*j) := by
  induction j with
  | zero => exact (constant 0).congr (fun t _ => by simp [magnitude,tilt]) (by simp)
  | succ j ih =>
    apply (ih.add ((odd_sine j).mul 2)).congr _ (by push_cast; ring)
    intro t ht
    have he := cos_sub_cos (2*(j:ℝ)*t) (2*(j+1)*t)
    rw [show (2*(j:ℝ)*t+2*(j+1)*t)/2=(2*j+1)*t by ring,
      show (2*(j:ℝ)*t-2*(j+1)*t)/2 = -t by ring,sin_neg] at he
    simp only [magnitude,sine,tilt,Bool.not_true,Bool.false_eq_true,if_false,one_mul]
    push_cast
    have hh := sin_pos ht
    field_simp
    ring_nf at he ⊢; linarith only [he]

theorem odd_mag (j : ℕ) : Law (magnitude true (2*j+1)) (2*j+1) := by
  apply (((even_mag j).add (even_mag (j+1))).mul (1/2)).congr _ (by push_cast; ring)
  intro t ht
  have he := cos_add_cos (2*(j:ℝ)*t) (2*(j+1)*t)
  rw [show (2*(j:ℝ)*t+2*(j+1)*t)/2=(2*j+1)*t by ring,
    show (2*(j:ℝ)*t-2*(j+1)*t)/2 = -t by ring,cos_neg] at he
  simp only [magnitude,tilt,Bool.false_eq_true,if_false,if_true,one_mul]
  push_cast
  have hh := sin_pos ht
  field_simp
  ring_nf at he ⊢; linarith only [he]

theorem even_sine (j : ℕ) : Law (sine false (2*(j+1))) 1 := by
  apply (((odd_sine j).add (odd_sine (j+1))).mul (1/2)).congr _ (by norm_num)
  intro t ht
  have he := sin_add_sin ((2*(j:ℝ)+1)*t) ((2*(j+1)+1)*t)
  rw [show ((2*(j:ℝ)+1)*t+(2*(j+1)+1)*t)/2=2*(j+1)*t by ring,
    show ((2*(j:ℝ)+1)*t-(2*(j+1)+1)*t)/2 = -t by ring,cos_neg] at he
  simp only [sine,tilt,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,one_mul]
  push_cast
  have hh := sin_pos ht
  field_simp
  ring_nf at he ⊢; linarith only [he]

end SmallCaps.Grid

