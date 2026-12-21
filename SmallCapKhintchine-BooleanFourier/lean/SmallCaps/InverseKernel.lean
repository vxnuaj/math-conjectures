import SmallCaps.InverseModulation
import SmallCaps.SaddlePhase

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def mirror (o : Bool) (t : ℝ) := if o then 1 else cos t
def kernel (o : Bool) (t : ℝ) := pairWeight t*mirror o t
def density (o : Bool) (t : ℝ) :=
  if o then pairDensity t else pairDensity t*cos t + (π-t)

theorem mirror_cont (o : Bool) : Continuous (mirror o) := by
  cases o
  · exact continuous_cos
  exact continuous_const

theorem mirror_pi (o : Bool) : mirror o π = -sign o := by
  cases o <;> simp [mirror,sign]

theorem kernel_deriv (o : Bool) (ht : t ∈ Set.Ioo 0 π) :
    HasDerivAt (kernel o) (-density o t) t := by
  cases o
  · have he := (pairWeight_deriv ht).fun_mul (hasDerivAt_cos t)
    convert he using 1 <;> try rfl
    simp only [density,Bool.false_eq_true,if_false,pairWeight]
    have := sin_pos_of_mem_Ioo ht
    field_simp
    ring
  rw [show kernel true = pairWeight by ext; simp [kernel,mirror]]
  exact pairWeight_deriv ht

theorem pair_small (ht : 0 < t) (hu : t ≤ π/2) : |pairDensity t| * t^2 ≤ 20 := by
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hl := arc_bound ht.le hu
  rw [abs_of_pos hs] at hl
  have h : |sin t + (π-t)*cos t| ≤ 5 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hs,abs_of_nonneg (by linarith : 0 ≤ π-t)]
    linarith only [sin_le_one t,mul_le_of_le_one_right (by linarith : 0 ≤ π-t)
      (abs_cos_le_one t),ht,pi_lt_four]
  rw [pairDensity,abs_div,abs_of_pos (sq_pos_of_pos hs),div_mul_eq_mul_div,
    div_le_iff₀ (sq_pos_of_pos hs)]
  linarith only [mul_le_mul h (pow_le_pow_left₀ ht.le hl 2) (sq_nonneg _) (by norm_num)]

theorem pair_large (ht : π/2 ≤ t) (hu : t < π) : |pairDensity t| ≤ 2*(π-t) := by
  let v := π-t
  have hp : 0 < v := sub_pos.mpr hu
  have hl : v ≤ π/2 := by unfold v; linarith
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith)
  have he : pairDensity t = (sin v-v*cos v)/sin v^2 := by
    unfold pairDensity v
    rw [sin_pi_sub,cos_pi_sub]
    ring
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hs),div_le_iff₀ (sq_pos_of_pos hs)]
  have hh := Tilt.sin_cos_cubic v
  have h1 := arc_bound hp.le hl
  rw [abs_of_pos hp] at hh
  rw [abs_of_pos hs] at h1
  change _ ≤ 2*v*sin v^2
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h1 2) hp.le,
    pow_pos hp 3]

theorem density_est (o : Bool) (ht : t ≤ π) :
    |density o t| ≤ |pairDensity t| + (π-t) := by
  cases o
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)) _
  exact le_add_of_nonneg_right (sub_nonneg.mpr ht)

theorem density_low (o : Bool) (ht : 0 < t) (hu : t ≤ 1/2) :
    |density o t| * t^2 ≤ 24 := by
  have hh : t ≤ π/2 := by linarith [pi_gt_three]
  linarith only [pair_small ht hh,mul_le_mul_of_nonneg_right
    (density_est o (by linarith : t ≤ π)) (sq_nonneg t),
    mul_le_mul (by linarith [pi_lt_four] : π-t ≤ 4)
      (pow_le_one₀ ht.le (by linarith : t ≤ 1) (n := 2)) (sq_nonneg _) (by norm_num)]

theorem density_high (o : Bool) (ht : 1/2 ≤ t) (hu : t < π) :
    |density o t| ≤ 81*(π-t) := by
  rcases le_total t (π/2) with h|h
  · have he : 1/4 ≤ t^2 := by nlinarith
    linarith only [pair_small (by linarith) h,mul_le_mul_of_nonneg_left he
      (abs_nonneg (pairDensity t)),density_est o hu.le,h,pi_gt_three]
  linarith only [pair_large h hu,density_est o hu.le,hu]


def speed (B t : ℝ) := 1000000000000*B*(bump (t/B)+bump ((π-t)/B))

theorem weighted {g : Vec k} (o : Bool) (H : Row d B) (G : Row g B)
    (ht : t ∈ Set.Ioo 0 π) :
    |density o t*(cubeCos d t - cubeCos g t)| ≤ speed B t := by
  have hp := H.pos
  have h1 := mul_pos hp (bump_pos (t/B))
  have h2 := mul_pos hp (bump_pos ((π-t)/B))
  rw [abs_mul]
  unfold speed
  rcases le_total t (1/2) with h|h
  · have hh := H.compare G (by rw [abs_of_pos ht.1]; exact h)
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hh (abs_nonneg (density o t)),
      mul_le_mul_of_nonneg_right (density_low o ht.1 h) h1.le]
  have hh := H.edge_weighted (w := 0) (by simp [normSq]) h ht.2.le
  have he := G.edge_weighted (w := 0) (by simp [normSq]) h ht.2.le
  rw [shifted_zero] at hh he
  linarith only [h1,h2,hh,he,mul_le_mul (density_high o h ht.2)
    (abs_sub (cubeCos d t) (cubeCos g t)) (abs_nonneg _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2.le))]

end SmallCaps.QI

