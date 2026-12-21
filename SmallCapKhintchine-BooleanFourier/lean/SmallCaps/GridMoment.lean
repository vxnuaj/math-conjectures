import SmallCaps.GridWallis

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def theta (β : Fin n → ℕ) := H β / size β
def unitGain (o : Bool) (k : ℕ) := √(k:ℝ)*grain o k*k
def baseline (β : Fin n → ℕ) := √(size β:ℝ) * (moment (coeffs β)-QI.mAbs (size β))

theorem law_increment (hp : phaseParity o (lift β)) :
    Law (fun t => tilt o t*(cos t^size β-cubeCos (coeffs β) t)/sin t^2)
      (moment (coeffs β)-QI.mAbs (size β)) := by
  have h := row_magnitude hp
  rw [row_eq] at h
  exact (h.sub (flat_transform (size_parity hp))).congr (fun _ _ => by ring) rfl

theorem integer_comparison (hp : phaseParity o (lift β)) :
    |moment (coeffs β)-QI.mAbs (size β)-H β/12*grain o (size β)| ≤
      500*R β*H β*(3*wall (count β)/(((count β:ℝ)+2)*(count β+4))) := by
  apply ((law_increment hp).sub ((grain_law (size β) o).mul (H β/12))).bound
    ((law_fourth (count β)).mul (500*R β*H β))
  intro t ht
  have hs := sin_pos ht
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  rw [← abs_of_pos (sq_pos_of_pos hs),← abs_mul,abs_of_pos (sq_pos_of_pos hs),
    show (tilt o t*(cos t^size β-cubeCos (coeffs β) t)/sin t^2 -
      H β/12*(tilt o t*sin t^2*cos t^size β))*sin t^2 =
      tilt o t*(cos t^size β-cubeCos (coeffs β) t-H β/12*sin t^4*cos t^size β) by field_simp,
    abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (tilt_abs _ _))
  linarith only [lattice_compare β ht]

theorem wall_scale (hm : (k:ℝ) ≤ 4*m) : √(k:ℝ)*wall m ≤ 2 := by
  have he : √(k:ℝ) ≤ 2*√(m:ℝ) := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; linarith only [hm]⟩
  linarith only [mul_le_mul_of_nonneg_right he (wall_nn m),wall_bound m]

theorem wall_fine (hk : 0 < k) (hm : (k:ℝ) ≤ 2*m) :
    √(k:ℝ)*(3*wall m/(((m:ℝ)+2)*(m+4))) ≤ 24/(k:ℝ)^2 := by
  have he := wall_scale (show (k:ℝ) ≤ 4*m by linarith only [hm,Nat.cast_nonneg (α := ℝ) m])
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (k:ℝ)),
    pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2,Nat.cast_nonneg (α := ℝ) m]

theorem theta_nn (β : Fin n → ℕ) : 0 ≤ theta β := div_nonneg (H_nn β) (Nat.cast_nonneg _)

theorem core_large (hk : 0 < size β) (hu : theta β ≤ 1) : (size β:ℝ) ≤ 2*count β := by
  rw [theta,div_le_iff₀ (by positivity)] at hu
  linarith only [hu,H_ge β,count_eq β,Nat.cast_nonneg (α := ℝ) (size β)]

theorem first_correction (hp : phaseParity o (lift β)) (hk : 0 < size β)
    (hu : theta β ≤ 1) :
    |baseline β - theta β/12*unitGain o (size β)| ≤ 12000*theta β^2 := by
  have h1 := H_nn β
  have h2 := R_nn β
  have h3 := wall_fine hk (core_large hk hu)
  have h4 : R β ≤ H β := by linarith only [H_ge β,h2]
  have h5 := integer_comparison hp
  have he : baseline β - theta β/12*unitGain o (size β) =
      √(size β:ℝ)*(moment (coeffs β)-QI.mAbs (size β)-H β/12*grain o (size β)) := by
    unfold baseline theta unitGain
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply le_trans (mul_le_mul_of_nonneg_left h5 (sqrt_nonneg _))
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  unfold theta
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h4 h1]

end SmallCaps.Grid

