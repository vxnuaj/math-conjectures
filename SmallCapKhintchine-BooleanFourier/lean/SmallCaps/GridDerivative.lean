import SmallCaps.GridSign

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def amp (β : Fin n → ℕ) (e : Vec n) := ∑ i ∈ rest β, |e i| *(β i:ℝ)^3

theorem amp_bound (β : Fin n → ℕ) (e : Vec n) :
    amp β e ≤ √(normSq e)*H β := by
  have h0 := H_nn β
  have h1 := R_nn β
  have h2 := QI.nn e
  have h3 : (∑ i ∈ rest β, |e i|^2) ≤ normSq e := by
    simp only [sq_abs,normSq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h4 : (∑ i ∈ rest β, ((β i:ℝ)^3)^2) ≤ H β^2 := by
    apply le_trans _ (show 2*R β*excess β (rest β) ≤ H β^2 by
      rw [H_rest]
      linarith only [mul_le_mul_of_nonneg_right (H_ge β) h0,mul_nonneg h1 h0])
    rw [excess,mul_sum]
    apply sum_le_sum
    intro i hi
    have hx : (β i:ℝ)^4 ≤ 2*charge (β i) := by
      have := charge_ge (rest_mem.mp hi)
      unfold charge at *
      linarith only [this,sq_nonneg (β i:ℝ)]
    linarith only [mul_le_mul (R_member hi) hx (by positivity) h1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt h2]
  exact (sum_mul_sq_le_sq_mul_sq (rest β) (fun i => |e i|) (fun i => (β i:ℝ)^3)).trans
    (mul_le_mul h3 h4 (by positivity) h2)

theorem orth_reduce (he : QI.orth (coeffs β) e) (ht : t ∈ arc) :
    E (fun x => sin (lin (coeffs β) x*t)*lin e x) =
      ∑ i ∈ rest β, e i*signedTerm β i t := by
  have ho : ∑ i, e i*(β i:ℝ) = 0 := by
    simpa only [QI.orth,coeffs,mul_comm _ (e _)] using he
  have h1 : (∑ i ∈ core β, e i*signedTerm β i t)=0 :=
    sum_eq_zero fun i hi => by rw [term_zero hi ht,mul_zero]
  rw [← zero_add (∑ i ∈ rest β, _),← h1,rest,sum_add_sum_compl,support_identity]
  simp_rw [sine_coeff,signedTerm,mul_sub,sum_sub_distrib]
  rw [show ∑ i, e i*(β i*(sin t*cubeCos (coeffs β) t/cos t)) =
    (∑ i, e i*(β i:ℝ))*(sin t*cubeCos (coeffs β) t/cos t) by simp_rw [sum_mul,mul_assoc],
    ho,zero_mul,sub_zero]
  rfl

def linShift (β : Fin n → ℕ) (e : Vec n) :=
  E (fun x => polarity (lin (coeffs β) x)*lin e x)

theorem derivative (hp : phaseParity o (lift β)) (hk : 1 ≤ count β)
    (he : QI.orth (coeffs β) e) :
    |linShift β e| ≤ 12*(√(normSq e)*H β)*(wall (count β-1)/(((count β-1:ℕ):ℝ)+2)) := by
  have h := polarity_row hp (lin e)
  rw [row_eq] at h
  apply h.bound ((law_second (count β-1)).mul (12*(√(normSq e)*H β)))
  intro t ht
  rw [orth_reduce he ht,abs_div,abs_mul,abs_of_pos (sin_pos ht),div_le_iff₀ (sin_pos ht)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (tilt_abs _ _))
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h1 := sin_pos ht
  have h2 := cos_pos ht
  apply le_trans _ (show amp β e*(12*sin t^3*cos t^(count β-1)) ≤ _ by
    linarith only [mul_le_mul_of_nonneg_right (amp_bound β e)
      (show 0 ≤ 12*sin t^3*cos t^(count β-1) by positivity)])
  rw [amp,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (term_bound hk hi ht) (abs_nonneg (e i))]


theorem wallslope (hk : 4 ≤ k) (hc : (k:ℝ) ≤ 2*m) :
    √(k:ℝ)*(wall (m-1)/(((m-1:ℕ):ℝ)+2)) ≤ 4/(k:ℝ) := by
  have hh : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith only [hh,hc])
  have he := wall_scale (show (k:ℝ) ≤ 4*((m-1:ℕ):ℝ) by
    rw [Nat.cast_sub hm,Nat.cast_one]
    linarith only [hh,hc])
  have hp : 0 < (k:ℝ) := by linarith only [hh]
  field_simp
  rw [Nat.cast_sub hm,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right he hp.le,hc]

theorem shift_bound (hp : phaseParity o (lift β)) (hk : 4 ≤ size β)
    (hu : theta β ≤ 1) (he : QI.orth (coeffs β) e) :
    √(size β:ℝ)*|linShift β e| ≤ 48*√(normSq e)*theta β := by
  have hm := core_large (by omega) hu
  have hc : 1 ≤ count β := by
    have hh : (4:ℝ) ≤ size β := by exact_mod_cast hk
    exact_mod_cast (show (1:ℝ) ≤ count β by linarith only [hh,hm])
  have hh := H_nn β
  apply le_trans (mul_le_mul_of_nonneg_left (derivative hp hc he) (sqrt_nonneg _))
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (wallslope hk hm) (by positivity))
  unfold theta
  exact le_of_eq (by ring)

end SmallCaps.Grid

