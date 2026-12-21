import EvenKhintchine.LatticeBase

noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory intervalIntegral
variable {k q t a b : ℝ}

def V (t : ℝ) := t/12 - t^3/6 + t^3*|t|/12

theorem V_cont : Continuous V := by unfold V;fun_prop

theorem V_neg (t : ℝ) : V (-t) = -V t := by rw [V,V,abs_neg];ring

theorem V_half (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ V t ∧ V t ≤ 1/24 := by
  have h1 := ht.1
  have h2 := ht.2
  rw [V,abs_of_nonneg h1]
  have h3 : 0 ≤ t*(1-t)*(1+t-t^2) := mul_nonneg (mul_nonneg h1 (by linarith)) (by nlinarith)
  have h4 := mul_nonneg (by positivity : 0 ≤ t^3) (sub_nonneg.mpr h2)
  have h5 : 0 ≤ (1+2*t)*(2*t-1)^2 := by positivity
  constructor
  · linarith only [h3]
  · nlinarith only [h4,h5,sq_nonneg (2*t-1)]

theorem V_bound (ht : t ∈ Icc (-1:ℝ) 1) : -(1/24) ≤ V t := by
  rcases le_total 0 t with h|h
  · linarith only [(V_half ⟨h,ht.2⟩).1]
  have hh := (V_half (t:=-t) ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩).2
  rw [V_neg] at hh
  linarith

theorem V_zero : (∫ t in (-1:ℝ)..1, V t) = 0 := by
  have hh := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) V
  simp only [neg_neg,V_neg,intervalIntegral.integral_neg] at hh
  linarith

theorem cell_pos (hk : 2 ≤ k) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < k+t := by
  linarith [ht.1]

theorem cell_pow_cont (hk : 2 ≤ k) (p : ℝ) :
    ContinuousOn (fun t => (k+t)^p) (Icc (-1:ℝ) 1) := by
  exact (show ContinuousOn (fun t => k+t) (Icc (-1:ℝ) 1) by fun_prop).rpow_const
    (fun _ ht => Or.inl (cell_pos hk ht).ne')

theorem cell_int {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono (Icc_subset_Icc ha hb)

def remainder (q k : ℝ) := ∫ t in (-1:ℝ)..1, V t * (k+t)^(q-3)
def R (q k : ℝ) := (1-q)*(2-q) * remainder q k

theorem rem_cont (hk : 2 ≤ k) (q : ℝ) :
    ContinuousOn (fun t => V t * (k+t)^(q-3)) (Icc (-1:ℝ) 1) :=
  V_cont.continuousOn.mul (cell_pow_cont hk _)

theorem remainder_nonpos (hk : 2 ≤ k) (hq : q ≤ 1) : remainder q k ≤ 0 := by
  have hi := cell_int (rem_cont hk q) le_rfl le_rfl (by norm_num)
  have hh := (V_cont.intervalIntegrable (-1) 1 (μ:=volume)).mul_const (k^(q-3))
  have he : (∫ t in (-1:ℝ)..1, V t*k^(q-3)) = 0 := by
    rw [intervalIntegral.integral_mul_const,V_zero,zero_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1) hi hh
  intro t ht
  rcases le_total 0 t with h|h
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by linarith)) (V_half ⟨h,ht.2⟩).1
  have h1 := (V_half (t:=-t) ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩).1
  rw [V_neg] at h1
  exact mul_le_mul_of_nonpos_left (rpow_le_rpow_of_nonpos (cell_pos hk ht)
    (by linarith) (by linarith)) (by linarith)

theorem R_nonpos (hk : 2 ≤ k) (hq : q ≤ 1) : R q k ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
    (remainder_nonpos hk hq)

end EK.Lattice
