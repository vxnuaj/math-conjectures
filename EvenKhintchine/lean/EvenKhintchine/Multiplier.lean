import EvenKhintchine.QuadraticRows

noncomputable section
namespace EK.Cube
open Finset
variable {n : ℕ} {Y : Signs n → ℝ} {R : Rows n}

def radius (n : ℕ) := 5-8/(n:ℝ)
theorem radius_pos (hn : 2 ≤ n) : 0 < radius n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [radius,sub_pos,div_lt_iff₀ (by positivity)];linarith

private theorem off_energy (i : Fin n) (a : Fin n → ℝ) :
    energy (fun j => if i=j then 0 else a j) = energy a - a i^2 := by
  have h (j) : (if i=j then 0 else a j)^2 = a j^2 - (if i=j then a j^2 else 0) := by
    split <;> simp
  simp only [energy,h,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]

theorem MatrixOf.proj_share (h : MatrixOf Y R) (a : Fin n → ℝ) :
    proj R a ≤ ((n:ℝ)-1)*share R a := by
  have h1 (i : Fin n) : pairing (R i) a ^2 ≤
      ((n:ℝ)-1)*(∑ j,R i j^2 * a j^2) := by
    let x := fun j => if i=j then 0 else (1:ℝ)
    have hx : energy x = (n:ℝ)-1 := by
      rw [show energy x = _ from off_energy i (fun _ => 1)]
      simp [energy]
    have he (j) : x j*(R i j*a j)=R i j*a j := by
      unfold x;split
      · subst j;rw [h.diag];simp
      · simp
    have hh := (mixed_bound x (fun j => R i j*a j)).2
    rw [hx] at hh
    simpa only [pairing,he,energy,mul_pow] using hh
  apply le_trans (sum_le_sum (s:=univ) fun i _ => h1 i)
  rw [← mul_sum,sum_comm]
  have ht (j) : (∑ i,R i j^2 * a j^2) = energy (R j)*a j^2 := by
    rw [← sum_mul]
    exact congrArg (fun z => z * a j^2)
      (sum_congr rfl (fun i _ => congrArg (fun t => t^2) (h.sym i j)))
  simp only [ht,share,le_refl]

theorem MatrixOf.proj_total (h : MatrixOf Y R) (a : Fin n → ℝ) :
    proj R a ≤ 2*avg (fun s => Y s ^2)*energy a-share R a := by
  have h1 (i : Fin n) : pairing (R i) a ^2 ≤ energy (R i)*(energy a-a i^2) := by
    have hh := (mixed_bound (R i) (fun j => if i=j then 0 else a j)).2
    have he (j) : R i j*(if i=j then 0 else a j)=R i j*a j := by
      split
      · subst j;rw [h.diag];simp
      · rfl
    rw [off_energy] at hh
    simpa only [pairing,he] using hh
  apply le_trans (sum_le_sum (s:=univ) fun i _ => h1 i)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.norm,share,le_refl]

theorem Quadratic.product_dim (hy : Quadratic Y) (hn : 2 ≤ n) (a : Fin n → ℝ) :
    avg (fun s => Y s^2 * value a s^2) ≤ radius n * avg (fun s => Y s^2) * energy a := by
  obtain ⟨R,h⟩ := hy.rows
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [h.product,radius]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  have hi : (n:ℝ)*(5-8/n)=5*n-8 := by field_simp
  rw [← mul_assoc,← mul_assoc,hi]
  linarith only [h.proj_share a,
    mul_le_mul_of_nonneg_left (h.proj_total a) (sub_nonneg.mpr hn')]

theorem Quadratic.product (hy : Quadratic Y) (a : Fin n → ℝ) :
    avg (fun s => Y s^2 * value a s^2) ≤ 5*avg (fun s => Y s^2) * energy a := by
  obtain ⟨R,h⟩ := hy.rows
  rw [h.product]
  have hs : 0 ≤ share R a := sum_nonneg (fun i _ => mul_nonneg (energy_nn _) (sq_nonneg _))
  linarith only [h.proj_total a,hs]

end EK.Cube
