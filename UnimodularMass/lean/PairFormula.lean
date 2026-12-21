import PairMaximum
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Pairs
open Counting Rays Discrete

theorem det (r : ℕ) (p : Law) :
    (S (matrix r) (fun _ => p)).det = (2*p.variance+1/12)^r := by
  have e : S (matrix r) (fun _ => p) =
      diagonal (fun _ : Fin r => 2*p.variance+1/12) := by
    ext i j
    rw [S,Matrix.add_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := r) (n := r)),Fintype.sum_sum_type]
    simp only [liftA,matrix,extend,Matrix.map_apply,submatrix_apply,Equiv.symm_apply_apply]
    simp [Matrix.one_apply,Matrix.diagonal_apply]
    split <;> ring
  rw [e,det_diagonal]
  simp

theorem formula (r B : ℕ) :
    let z := fun _ : Fin (r+r) => (B:ℝ)/2
    (points (matrix r) (dom r) (target r B)).ncard = (B+1)^r ∧
    z ∈ realFiber (matrix r) (dom r) (target r B) ∧
    IsMaxOn (value (dom r)) (realFiber (matrix r) (dom r) (target r B)) z ∧
    ∃ p : Law, p.p = rayMass 0 1 (B/2) ∧
      joint (fun _ : Fin (r+r) => p) ∈ fixed (dom r) z ∧
      IsMaxOn entropy (fixed (dom r) z) (joint (fun _ : Fin (r+r) => p)) ∧
      entropy (joint (fun _ : Fin (r+r) => p)) = 2*r*g (B/2) ∧
      (S (matrix r) (fun _ => p)).det = (B+(B:ℝ)^2/2+1/12)^r ∧
      (∀ x ∈ points (matrix r) (dom r) (target r B), joint (fun _ => p) x =
        exp (-(2*r*g (B/2)))) := by
  obtain ⟨hz,h,e⟩ := optimum r B
  obtain ⟨p,m,hp,v⟩ := geoFit (t := (B:ℝ)/2) (by positivity)
  have t : compatible (dom r) (fun _ => (B:ℝ)/2) (fun _ => p)
      (fun _ => log ((B/2:ℝ)/(1+B/2))) (fun _ => g (B/2)) := fun _ => hp
  have fin := (exactCount r B).1
  have ne := (Set.ncard_pos fin).mp (by rw [(exactCount r B).2]; positivity)
  refine ⟨(exactCount _ _).2,hz,h,p,m,givesLaw t,maxAt t,
    (maximumValue (givesLaw t) (maxAt t)).symm.trans e,?_,?_⟩
  · rw [det,v]
    ring
  have flat := (anyOptimum (tu r) (fun _ => Or.inr (Or.inl ⟨0,rfl⟩)) fin ne hz h
    (givesLaw t) (maxAt t)).1
  rw [← e]
  exact flat

theorem scaling (r B : ℕ) (hb : 0 < B) :
    ((B:ℝ)/2)^r ≤ √((B+(B:ℝ)^2/2+1/12)^r) ∧
    √((B+(B:ℝ)^2/2+1/12)^r) ≤ (2*B:ℝ)^r ∧
    ((B:ℝ)/2)^(2*r) ≤ exp (2*r*g (B/2)) ∧
    exp (2*r*g (B/2)) ≤ (2*exp 1*B)^(2*r) := by
  have b1 : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have b2 : 0 < (B:ℝ)/2 := by positivity
  let t := (B:ℝ)/2
  have ge : g t = log (1+t) + t*log ((1+t)/t) := by
    rw [g,log_div (by unfold t; positivity) b2.ne']
    ring
  have gt : 0 < t := b2
  have a : 0 ≤ log ((1+t)/t) :=
    log_nonneg ((one_le_div gt).mpr (by linarith))
  have c : t * log ((1+t)/t) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) gt.le) ?_
    exact le_of_eq (by field_simp; ring)
  have d : t ≤ exp (g t) := by
    rw [← log_le_iff_le_exp gt,ge]
    exact (log_le_log gt (by linarith : t ≤ 1+t)).trans (le_add_of_nonneg_right (mul_nonneg gt.le a))
  have e : exp (g t) ≤ 2*exp 1*B := by
    rw [ge,exp_add,exp_log (by positivity)]
    have h : 1 + t ≤ 2*B := by unfold t; linarith
    exact (mul_le_mul h (exp_le_exp.mpr c) (exp_pos _).le (by positivity)).trans_eq (by ring)
  have p : exp (2*r*g (B/2)) = exp (g t)^(2*r) := by
    rw [← exp_nat_mul]
    push_cast
    rfl
  rw [p]
  refine ⟨?_,?_,pow_le_pow_left₀ gt.le d _,pow_le_pow_left₀ (exp_pos _).le e _⟩
  · rw [le_sqrt (by positivity) (by positivity),← pow_mul,mul_comm r, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) r
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm r,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) r
end Mass.Examples.Pairs
