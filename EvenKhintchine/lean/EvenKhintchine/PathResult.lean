import EvenKhintchine.PathStability

/-! The entire path from a padded diagonal to a flat vector. -/
noncomputable section
namespace EK.Lattice
open Real Set Finset Cube Filter Topology
variable {m : ℕ} {p t : ℝ}

def oneSmall (m : ℕ) (t : ℝ) : Fin (m+1) → ℝ :=
  fun i => (Fin.cons t (fun _ : Fin m => (1:ℝ)) : Fin (m+1) → ℝ) i/√((m:ℝ)+t^2)

theorem oneSmall_unit (hm : 0 < m) (t : ℝ) : ∑ i,oneSmall m t i ^ 2 = 1 := by
  simp only [oneSmall,div_pow,sq_sqrt (show 0 ≤ (m:ℝ)+t^2 by positivity),← sum_div,
    Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_pow,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  rw [add_comm,div_self (by positivity)]

theorem oneSmall_moment (m : ℕ) (p t : ℝ) : moment (oneSmall m t) p = path m p t := by
  let d := (m:ℝ)+t^2
  have h0 : 0 ≤ d := by unfold d;positivity
  have h (s : Signs m) (b : Bool) :
      |value (oneSmall m t) (Fin.cons b s)|^p = |walk s + t*sign b|^p/d^(p/2) := by
    have hh : value (oneSmall m t) (Fin.cons b s) = (walk s+t*sign b)/√d := by
      simp only [value,oneSmall,div_mul_eq_mul_div,← sum_div,Fin.sum_univ_succ,Fin.cons_zero,
        Fin.cons_succ,one_mul,walk,d,add_comm]
    rw [hh,abs_div,abs_of_nonneg (sqrt_nonneg _),div_rpow (abs_nonneg _) (sqrt_nonneg d),
      sqrt_eq_rpow,← rpow_mul h0,show (1:ℝ)/2*p=p/2 by ring]
  change avg (fun s => |value (oneSmall m t) s|^p) = _
  rw [avg_step,path,raised]
  change _ = _ / d^(p/2)
  rw [div_eq_mul_inv _ (d^(p/2)),← avg_mul']
  apply avg_congr
  intro s
  rw [h,h]
  simp only [sign,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,← sub_eq_add_neg]
  ring

theorem branch_log {a : Fin (m+1) → ℝ} (hm : 0 < m) (ha : ∑ i,a i^2=1) (c d : ℝ)
    (h : ∀ p : ℝ, 2 < p → p < 3 →
      moment a p ≤ max (moment (flat m) p-(p-2)*c) (moment (flat (m+1)) p-(p-2)*d)) :
    entropy a ≤ max (entropy (flat m) - c) (entropy (flat (m+1)) - d) := by
  have hd (j : ℕ) (b : ℝ) :=
    (deriv_moment (flat j)).sub (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const b)
  simp only [one_mul] at hd
  apply le_of_tendsto_of_tendsto (deriv_moment a).tendsto_slope_zero_right
    ((hd m c).tendsto_slope_zero_right.max (hd (m+1) d).tendsto_slope_zero_right)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with q hq hu
  change 0 < q at hq
  change q < 1 at hu
  simp only [smul_eq_mul,Pi.sub_apply,sub_self,zero_mul,sub_zero,second,ha,
    flat_unit hm,flat_unit (by omega : 0 < m+1)]
  rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hq.le),max_sub_sub_right]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (h (2+q) (by linarith) (by linarith)) le_rfl) (by positivity)

/-- Branchwise stability, including the logarithmic endpoint. -/
theorem oneSmall_bounds (he : Even m) (hm : 2 ≤ m) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let c := t^2/(40000*(m:ℝ)^2)
    let d := (1-t)^2/(40000*(m:ℝ)^2)
    (∀ p : ℝ, 2 < p → p < 3 → moment (oneSmall m t) p ≤
      max (moment (flat m) p-(p-2)*c) (moment (flat (m+1)) p-(p-2)*d)) ∧
      entropy (oneSmall m t) + c ≤ entropy (flat m) := by
  dsimp
  have hs (p : ℝ) (hp : 2 < p) (hu : p < 3) := (oneSmall_moment m p t).trans_le
    (path_stability he hm hp hu ht)
  refine ⟨hs,?_⟩
  have h := branch_log (by omega : 0 < m) (oneSmall_unit (by omega) t) _ _ hs
  have h1 := off_lower he (by omega) zero_lt_one le_rfl
  simp only [rpow_one,off_first he] at h1
  have h2 := one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m)
    (by norm_num : (0:ℝ) ≤ 1/2)
  have h3 : t^2/(40000*(m:ℝ)^2) ≤ atZero m/(100*m) := by
    field_simp
    nlinarith [ht.1,ht.2]
  apply le_sub_iff_add_le.mp
  exact le_trans h (max_le le_rfl (by
    linarith only [entropy_separation hm he,h3,
      show 0 ≤ (1-t)^2/(40000*(m:ℝ)^2) by positivity]))

end EK.Lattice
