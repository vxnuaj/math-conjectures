import EvenKhintchine.Wallis

noncomputable section
namespace EK.Transition
open Real Set Filter Topology
variable {p q x y : ℝ} {k m : ℕ}

def atom (p : ℝ) (k : ℕ) := peakTerm (blank 1).d p k
def outerLimit (p : ℝ) := area * moving (blank 1).d p
def rayConst := (8*drift+2*area)*(∑' k, seriesDom k)

theorem atom_eq (p : ℝ) (k : ℕ) :
    atom p k = Minor.wt p (center k)*(1-(-1:ℝ)^(k+1)) := by
  simp [atom,peakTerm,peak,blank,cf]

theorem atom_sum (hp : p ∈ Icc (2:ℝ) 3) :
    HasSum (atom p) (moving (blank 1).d p) := (peakSum _ hp).1

theorem atom_bound (hp : 2 ≤ p) (k : ℕ) : |atom p k| ≤ 2 * seriesDom k :=
  peakTerm_bound _ hp k

theorem outerLimit_bounds (hp : p ∈ Icc (2:ℝ) 3) :
    area/48 ≤ outerLimit p ∧ outerLimit p ≤ area/48+area*(3-p)/3 := by
  obtain ⟨_,h1,h2⟩ := peakSum (blank 1).d hp
  rw [blank_cost] at h1 h2
  unfold outerLimit
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 area_pos.le,
    mul_le_mul_of_nonneg_left h2 area_pos.le]

theorem outerLimit_three : outerLimit 3 = area/48 := by
  obtain ⟨h1,h2⟩ := outerLimit_bounds (p:=3) (by norm_num)
  linarith

theorem center_lower (k : ℕ) : (k:ℝ)+1 ≤ center k := by
  unfold center;push_cast;nlinarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) k]

theorem wt_lobe (hp : p ∈ Icc (2:ℝ) 3) (hx : (k:ℝ)+1 ≤ x) (hy : (k:ℝ)+1 ≤ y) :
    |Minor.wt p x-Minor.wt p y| ≤ (4*seriesDom k)*|x-y| := by
  have hk : 1 ≤ (k:ℝ)+1 := by simp
  simp only [Minor.wt,← norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Ici ((k:ℝ)+1)) (f':=fun x : ℝ => (-1-p)*x^(-1-p-1))
    (fun u hu => (hasDerivAt_rpow_const
      (Or.inl (show u ≠ 0 from (zero_lt_one.trans_le (hk.trans hu)).ne'))).hasDerivWithinAt)
    ?_ (convex_Ici _) hy hx
  intro u hu
  have hu' := hk.trans hu
  rw [norm_eq_abs,abs_mul,abs_of_neg (by linarith [hp.1] : -1-p<0),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ u) _)]
  apply mul_le_mul (by linarith [hp.2]) _ (by positivity) (by norm_num)
  exact (rpow_le_rpow_of_exponent_le hu' (by linarith [hp.1] : -1-p-1 ≤ -3/2)).trans (dom_le hu)

theorem jumpCell_uniform (hm : 0 < m) (ho : Odd m) (hp : p ∈ Icc (2:ℝ) 3) (k : ℕ) :
    |jumpCell m k p-J m*atom p k| ≤ (8*seriesDom k/√m)*drift := by
  have h0 := dom_nn k
  refine cell_error hm (by unfold weigh Minor.wt jump;exact
    (show Measurable (fun x : ℝ => x^(-1-p)) by fun_prop).mul (jump_cont m).measurable)
    (by positivity) ?_
  intro u hu
  let v := u-center k
  let G := exp (-((m:ℝ)*v^2)/32)
  have h1 : |cos v^m| ≤ G := (Pattern.cos_power_bound m (lobe_mem hu).2).trans
    (exp_le_exp.mpr (by linarith [show 0 ≤ (m:ℝ)*(u-center k)^2 by positivity]))
  have h2 : |1-phase m k| ≤ 2 := (abs_sub _ _).trans (by rw [phase_abs,abs_one];norm_num)
  have h3 := wt_lobe hp (lobe_mem hu).1 (center_lower k)
  rw [weigh,jump,power_lobe_eq m hu,signed_lobe_eq m k,atom_eq,← phase_odd ho]
  rw [show Minor.wt p u*(cos (u-center k)^m - cos (u-center k)^m*phase m k) -
      cos (u-center k)^m*(Minor.wt p (center k)*(1-phase m k)) =
      (Minor.wt p u - Minor.wt p (center k))*cos (u-center k)^m*(1-phase m k) by ring,
    abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) (by positivity)) h2 (abs_nonneg _)
    (by unfold G;positivity)).trans_eq (by unfold G v;ring)

theorem ray_error (hm : 0 < m) (ho : Odd m) (hp : p ∈ Icc (2:ℝ) 3) :
    |jumpRay m p - outerLimit p| ≤ rayConst/√m := by
  rw [outerLimit,rayConst,mul_div_right_comm,← norm_eq_abs]
  refine ((jump_sum m hp.1).sub ((atom_sum hp).mul_left area)).norm_le_of_bounded
    (dom_sum.hasSum.mul_left _) ?_
  intro k
  have h0 := dom_nn k
  have hs : √m ≤ (m:ℝ) := by
    have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  have he := (J_error hm).trans (div_le_div_of_nonneg_left area_pos.le (by positivity) hs)
  have hh := mul_le_mul he (atom_bound hp.1 k) (abs_nonneg _) (by have := area_pos; positivity)
  rw [← abs_mul] at hh
  rw [norm_eq_abs,show jumpCell m k p - area*atom p k =
    jumpCell m k p - J m*atom p k + (J m-area)*atom p k by ring]
  exact (abs_add_le _ _).trans ((add_le_add (jumpCell_uniform hm ho hp k) hh).trans_eq (by ring))

end EK.Transition
