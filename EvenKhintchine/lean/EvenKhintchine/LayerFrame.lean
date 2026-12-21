import EvenKhintchine.FiveDistance

/-! Spherical coordinates adapted to the part of the positive orthant with
sum of entries at least the sum of the padded diagonal. -/
noncomputable section
namespace EK.Layer
open Real Set Finset Cube Lattice Transition
variable {m : ℕ} {w a : Fin (m+1) → ℝ} {u : ℝ}

structure Frame (w : Fin (m+1) → ℝ) : Prop where
  sum : ∑ i, w i = 1
  sq : ∑ i, w i^2 = 1

def loss (w : Fin (m+1) → ℝ) := 1-∑ i,w i^3
def row (u : ℝ) (w : Fin (m+1) → ℝ) (i : Fin (m+1)) := 1-u*w i
def scale (m : ℕ) (u : ℝ) := √((m:ℝ)+(1-u)^2)
def vec (u : ℝ) (w : Fin (m+1) → ℝ) (i : Fin (m+1)) := row u w i/scale m u
def point (m : ℕ) (i : Fin (m+1)) : ℝ := if i=0 then 1 else 0

theorem point_frame (m : ℕ) : Frame (point m) := by
  constructor <;> simp [point,ite_pow]

theorem point_vec (m : ℕ) (u : ℝ) : vec u (point m) = oneSmall m (1-u) := by
  funext i
  cases i using Fin.cases <;> simp [vec,row,scale,point,oneSmall]

theorem scale_pos (hm : 0 < m) (u : ℝ) : 0 < scale m u := by unfold scale;positivity

theorem scale_sq (m : ℕ) (u : ℝ) : scale m u^2 = m+(1-u)^2 := sq_sqrt (by positivity)

theorem scale_ge (m : ℕ) (u : ℝ) : √(m:ℝ) ≤ scale m u :=
  sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem row_eq (hm : 0 < m) (p u : ℝ) (w : Fin (m+1) → ℝ) :
    moment (row u w) p = (scale m u)^p * moment (vec u w) p := by
  change _ = _ * avg (fun s => |value (vec u w) s|^p)
  rw [← avg_mul]
  apply avg_congr
  intro s
  have hs := scale_pos hm u
  have hh : value (vec u w) s = value (row u w) s/scale m u := by
    simp only [vec,value,div_mul_eq_mul_div,sum_div]
  rw [hh,abs_div,abs_of_pos hs,div_rpow (abs_nonneg _) hs.le,mul_div_cancel₀ _ (by positivity)]

theorem Frame.abs_bound (h : Frame w) (i : Fin (m+1)) : |w i| ≤ 1 := by
  have hh := single_le_sum (s:=univ) (f:=fun i => w i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [h.sq] at hh
  nlinarith [sq_abs (w i)]

theorem Frame.lower (h : Frame w) (i : Fin (m+1)) : 1-w i ≤ m*(1+w i) := by
  have h0 := (le_abs_self _).trans (h.abs_bound i)
  rcases h0.eq_or_lt with h0|h0
  · rw [h0,sub_self];positivity
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun j => w (i.succAbove j)) (fun _ => (1:ℝ))
  have h2 := h.sum
  have h3 := h.sq
  rw [Fin.sum_univ_succAbove _ i] at h2 h3
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    eq_sub_iff_add_eq' |>.mpr h2,eq_sub_iff_add_eq' |>.mpr h3] at h1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h0)
  linarith only [h1]

theorem Frame.max_loss (h : Frame w) : ∃ j, 1-w j ≤ loss w := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ w univ_nonempty
  have hh := sum_le_sum (s:=univ) fun i hi =>
    mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg (w i))
  simp only [← sum_mul,h.sq,one_mul,← pow_succ] at hh
  exact ⟨j,sub_le_sub_left hh _⟩

theorem Frame.loss_nn (h : Frame w) : 0 ≤ loss w := by
  obtain ⟨j,hj⟩ := h.max_loss
  exact (sub_nonneg.mpr ((le_abs_self _).trans (h.abs_bound j))).trans hj

theorem Frame.vertex_abs (h : Frame w) (hm : 0 < m) :
    (∑ i, |w i|^3) + loss w/m ≤ 1 := by
  have hi (i) : 1-w i ≤ m*(1-|w i|) := by
    rcases le_total 0 (w i) with h0|h0
    · rw [abs_of_nonneg h0]
      exact le_mul_of_one_le_left (sub_nonneg.mpr ((le_abs_self _).trans (h.abs_bound i)))
        (by exact_mod_cast hm)
    rw [abs_of_nonpos h0,sub_neg_eq_add];exact h.lower i
  have hi' (i) : w i^2 - w i^3 ≤ m*(w i^2-|w i|^3) := by
    rw [pow_succ |(w i)|,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left (hi i) (sq_nonneg (w i))]
  have ht := sum_le_sum (s:=univ) fun i _ => hi' i
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,h.sq] at ht
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity),mul_comm]
  exact ht

theorem Frame.vec_unit (h : Frame w) (hm : 0 < m) (u : ℝ) :
    ∑ i,vec u w i ^ 2 = 1 := by
  have hh (i) : vec u w i ^ 2 = (1-2*u*w i+u^2*w i^2)/(scale m u)^2 := by
    rw [vec,div_pow,row];ring
  simp only [hh,← sum_div,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,h.sum,h.sq,scale_sq]
  push_cast
  field_simp;ring

theorem Frame.row_sum (h : Frame w) (u : ℝ) : ∑ i,row u w i = (m:ℝ)+1-u := by
  simp [row,sum_sub_distrib,← mul_sum,h.sum]

theorem Frame.row_range (h : Frame w) (hu : u ∈ Icc (0:ℝ) 1) (i) :
    row u w i ∈ Icc (0:ℝ) 2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (h.abs_bound i)
  rw [row,Set.mem_Icc]
  constructor <;> nlinarith [hu.1,hu.2]

theorem choose_scale (hm : 0 < m) (ha : ∑ i,a i^2 = 1) (hs : √(m:ℝ) ≤ ∑ i,a i) :
    ∃ u ∈ Icc (0:ℝ) 1, ((m:ℝ)+1-u)/scale m u = ∑ i,a i := by
  let f := fun x : ℝ => ((m:ℝ)+1-x)/scale m x
  have hc : Continuous f := by
    apply Continuous.div (by fun_prop)
    · unfold scale;fun_prop
    · exact fun x => (scale_pos hm x).ne'
  have h1 : f 1 = √(m:ℝ) := by
    simp only [f,scale,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      add_sub_cancel_right]
    rw [div_eq_iff (by positivity),mul_self_sqrt (by positivity)]
  have ht := sum_mul_sq_le_sq_mul_sq univ a (fun _ => (1:ℝ))
  norm_num [ha] at ht
  have h2 : ∑ i,a i ≤ f 0 := by
    have hh : f 0 = scale m 0 := by
      unfold f;rw [div_eq_iff (scale_pos hm _).ne']
      nlinarith [scale_sq m 0]
    rw [hh];nlinarith [scale_sq m 0,scale_pos hm 0]
  exact intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (∑ i,a i) ∈ Icc (f 1) (f 0) from ⟨by rwa [h1],h2⟩)

theorem frame_at (hm : 0 < m) (ha : ∑ i,a i^2 = 1) (hu : u ∈ Icc (0:ℝ) 1)
    (he : ((m:ℝ)+1-u)/scale m u = ∑ i,a i) :
    ∃ w, Frame w ∧ a = vec u w := by
  have hd := scale_pos hm u
  have h1 : ∑ i, (1-scale m u*a i) = u := by
    rw [sum_sub_distrib,← mul_sum,← he,mul_div_cancel₀ _ hd.ne']
    simp
  have h2 : ∑ i, (1-scale m u*a i)^2 = u^2 := by
    have hh (i) : (1-scale m u*a i)^2 = 1-2*scale m u*a i+(scale m u)^2*a i^2 := by ring
    simp only [hh,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,ha,← he]
    rw [mul_assoc,mul_div_cancel₀ _ hd.ne',scale_sq]
    push_cast;ring
  rcases hu.1.eq_or_lt with rfl|h
  · refine ⟨point m,point_frame m,?_⟩
    funext i
    have ht := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (1-scale m 0*a i))).mp
      (h2.trans (by norm_num)) i (mem_univ i)
    rw [sq_eq_zero_iff,sub_eq_zero] at ht
    rw [vec,row,zero_mul,sub_zero,eq_div_iff hd.ne',ht,mul_comm]
  let w := fun i => (1-scale m u*a i)/u
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · simp only [w,← sum_div,h1,div_self h.ne']
  · simp only [w,div_pow,← sum_div,h2,div_self (by positivity : u^2 ≠ 0)]
  · funext i
    rw [vec,row,eq_div_iff hd.ne']
    unfold w
    rw [mul_div_cancel₀ _ h.ne'];ring

theorem frame_exists (hm : 0 < m) (ha : ∑ i,a i^2 = 1) (hs : √(m:ℝ) ≤ ∑ i,a i) :
    ∃ u ∈ Icc (0:ℝ) 1, ∃ w, Frame w ∧ a = vec u w := by
  obtain ⟨u,hu,he⟩ := choose_scale hm ha hs
  exact ⟨u,hu,frame_at hm ha hu he⟩

end EK.Layer
