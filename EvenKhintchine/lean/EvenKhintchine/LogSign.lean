import EvenKhintchine.LogShape

noncomputable section
namespace EK.Simplex
open Real Set Filter Topology
variable {a t x y r s : ℝ}

def logDiv (t a : ℝ) :=
  ((1+a*t)*log (1+a*t) - (1-a*t)*log (1-a*t))/t

def logSign (a t : ℝ) :=
  (1-t)*((1+a*t)*log (1+a*t)) - (1+t)*((1-a*t)*log (1-a*t)) +
    2*((1-a)*t)*log ((1-a)*t)

theorem logDiv_deriv (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (fun q => divided q x a) (logDiv x a) 1 := by
  have h1 := add_pos zero_lt_one (mul_pos ha.1 hx.1)
  have h2 := right_pos ha hx.2
  have hd := hasDerivAt_id' (1:ℝ)
  convert! ((hd.const_rpow h1).sub (hd.const_rpow h2)).div_const x using 1
  rw [logDiv,rpow_one,rpow_one];ring

theorem concave_logDiv (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (hs : 0 < s) (he : r+s=1) :
    r*logDiv x a+s*logDiv y a ≤ logDiv (r*x+s*y) a := by
  have ht : r*x+s*y ∈ Ioc (0:ℝ) 1 :=
    (convex_Ioc ..) hx hy hr.le hs.le he
  have h1 := ((logDiv_deriv ha hx).const_mul r).add ((logDiv_deriv ha hy).const_mul s)
  have h2 := logDiv_deriv ha ht
  apply le_of_tendsto_of_tendsto h1.tendsto_slope_zero_right h2.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with b hb hb'
  change 0 < b at hb
  change b < 1 at hb'
  have h0 (z : ℝ) (hz : 0 < z) : divided 1 z a = 2*a := by
    rw [divided,rpow_one,rpow_one];field_simp;ring
  simp only [smul_eq_mul,Pi.add_apply,h0 x hx.1,h0 y hy.1,h0 _ ht.1]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
  linarith only [concave_divided (by linarith : 1 < 1+b) (by linarith) ha hx hy hr hs he,
    congrArg (fun z => z*(2*a)) he]

theorem concave_logSign (ha : a ∈ Ioo (0:ℝ) 1) :
    StrictConcaveOn ℝ (Ioc (0:ℝ) 1) (fun t => logSign a t/t) := by
  have he' (t : ℝ) (ht : 0 < t) : logSign a t/t = logDiv t a -
      ((1+a*t)*log (1+a*t)+(1-a*t)*log (1-a*t)) +
        2*(1-a)*(log (1-a) + log t) := by
    rw [logSign,logDiv,log_mul (sub_pos.mpr ha.2).ne' ht.ne']
    field_simp;ring
  refine ⟨convex_Ioc ..,?_⟩
  intro x hx y hy hxy r s hr hs he
  have h1 := concave_logDiv ha hx hy hr hs he
  have h2 := convexOn_mul_log.2 (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hx.1.le)))
    (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hy.1.le))) hr.le hs.le he
  have h3 := convexOn_mul_log.2 (mem_Ici.mpr (right_pos ha hx.2).le)
    (mem_Ici.mpr (right_pos ha hy.2).le) hr.le hs.le he
  have h4 := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hy.1) hxy hr hs he
  simp only [smul_eq_mul] at h2 h3 h4 ⊢
  rw [he' x hx.1,he' y hy.1,he' _ (add_pos (mul_pos hr hx.1) (mul_pos hs hy.1)),
    (combo he x y (a:=a)).1,(combo he x y (a:=a)).2]
  linarith only [h1,h2,h3,mul_lt_mul_of_pos_left h4 (sub_pos.mpr ha.2),
    congrArg (fun z => z*((1-a)*log (1-a))) he]

theorem logSign_after (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : logSign a x = 0) (hy : y ∈ Ioo x 1) :
    0 < logSign a y := by
  let r := (1-y)/(1-x)
  let s := (y-x)/(1-x)
  have hr : 0 < r := div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)
  have hs : 0 < s := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hx.2)
  have h0 := sub_pos.mpr hx.2
  have h1 : r+s=1 := by unfold r s;field_simp;ring
  have h2 : r*x+s*1=y := by unfold r s;field_simp;ring
  have hh := (concave_logSign ha).2 (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1,hx.2.le⟩)
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) hx.2.ne hr hs h1
  have h3 : logSign a 1 = 0 := by rw [logSign,mul_one,mul_one];ring
  simp only [smul_eq_mul,he,h3,zero_div,mul_zero,add_zero,h2] at hh
  rwa [lt_div_iff₀ (hx.1.trans hy.1),zero_mul] at hh

end EK.Simplex
