import EvenKhintchine.RayBounds

noncomputable section
namespace EK.Transition
open MeasureTheory Real Set
variable {m l j : ℕ} {t z p : ℝ}

private theorem step_power (ht : t ∈ Icc (0:ℝ) 1) (r : ℕ) :
    r*t^r*(1-t) ≤ (1:ℝ) := by
  have h : (r:ℝ) * t^r ≤ ∑ i ∈ Finset.range r,t^i := by
    simpa using Finset.sum_le_sum (s:=Finset.range r) fun i hi =>
      pow_le_pow_of_le_one ht.1 ht.2 (Finset.mem_range.mp hi).le
  have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)
  rw [geom_sum_mul_neg] at hh
  linarith only [hh,pow_nonneg ht.1 r]

theorem power_deficit (hm : 8 ≤ m) (h1 : m ≤ 2*l) (h2 : l ≤ m) (ht : t ∈ Icc (0:ℝ) 1) :
    |t^l - t^m| ≤ (8*((m:ℝ)-l)/m)*t^(m/4) := by
  let r := m/4
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : (m:ℝ) ≤ 8*r := by exact_mod_cast (show m ≤ 8*r by unfold r; omega)
  have h := step_power ht r
  have hh : (m:ℝ)*t^r*(1-t) ≤ 8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (pow_nonneg ht.1 _))
      (sub_nonneg.mpr ht.2)).trans (by linarith only [h])
  have hu : 1-t^(m-l) ≤ ((m:ℝ)-l)*(1-t) := by
    have hh' := one_add_mul_le_pow (show -2 ≤ t-1 by linarith [ht.1]) (m-l)
    rw [Nat.cast_sub h2,show 1+(t-1)=t by ring] at hh'
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one ht.1 ht.2 h2)),
    show t^l - t^m = t^l*(1-t^(m-l)) by rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le h2]]
  have hle := pow_le_pow_of_le_one ht.1 ht.2 (by unfold r;omega : r+r ≤ l)
  rw [pow_add] at hle
  refine (mul_le_mul hle hu (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg ht.1 _))).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hm']
  have hj := mul_le_mul_of_nonneg_right hh (mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr h2)) (pow_nonneg ht.1 r))
  change _ ≤ 8*((m:ℝ)-l)*t^r
  linarith only [hj]

theorem outer_exponent (hm : 8 ≤ m) (h1 : m ≤ 2*l) (h2 : l ≤ m)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hp : 2 ≤ p) (j : ℕ) :
    |outer m j p (power l z) - outer m j p (power m z)| ≤
      (8*((m:ℝ)-l)/m)*budget := by
  have hi (n : ℕ) := weigh_int (p:=p) j (by linarith) (power_cont n z).measurable (power_le n z)
  unfold outer ray
  rw [← mul_sub,← integral_sub (hi l) (hi m)]
  have hh : 0 ≤ 8*((m:ℝ)-l)/m := by
    have : (l:ℝ) ≤ m := by exact_mod_cast h2
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  refine (packed_power (by omega : m ≤ 9*(m/4)) (by omega) hz).ray_le
    ((hi l).integrable.sub (hi m).integrable) hh ?_
  intro x hx
  have h := (edge_one _).trans hx.le
  have hx' : 0 < x := by linarith
  simp only [weigh,← mul_sub,abs_mul,power]
  rw [abs_of_pos (show 0 < Minor.wt p x from rpow_pos_of_pos hx' _),
    abs_of_nonneg (by positivity : 0 ≤ |cos (z*x)|^(m/4))]
  have hu := power_deficit hm h1 h2 ⟨abs_nonneg (cos (z*x)),abs_cos_le_one _⟩
  exact (mul_le_mul (wt_dom hp h) hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem zpower_diff (hp : p ∈ Icc (2:ℝ) 3) (hz : z ∈ Icc (1/2:ℝ) 2) :
    |z^p - 1 - p*(z-1)| ≤ 9*(z-1)^2 := by
  have h0 : 0 < z := by linarith [hz.1]
  let s := Icc (min 1 z) (max 1 z)
  have h1 : (1:ℝ) ∈ s := ⟨min_le_left ..,le_max_left ..⟩
  have hz' : z ∈ s := ⟨min_le_right ..,le_max_right ..⟩
  have h (x : ℝ) (hx : x ∈ s) : 0 < x ∧ |x-1| ≤ |z-1| ∧ x ≤ 2 := by
    obtain ⟨hl,hu⟩ := hx
    rcases le_total 1 z with h|h
    · rw [min_eq_left h] at hl;rw [max_eq_right h] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hl)]
      exact ⟨by linarith,by linarith,hu.trans hz.2⟩
    rw [min_eq_right h] at hl;rw [max_eq_left h] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hu)]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hb (x) (hx : x ∈ s) : ‖p*x^(p-1)-p‖ ≤ 9 * |z-1| := by
    obtain ⟨h0',hl,hu⟩ := h x hx
    have hs : |x^(p-1)-1| ≤ |x^2-1| := by
      rcases le_total 1 x with hx'|hx'
      · have hq := rpow_le_rpow_of_exponent_le hx' (show p-1 ≤ 2 by linarith [hp.2])
        rw [rpow_two] at hq
        rw [abs_of_nonneg (sub_nonneg.mpr (one_le_rpow hx' (by linarith [hp.1])))]
        linarith [le_abs_self (x^2-1)]
      have hq := rpow_le_rpow_of_exponent_ge h0' hx' (show p-1 ≤ 2 by linarith [hp.2])
      rw [rpow_two] at hq
      rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_one h0'.le hx' (by linarith [hp.1])))]
      linarith [neg_le_abs (x^2-1)]
    rw [show x^2-1=(x+1)*(x-1) by ring,abs_mul,abs_of_pos (by linarith : 0 < x+1)] at hs
    rw [norm_eq_abs,show p*x^(p-1)-p=p*(x^(p-1)-1) by ring,abs_mul,
      abs_of_pos (by linarith [hp.1] : 0 < p)]
    exact (mul_le_mul hp.2 (hs.trans (mul_le_mul (by linarith : x+1 ≤ 3) hl
      (abs_nonneg _) (by norm_num))) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hd (x : ℝ) (hx : x ∈ s) :
      HasDerivWithinAt (fun t => t^p - p*t) (p*x^(p-1)-p) s x := by
    simpa only [mul_one] using ((hasDerivAt_rpow_const (p:=p) (Or.inl (h x hx).1.ne')).fun_sub
      ((hasDerivAt_id' x).const_mul p)).hasDerivWithinAt (s:=s)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc ..) h1 hz'
  rw [norm_eq_abs,norm_eq_abs,one_rpow,mul_assoc,← sq,sq_abs] at hh
  convert! hh using 2
  ring

private theorem edge_power {b x : ℝ} (hm : 8 ≤ m) (ht : |z-1| ≤ 1/16)
    (hp : 2 ≤ p) (hb : cos b = 0) (hx : 1 ≤ x) (hc : |x-b| ≤ 6 * |z-1|) :
    |√m * weigh p (power m 1) x| ≤ 144*(z-1)^2 := by
  have hcos := abs_cos_sub_cos_le x b
  rw [hb,sub_zero] at hcos
  let t := |cos x|
  have h1 : 0 ≤ t := abs_nonneg _
  have h2 : t ≤ 1/2 := by unfold t;linarith
  have h3 : t^2 ≤ 36*(z-1)^2 := by
    have h := pow_le_pow_left₀ h1 (hcos.trans hc) 2
    rw [mul_pow,sq_abs (z-1)] at h
    linarith only [h]
  have hs : √m ≤ (m:ℝ) := by
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    rw [sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  have h4 : √m*t^(m-2) ≤ 4 := by
    have h := step_power ⟨h1,by linarith⟩ (m-2)
    have hq : √m ≤ 4*↑(m-2:ℕ)*(1-t) := by
      have hh : (m:ℝ) ≤ 2*↑(m-2:ℕ) := by exact_mod_cast (show m ≤ 2*(m-2) by omega)
      nlinarith [Nat.cast_nonneg (α:=ℝ) (m-2)]
    linarith only [h,mul_le_mul_of_nonneg_right hq (pow_nonneg h1 (m-2))]
  have hx' : 0 < x := by linarith
  have hu : Minor.wt p x ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hn : 0 ≤ Minor.wt p x := rpow_nonneg hx'.le _
  rw [weigh,power,one_mul,mul_left_comm,abs_of_nonneg (by positivity :
    0 ≤ Minor.wt p x*(√m * |cos x|^m))]
  refine (mul_le_of_le_one_left (by positivity) hu).trans ?_
  change √m*t^m ≤ _
  rw [show t^m = t^(m-2)*t^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)],← mul_assoc]
  exact (mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem cut_diff {b c d : ℝ} (hm : 8 ≤ m) (ht : |z-1| ≤ 1/16)
    (hp : 2 ≤ p) (hb : cos b = 0) (hc : 1 ≤ c) (hd : c ≤ d)
    (hs : d-c ≤ 1) (hg : ∀ x ∈ Ioc c d, |x-b| ≤ 6 * |z-1|) :
    |√m * ((∫ x in Ioi c, weigh p (power m 1) x) -
           (∫ x in Ioi d, weigh p (power m 1) x))| ≤ 144*(z-1)^2 := by
  have hi : IntegrableOn (weigh p (power m 1)) (Ioi c) := by
    have ht := integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1) (by linarith : 0 < c)
    have hm' := (power_cont m 1).measurable
    apply ht.integrable.mono' (by unfold weigh Minor.wt;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := by change c < x at hx;linarith
    rw [weigh,norm_eq_abs,abs_mul,Minor.wt,abs_of_pos (rpow_pos_of_pos hx' _)]
    exact mul_le_of_le_one_right (by positivity) (power_le ..)
  have hh := setIntegral_union (Ioc_disjoint_Ioi_same (a:=c) (b:=d)) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hd))
  rw [Ioc_union_Ioi_eq_Ioi hd] at hh
  rw [hh,add_sub_cancel_right,← integral_const_mul,← norm_eq_abs]
  have hi' := (integrableOn_const (s:=Ioc c d) (μ:=volume) (C:=144*(z-1)^2)
    (by simp))
  refine (norm_integral_le_of_norm_le hi' ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_eq_abs]
    exact edge_power hm ht hp hb (hc.trans hx.1.le) (hg x hx)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hd]
    exact mul_le_of_le_one_left (by positivity) hs

private theorem shift_bound (hm : 8 ≤ m) (ht : |z-1| ≤ 1/16)
    (hp : p ∈ Icc (2:ℝ) 3) (hj : j ≤ 1) :
    |outer m j p (power m z) - z^p*outer m j p (power m 1)| ≤ 1152*(z-1)^2 := by
  let b := edge j
  have h1 : 3/2 ≤ b := by unfold b edge; nlinarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) j]
  have h2 : b ≤ 6 := by
    have : (j:ℝ) ≤ 1 := by exact_mod_cast hj
    unfold b edge; nlinarith [pi_lt_four,pi_pos]
  have h0 : cos b = 0 := by unfold b edge;rw [cos_add_pi_div_two,sin_nat_mul_pi,neg_zero]
  have ht' := abs_le.mp ht
  have hz : 0 < z := by linarith
  have h3 : |z*b-b| ≤ 6 * |z-1| := by
    rw [show z*b-b=b*(z-1) by ring,abs_mul,abs_of_pos (by linarith : 0 < b)]
    gcongr
  have h4 : 1 ≤ z*b := by nlinarith
  let g := weigh p (power m 1)
  have hs : |√m * ((∫ x in Ioi (z*b), g x) - (∫ x in Ioi b, g x))| ≤ 144*(z-1)^2 := by
    rcases le_total (z*b) b with hc|hc
    · apply cut_diff hm ht hp.1 h0 h4 hc (by linarith [(abs_le.mp h3).1])
      intro x hx
      exact abs_le.mpr ⟨by linarith [hx.1,(abs_le.mp h3).1],by linarith [hx.2,abs_nonneg (z-1)]⟩
    rw [abs_mul,abs_sub_comm,← abs_mul]
    apply cut_diff hm ht hp.1 h0 (by linarith) hc (by linarith [(abs_le.mp h3).2])
    intro x hx
    exact abs_le.mpr ⟨by linarith [hx.1,abs_nonneg (z-1)],by linarith [hx.2,(abs_le.mp h3).2]⟩
  have hz8 : z^p ≤ 8 := by
    have hh := rpow_le_rpow hz.le (by linarith : z ≤ 2) (by linarith [hp.1] : 0 ≤ p)
    refine (hh.trans (rpow_le_rpow_of_exponent_le (by norm_num) hp.2)).trans_eq ?_
    norm_num [show (3:ℝ)=↑(3:ℕ) by norm_num,rpow_natCast]
  have he : outer m j p (power m z) = z^p * (√m * ∫ x in Ioi (z*b), g x) := by
    have ha : weigh p (power m z) =ᵐ[volume.restrict (Ioi b)] fun x => z*z^p*g (z*x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := by change b < x at hx;linarith
      unfold g weigh power Minor.wt
      rw [one_mul,mul_rpow hz.le hx'.le,rpow_sub hz,rpow_neg_one]
      have := rpow_pos_of_pos hz p
      field_simp
    unfold outer ray
    rw [integral_congr_ae ha,integral_const_mul,integral_comp_mul_left_Ioi g b hz,smul_eq_mul]
    field_simp
  rw [he,outer,ray,← mul_sub,← mul_sub,abs_mul,abs_of_pos (rpow_pos_of_pos hz _)]
  exact (mul_le_mul hz8 hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)


theorem outer_power_approx (hm : 8 ≤ m) (h1 : m ≤ 2*l) (h2 : l ≤ m)
    (ht : |z-1| ≤ 1/16) (hp : p ∈ Icc (2:ℝ) 3) (hj : j ≤ 1) :
    let B := outer m j p (power m 1)
    |outer m j p (power l z) - (B + p*B*(z-1))| ≤
      (8*((m:ℝ)-l)/m)*budget + (1152+9*budget)*(z-1)^2 := by
  intro B
  have hz : z ∈ Icc (1/2:ℝ) 2 := by
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hb : |B| ≤ budget := (packed_power (by omega) (by omega) (by norm_num)).outer_le _ hp.1
  have hs := abs_sub_le (outer m j p (power l z)) (outer m j p (power m z)) (z^p*B)
  have he := outer_exponent hm h1 h2 hz hp.1 j
  have hh : |outer m j p (power m z) - z^p*B| ≤ 1152*(z-1)^2 := shift_bound hm ht hp hj
  have ht' := mul_le_mul (zpower_diff hp hz) hb (abs_nonneg _) (by positivity)
  rw [← abs_mul,show (z^p - 1 - p*(z-1))*B=z^p*B-(B+p*B*(z-1)) by ring] at ht'
  linarith only [hs,he,hh,ht',abs_sub_le (outer m j p (power l z)) (z^p*B) (B+p*B*(z-1))]
end EK.Transition
