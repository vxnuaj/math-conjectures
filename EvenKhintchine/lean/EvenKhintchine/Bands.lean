import EvenKhintchine.Angle

noncomputable section
namespace EK.Minor
open Real MeasureTheory Set Cert
def wt (p u : ℝ) := u^(-1-p)
def gauss (u : ℝ) := exp (-(u^2)/2)
def flag (v b : ℝ) : ℝ := if b ≤ exp (-v) then 1 else 0
def step (v u : ℝ) := flag v |cos u| - flag v (gauss u)
def Q (p v : ℝ) := ∫ u in Ioi 0, wt p u * step v u

variable {v a p : ℝ}
private lemma cut (b : ℝ → ℝ) (hm : Measurable b) (hp : 0 < p)
    (ha : 0 < a) (h : ∀ u : ℝ, 0 < u → b u ≤ exp (-v) → a ≤ u) :
    IntegrableOn (fun u => wt p u * flag v (b u)) (Ioi 0) := by
  have he : (fun u => wt p u * flag v (b u)) =
      {u | b u ≤ exp (-v)}.indicator (wt p) := by
    ext u; simp [flag, indicator]
  rw [he,IntegrableOn,integrable_indicator_iff (measurableSet_le hm measurable_const),
    IntegrableOn,Measure.restrict_restrict (measurableSet_le hm measurable_const)]
  apply IntegrableOn.mono_set (s:=_) (t:=Ioi (a/2))
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1) (by positivity))
  intro u hu
  exact show a/2 < u by linarith [h u hu.2 hu.1]

private lemma ang (hv : 0 < v) :
    0 < arccos (exp (-v)) ∧ arccos (exp (-v)) < π/2 ∧ cos (arccos (exp (-v))) = exp (-v) := by
  have h := exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)
  exact ⟨arccos_pos.mpr h,arccos_lt_pi_div_two.mpr (exp_pos _),
    cos_arccos (by linarith [exp_pos (-v)]) h.le⟩

private lemma cos_int (hp : 0 < p) (hv : 0 < v) :
    IntegrableOn (fun u => wt p u * flag v |cos u|) (Ioi 0) := by
  obtain ⟨ha,hb,he⟩ := ang hv
  apply cut (fun u => |cos u|) (by fun_prop) hp ha
  intro u hu hh
  by_contra! hn
  have h := strictAntiOn_cos (show u ∈ Icc (0:ℝ) π from ⟨hu.le,by linarith⟩)
    ⟨ha.le,by linarith⟩ hn
  linarith [le_abs_self (cos u)]

private lemma gauss_iff {u : ℝ} (_hv : 0 < v) (hu : 0 < u) :
    gauss u ≤ exp (-v) ↔ √(2*v) ≤ u := by
  rw [gauss,exp_le_exp,sqrt_le_iff, and_iff_right hu.le]
  constructor <;> intro <;> linarith

private lemma gauss_int (hp : 0 < p) (hv : 0 < v) :
    IntegrableOn (fun u => wt p u * flag v (gauss u)) (Ioi 0) :=
  cut gauss (by unfold gauss; fun_prop) hp (sqrt_pos_of_pos (by positivity : 0 < 2*v))
    (fun _ hu => (gauss_iff hv hu).mp)

theorem step_int (hp : 0 < p) (hv : 0 < v) :
    IntegrableOn (fun u => wt p u * step v u) (Ioi 0) := by
  simp only [step,mul_sub]
  exact (cos_int hp hv).integrable.sub (gauss_int hp hv)

private lemma tail_int (ha : 0 < a) : (∫ u in Ioi a, wt 2 u) = 1/(2*a^2) := by
  unfold wt
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha,show (-1:ℝ)-2+1= -2 by norm_num,
    rpow_neg ha.le,rpow_two]
  ring

private lemma gauss_mass (hv : 0 < v) :
    (∫ u in Ioi 0, wt 2 u * flag v (gauss u)) = 1/(4*v) := by
  have h : 0 < √(2*v) := by positivity
  have he : (fun u => wt 2 u * flag v (gauss u)) =ᵐ[volume.restrict (Ioi 0)]
      (Ici (√(2*v))).indicator (wt 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp [flag,gauss_iff hv hu,indicator]
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr h),integral_Ici_eq_integral_Ioi,
    tail_int h,sq_sqrt (by positivity)]
  ring

private lemma band (ha : 0 < a) (_hb : a < π/2) (k : ℕ) (u : ℝ)
    (hu : u ∈ Ioc (k*π+a) (((k:ℝ)+1)*π-a)) : |cos u| ≤ cos a := by
  let x := u-k*π
  have hx : a ≤ x := by unfold x; linarith [hu.1]
  have hx' : x ≤ π-a := by unfold x; linarith [hu.2]
  rw [show u = x+k*π by unfold x;ring,cos_add_nat_mul_pi,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul]
  have h := cos_le_cos_of_nonneg_of_le_pi (ha.le.trans hx) (by linarith) hx'
  rw [cos_pi_sub] at h
  exact abs_le.mpr ⟨h,cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith) hx⟩

private lemma band_sum (ha : 0 < a) (hb : a < π/2) (he : cos a = exp (-v))
    (hv : 0 < v) (N : ℕ) :
    1/(2*a^2) - (∑ k ∈ Finset.range N, hole (((k:ℝ)+1)*π) a) - 1/(2*(N*π+a)^2)
      ≤ ∫ u in Ioc 0 (N*π+a), wt 2 u * flag v |cos u| := by
  let f := fun u => wt 2 u * flag v |cos u|
  have hi := cos_int (by norm_num : (0:ℝ) < 2) hv
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    change 0 ≤ f u
    unfold f wt flag;split <;> positivity
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty,Nat.cast_zero,zero_mul,zero_add,sub_zero,sub_self]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hn)
  | succ k ih =>
    let l := (k:ℝ)*π+a
    let b := ((k:ℝ)+1)*π
    have hl : 0 < l := by unfold l; positivity
    have h1 : l ≤ b-a := by unfold l b; linarith
    have h2 : 0 < b-a := hl.trans_le h1
    have hb' : a < b := by linarith
    have hu : Ioc l (b-a) ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hl.le)
    have hh : (∫ u in Ioc l (b-a), f u) = 1/(2*l^2) - 1/(2*(b-a)^2) := by
      have heq : EqOn f (wt 2) (Ioc l (b-a)) := by
        intro u h
        have : |cos u| ≤ exp (-v) := (band ha hb k u h).trans_eq he
        simp [f,flag,this]
      have hi' : IntegrableOn (wt 2) (Ioi l) := integrableOn_Ioi_rpow_of_lt (by norm_num) hl
      rw [setIntegral_congr_fun measurableSet_Ioc heq,← tail_int hl,← tail_int h2,eq_sub_iff_add_eq,
        ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi'.mono_set Ioc_subset_Ioi_self) (hi'.mono_set (Ioi_subset_Ioi h1)),Ioc_union_Ioi_eq_Ioi h1]
    have ha' : (∫ u in Ioc 0 l, f u) + (∫ u in Ioc l (b-a), f u) ≤
        ∫ u in Ioc 0 (b+a), f u := by
      have hsub : Ioc 0 (b-a) ⊆ Ioc 0 (b+a) := Ioc_subset_Ioc le_rfl (by linarith)
      rw [← setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
          measurableSet_Ioc (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set hu),
        Ioc_union_Ioc_eq_Ioc hl.le h1]
      exact setIntegral_mono_set (hi.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hn) (Filter.Eventually.of_forall hsub)
    have hd : hole b a = 1/(2*(b-a)^2) - 1/(2*(b+a)^2) := by
      unfold hole
      rw [sq_sub_sq]
      have : 0 < b+a := by linarith
      field_simp; ring
    rw [hh] at ha'
    rw [Nat.cast_succ,Finset.sum_range_succ]
    unfold l b f at *
    linarith only [ha',ih,hd]


theorem q_two (hv : 0 < v) : B v + 1/3600 ≤ Q 2 v := by
  let a := arccos (exp (-v))
  obtain ⟨ha,hb,he⟩ := ang hv
  have hh := band_sum ha hb he hv 20
  have h0 : (0:ℝ) < 2 := by norm_num
  have h1 : (∫ u in Ioc 0 (↑(20:ℕ)*π+a), wt 2 u * flag v |cos u|) ≤
      ∫ u in Ioi 0, wt 2 u * flag v |cos u| := by
    apply setIntegral_mono_set (cos_int h0 hv) _ (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change 0 ≤ wt 2 u * flag v |cos u|
    unfold wt flag; split <;> positivity
  have h2 : 1/(2*(↑(20:ℕ)*π+a)^2) ≤ 13/100000 := by
    have h : 62.5 ≤ ↑(20:ℕ)*π+a := by unfold a;push_cast;linarith [pi_gt_d6]
    exact le_trans (show 1/(2*(↑(20:ℕ)*π+a)^2) ≤ (1:ℝ)/(2*62.5^2) by gcongr) (by norm_num)
  have h3 := angle ha hb hv he
  unfold loss at h3
  unfold Q
  simp only [step,mul_sub]
  rw [integral_sub (cos_int h0 hv) (gauss_int h0 hv),gauss_mass hv]
  unfold a at *
  simp only [div_eq_mul_inv] at hh h2 h3 ⊢
  linear_combination hh+h1+h2+h3

def delta (p : ℝ) := (p-2)/2

theorem q_lower (hp : 2 < p) (hv : 0 < v) :
    (2*v)^(-delta p)*(B v + 1/3600) ≤ Q p v := by
  apply le_trans (mul_le_mul_of_nonneg_left (q_two hv) (by positivity))
  unfold Q
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((step_int (by norm_num) hv).integrable.const_mul _)
    (step_int (by linarith) hv) measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  have hd : 0 < delta p := by unfold delta; linarith
  have he : wt p u = (u^2)^(-delta p)*wt 2 u := by
    unfold wt
    rw [← rpow_natCast_mul hu.le,← rpow_add hu]; push_cast
    unfold delta; ring_nf
  rw [he,← mul_assoc]
  have hw : 0 < wt 2 u := rpow_pos_of_pos hu _
  rcases le_or_gt (2*v) (u^2) with h|h
  · have hf : step v u ≤ 0 := by
      have he' : gauss u ≤ exp (-v) := by unfold gauss;rw [exp_le_exp];linarith
      unfold step flag;rw [if_pos he'];split <;> norm_num
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos (by positivity) h (by linarith)) hw.le) hf
  · have hf : 0 ≤ step v u := by
      have he' : ¬ gauss u ≤ exp (-v) := by unfold gauss;rw [exp_le_exp];linarith
      unfold step flag;rw [if_neg he'];split <;> norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos (by positivity) h.le (by linarith)) hw.le) hf
end EK.Minor
