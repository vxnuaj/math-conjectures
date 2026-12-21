import SmallCaps.GridSavings

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

theorem budget_lower_even (hk : 0 < k) (hx : 0 ≤ x) (hu : x ≤ 2)
    (ha : 0 ≤ a) (hw : a ≤ 1) (hb : b ∈ Set.Icc (1/2:ℝ) 2) :
    t+a-budget false k a x b ≤ |x-1-t|+7/√(k:ℝ)*budget false k a x b := by
  let R := √(k*(b-1)^2+b^2*a^2)
  have hb' : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 1/2).trans hb.1
  have h1 : √(k:ℝ)*|b-1| ≤ R := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity),sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : b*a ≤ R := le_sqrt_of_sq_le (by
    rw [mul_pow]
    exact le_add_of_nonneg_left (by positivity))
  have h3 : a-b*a ≤ |b-1| := by
    linarith only [mul_le_mul_of_nonneg_right (neg_le_abs (b-1)) ha,
      mul_le_of_le_one_right (abs_nonneg (b-1)) hw]
  have h4 : x-x*b^2 ≤ 6*|b-1| := by
    have hh : x*(1+b) ≤ 6 :=
      le_trans (mul_le_mul hu (show 1+b ≤ 3 by linarith only [hb.2]) (by positivity)
        (by norm_num)) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (b-1))
      (show 0 ≤ x*(1+b) by positivity),mul_le_mul_of_nonneg_right hh (abs_nonneg (b-1))]
  have h5 : 7*|b-1| ≤ 7/√(k:ℝ)*budget false k a x b := by
    have h : √(k:ℝ)*|b-1| ≤ budget false k a x b :=
      h1.trans (le_add_of_nonneg_left (abs_nonneg _))
    field_simp
    exact le_trans (mul_comm _ _).le h
  rw [budget_even] at h5 ⊢
  unfold R at h2
  linarith only [h2,h3,h4,h5,le_abs_self (x*b^2-1),neg_le_abs (x-1-t)]

theorem Chart.upper_price (Hc : Chart o D bq aₙ W F) :
    ∀ᶠ i in F, best o (D i)-price o (bq i) (aₙ i) ≤
      |anchored (D i) (bq i) (aₙ i)-1-theta (bq i)| := by
  filter_upwards [Hc.form,Hc.parity,Hc.load] with i hi hp ht
  cases o
  · have h := hi.budget_le hp zero_lt_one
    rw [budget_one _ _ hi.nn] at h
    let x := anchored (D i) (bq i) (aₙ i)
    have hh := abs_sub_abs_le_abs_sub (x-1) (theta (bq i))
    rw [abs_of_nonneg (theta_nn _)] at hh
    change best false (D i) ≤ |x-1|+aₙ i at h
    change best false (D i) - (theta (bq i)+aₙ i-0) ≤ |x-1-theta (bq i)|
    linarith only [h,hh]
  exact hi.better hp ht

theorem Chart.best_bound (Hc : Chart o D bq aₙ W F) :
    ∀ᶠ i in F, best o (D i) ≤ 2*scale o (bq i) (aₙ i) := by
  filter_upwards [Hc.upper_price,small_bound (Hc.anchor_err o) Hc.nonneg zero_lt_one,Hc.nn]
    with i hi hh ha
  linarith only [hi,hh,(price_range o (bq i) ha).2]

theorem Chart.odd_price (Hc : Chart true D bq aₙ W F) :
    (fun i => best true (D i)-price true (bq i) (aₙ i))
      =o[F] (fun i => scale true (bq i) (aₙ i)) := by
  have ht := (Hc.small.pow 2).add
    (((Hc.anchor_lim.add (Hc.small.pow 2)).pow 2).sub_const 1).abs
  norm_num at ht
  apply IsLittleO.of_bound
  intro c hc
  have hh : 0 < c/2 := by positivity
  filter_upwards [Hc.minimum,Hc.upper_price,Hc.pos,Hc.nonneg,
    small_bound (Hc.anchor_err true) Hc.nonneg hh,ht.eventually_le_const hh,
    Hc.anchor_lim.eventually_const_le zero_lt_one] with i hm hu hk hn he ht' hx
  obtain ⟨b,_,hb,_⟩ := hm
  have h := budget_lower_odd hk hx (aₙ i) b
  rw [← hb] at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,abs_le]
  have hv := mul_le_mul_of_nonneg_right ht' hn
  constructor <;> linarith only [h,hu,he,hv,mul_nonneg hc.le hn]


theorem Chart.even_price (Hc : Chart false D bq aₙ W F) :
    (fun i => best false (D i)-price false (bq i) (aₙ i))
      =o[F] (fun i => scale false (bq i) (aₙ i)) := by
  have ht := (tendsto_const_nhds (x := (7:ℝ))).div_atTop (tendsto_sqrt_atTop.comp Hc.top)
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [Hc.minimum,Hc.upper_price,Hc.pos,Hc.nonneg,Hc.nn,Hc.best_bound,
    Hc.small.eventually_le_const zero_lt_one,
    small_bound (Hc.anchor_err false) Hc.nonneg (show 0<c/2 by positivity),
    ht.eventually_le_const (show 0<c/4 by positivity),Hc.anchor_lim.eventually_const_le zero_lt_one,
    Hc.anchor_lim.eventually_le_const (by norm_num : (1:ℝ)<2)] with i hm hu hk hn ha ht' hw he hv hx hy
  obtain ⟨b,hs,hb,_⟩ := hm
  have h := budget_lower_even (t := theta (bq i)) hk hx hy ha hw hs
  rw [← hb] at h
  have hh := mul_le_mul hv ht' (best_nn _ _) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,abs_le]
  simp only [Function.comp_apply,price,rebate,scale,QI.power,Bool.false_eq_true,if_false,sub_zero] at hn hu h hh he ⊢
  constructor <;> linarith only [h,hu,he,hh,mul_nonneg hc.le hn]

theorem Chart.price_lim (Hc : Chart o D bq aₙ W F) :
    (fun i => best o (D i)-price o (bq i) (aₙ i))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  cases o
  · exact Hc.even_price
  exact Hc.odd_price

theorem Chart.best_low (Hc : Chart o D bq aₙ W F) :
    ∀ᶠ i in F, scale o (bq i) (aₙ i) ≤ 2*best o (D i) := by
  filter_upwards [Hc.nn,Hc.nonneg,small_bound Hc.price_lim Hc.nonneg
    (by norm_num : (0:ℝ)<1/4)] with i ha hn hh
  linarith only [hn,(abs_le.mp hh).1,(price_range o (bq i) ha).1]

theorem lower_range (o : Bool) : 0 < lower o ∧ lower o ≤ 4 := by
  cases o <;> norm_num [lower]

theorem upper_range (o : Bool) : 0 < upper o ∧ upper o ≤ 4 := by
  cases o <;> norm_num [upper]

theorem Chart.comparison [F.IsCountablyGenerated] (Hc : Chart o D bq aₙ W F)
    (hc : 0 < c) :
    ∀ᶠ i in F, (lower o-c)*best o (D i) ≤ loss o (D i) ∧
      loss o (D i) ≤ (upper o+c)*best o (D i) := by
  have hh : 0 < c/10 := by positivity
  filter_upwards [Hc.form,Hc.best_low,small_bound Hc.price_lim Hc.nonneg hh,
    small_bound Hc.expansion Hc.nonneg hh,Hc.nonneg] with i hi hl he hf hs
  have hp := lead_price o (bq i) hi.nn hi.unit hi.length
  have hb := mul_le_mul_of_nonneg_left hl hc.le
  constructor
  · have hu := mul_le_mul (abs_le.mp he).2 (lower_range o).2
      (lower_range o).1.le (mul_nonneg hh.le hs)
    linarith only [hb,hp.1,hu,(abs_le.mp hf).1]
  have he' : price o (bq i) (aₙ i)-best o (D i) ≤ c/10*scale o (bq i) (aₙ i) :=
    by linarith only [(abs_le.mp he).1]
  have hu := mul_le_mul he' (upper_range o).2 (upper_range o).1.le (mul_nonneg hh.le hs)
  linarith only [hb,hp.2,hu,(abs_le.mp hf).2]

end SmallCaps.Grid

