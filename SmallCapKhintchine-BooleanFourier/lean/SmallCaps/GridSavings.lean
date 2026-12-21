import SmallCaps.GridOpt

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

def rebate (o : Bool) (β : Fin n → ℕ) :=
  if o then if H β=0 then 0 else 1/(size β:ℝ) else 0

def price (o : Bool) (β : Fin n → ℕ) (a : ℝ) := scale o β a-rebate o β

theorem rebate_range (o : Bool) (β : Fin n → ℕ) :
    0 ≤ rebate o β ∧ rebate o β ≤ theta β/12 := by
  unfold rebate
  have h := theta_nn β
  split_ifs with _ h0
  · exact ⟨le_rfl,by linarith only [h]⟩
  · refine ⟨by positivity,?_⟩
    have hg := (H_gap β).resolve_left h0
    rw [theta,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [hg]) (Nat.cast_nonneg _)
  exact ⟨le_rfl,by linarith only [h]⟩

theorem price_range (o : Bool) (β : Fin n → ℕ) (ha : 0 ≤ a) :
    11/12*scale o β a ≤ price o β a ∧ price o β a ≤ scale o β a := by
  unfold price
  obtain ⟨hl,hu⟩ := rebate_range o β
  constructor <;> linarith only [hl,hu,scale_low o β ha]

def lower (o : Bool) : ℝ := if o then 2/3 else 4/3
def upper (o : Bool) : ℝ := if o then 2 else 4

theorem lead_price (o : Bool) (β : Fin n → ℕ) (ha : 0 ≤ a)
    (hw : normSq w ≤ 1) (hn : a=0 ∨ normSq w=1) :
    lower o*price o β a ≤ lead o β a w ∧ lead o β a w ≤ upper o*price o β a := by
  have ht := theta_nn β
  have hlo : 9/16*a ≤ a*moment w := by
    rcases hn with h|h
    · simp [h]
    linarith only [mul_le_mul_of_nonneg_left (moment_lo h) ha]
  have hhi := mul_le_of_le_one_right ha (moment_hi hw)
  cases o
  · simp only [price,rebate,scale,lead,QI.power,lower,upper,Bool.false_eq_true,if_false]
    constructor <;> linarith only [ht,hlo,hhi,ha]
  obtain ⟨hl,hu⟩ := rebate_range true β
  simp only [price,scale,lead,QI.power,lower,upper,if_true]
  constructor <;> linarith only [hl,hu,ht,sq_nonneg a]

theorem budget_odd (k : ℕ) (a x b : ℝ) :
    budget true k a x b=|x*b^2-1|+(k*(b-1)^2+b^2*a^2) := by
  simp only [budget,QI.power,if_true,sq_sqrt (by positivity : 0 ≤ k*(b-1)^2+b^2*a^2)]

theorem budget_even (k : ℕ) (a x b : ℝ) :
    budget false k a x b=|x*b^2-1|+√(k*(b-1)^2+b^2*a^2) := rfl

theorem quadratic_lower (hk : 0 < k) (ht : 0 ≤ t) (b : ℝ) :
    t-t^2/k ≤ t*b^2+k*(b-1)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  linarith only [sq_nonneg (k*(b-1)+t),mul_nonneg (mul_nonneg
    (Nat.cast_nonneg (α := ℝ) k) ht) (sq_nonneg (b-1))]

theorem rebate_zero (hz : H β=0) (a : ℝ) :
    price true β a=a^2 := by simp [price,scale,rebate,theta,hz,QI.power]

theorem rebate_nonzero (hz : H β ≠ 0) (a : ℝ) :
    price true β a=theta β+a^2-1/size β := by simp [price,scale,rebate,hz,QI.power]

theorem heavy_scale (hz : H β ≠ 0) : 1/(size β:ℝ) ≤ theta β/12 := by
  simpa [rebate,hz] using (rebate_range true β).2


theorem budget_lower_odd (hk : 0 < size β) (hx : 0 ≤ x) (a b : ℝ) :
    price true β a-budget true (size β) a x b ≤
    |x-1-theta β|+(a^2+|(x+a^2)^2-1|)*scale true β a := by
  have hs : a^2 ≤ scale true β a := scale_dev true β a
  have hs0 : 0 ≤ scale true β a := (sq_nonneg a).trans hs
  rw [budget_odd]
  by_cases hz : H β=0
  · rw [rebate_zero hz]
    have h1 := quadratic_lower hk (sq_nonneg a) b
    have h2 : (a^2)^2/(size β:ℝ) ≤ (a^2)^2 :=
      div_le_self (by positivity) (by exact_mod_cast hk)
    linarith only [h1,h2,abs_nonneg (x-1-theta β),mul_nonneg (abs_nonneg ((x+a^2)^2-1)) hs0,
      mul_le_mul_of_nonneg_left hs (sq_nonneg a),abs_nonneg (x*b^2-1)]
  rw [rebate_nonzero hz]
  have h1 := quadratic_lower hk (add_nonneg hx (sq_nonneg a)) b
  have h2 : 1/(size β:ℝ) ≤ scale true β a := by
    have ht := theta_nn β
    change 1/(size β:ℝ) ≤ theta β+a^2
    linarith only [heavy_scale hz,ht,sq_nonneg a]
  have h3 := mul_le_mul (le_abs_self ((x+a^2)^2-1)) h2 (by positivity) (abs_nonneg _)
  rw [mul_one_div,sub_div] at h3
  linarith only [h1,h3,neg_le_abs (x-1-theta β),le_abs_self (x*b^2-1),
    mul_nonneg (sq_nonneg a) hs0]

theorem shift_bounds (hk : 0 < size β) (hz : H β ≠ 0) (ht : theta β ≤ 1) :
    0 < 1-1/(size β:ℝ) ∧ (1-1/(size β:ℝ))^2 ≤ 1 ∧
    0 ≤ (1+theta β)*(1-1/(size β:ℝ))^2-1 ∧
    (1+theta β)*(1-1/(size β:ℝ))^2-1 ≤ theta β-2/(size β:ℝ) := by
  let d := 1/(size β:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hb : 12*d ≤ theta β := by unfold d; linarith only [heavy_scale hz]
  have ha : 0 < 1-d := by linarith only [ht,hb]
  have he := theta_nn β
  refine ⟨ha,pow_le_one₀ ha.le (by linarith only [hd]),?_,?_⟩
  · change 0 ≤ (1+theta β)*(1-d)^2-1
    linarith only [hb,hd,mul_le_mul_of_nonneg_right ht hd.le,
      mul_nonneg (add_nonneg zero_le_one he) (sq_nonneg d)]
  rw [show 2/(size β:ℝ)=2*d by unfold d; ring]
  change (1+theta β)*(1-d)^2-1 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb hd.le,
    mul_le_mul_of_nonneg_right ht (sq_nonneg d),sq_nonneg d]

theorem Form.better (Hf : Form A β a w) (hp : phaseParity true (lift β))
    (ht : theta β ≤ 1) :
    best true A-price true β a ≤ |anchored A β a-1-theta β| := by
  let x := anchored A β a
  by_cases hz : H β=0
  · have h := Hf.budget_le hp zero_lt_one
    rw [budget_one _ _ Hf.nn] at h
    change best true A ≤ |x-1|+a^2 at h
    rw [rebate_zero hz,show theta β=0 by simp [theta,hz],sub_zero]
    exact sub_le_iff_le_add.mpr h
  let b := 1-1/(size β:ℝ)
  obtain ⟨(hb : 0 < b),hu,h1,h2⟩ := shift_bounds Hf.pos hz ht
  change b^2 ≤ 1 at hu
  change 0 ≤ (1+theta β)*b^2-1 at h1
  have h := Hf.budget_le hp hb
  rw [budget_odd] at h
  have hh : |x*b^2-1| ≤ |x-1-theta β| + (theta β-2/(size β:ℝ)) := by
    rw [show x*b^2-1=(x-1-theta β)*b^2+((1+theta β)*b^2-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg b),abs_of_nonneg h1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu) h2
  have he : size β*(b-1)^2=1/(size β:ℝ) := by
    have := Hf.pos
    unfold b
    field_simp
    ring
  rw [rebate_nonzero hz]
  unfold x at hh
  rw [show 2/(size β:ℝ)=2*(1/(size β:ℝ)) by ring] at hh
  linarith only [h,hh,he,mul_le_of_le_one_left (sq_nonneg a) hu]

end SmallCaps.Grid

