import SmallCaps.DimensionTilt

noncomputable section
namespace SmallCaps.Tilt
open Real Finset Filter Topology
variable {n : ℕ} {t x : ℝ}

/-! Attainment at fixed dimension and the entropy form of the estimate. -/

theorem call_max (hn : 0 < n) (x : ℝ) :
    ∃ a : Vec n, normSq a = 1 ∧ ∀ b : Vec n, normSq b = 1 → call b x ≤ call a x := by
  have hc : IsCompact {a : Vec n | normSq a = 1} := by
    have hf : Continuous (fun a : Vec n => normSq a) := by unfold normSq; fun_prop
    apply (isCompact_Icc (a := (-1:Vec n)) (b := 1)).of_isClosed_subset
      (isClosed_eq hf continuous_const)
    intro a ha
    have h (i : Fin n) : |a i| ≤ 1 := by
      apply abs_le_of_sq_le_sq _ zero_le_one
      rw [one_pow,← show normSq a = 1 from ha]
      exact single_le_sum (f := fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  have hf : Continuous (fun a : Vec n => call a x) := by unfold call E lin; fun_prop
  obtain ⟨a,ha,hh⟩ := hc.exists_isMaxOn ⟨equalRow n,equalRow_unit hn⟩ hf.continuousOn
  exact ⟨a,ha,fun _ hb => hh hb⟩

def binaryRate (h : ℝ) := ((1+h)*log (1+h)+(1-h)*log (1-h))/2

theorem entropy_eval (u : ℝ) :
    (log (1+tanh u)-log (1-tanh u))/2 = u ∧
    binaryRate (tanh u) = u*tanh u-log (cosh u) := by
  have hp := cosh_pos u
  have h₁ : 1+tanh u = exp u / cosh u := by
    rw [tanh_eq_sinh_div_cosh,← cosh_add_sinh]
    field_simp
  have h₂ : 1-tanh u = exp (-u) / cosh u := by
    rw [tanh_eq_sinh_div_cosh,← cosh_sub_sinh]
    field_simp
  have hl (y : ℝ) : log (exp y/cosh u) = y-log (cosh u) := by
    rw [log_div (exp_pos y).ne' hp.ne',log_exp]
  unfold binaryRate
  rw [congrArg log h₁,congrArg log h₂,hl,hl]
  constructor <;> ring

theorem prediction_entropy (hn : 0 < n) (t : ℝ) :
    let h := level n t / √(n:ℝ)
    t = √(n:ℝ)*((log (1+h)-log (1-h))/2) ∧
    prediction n t = exp (-(n:ℝ)*binaryRate h)*exp (t^2/2)*normalCall t := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp := sqrt_pos.mpr hn'
  have he : level n t / √(n:ℝ) = tanh (t/√(n:ℝ)) := by
    rw [level,mul_div_cancel_left₀ _ hp.ne']
  dsimp only
  rw [he,(entropy_eval _).1,(entropy_eval _).2,mul_div_cancel₀ _ hp.ne',prediction,
    flatDrift_formula hn,flatLoss_formula,← exp_add]
  refine ⟨rfl,?_⟩
  congr 2
  unfold loss level
  field_simp
  ring_nf
  simp only [show √(n:ℝ)^3 = n*√(n:ℝ) by rw [pow_succ,sq_sqrt hn'.le],sq_sqrt hn'.le]
  ring

theorem level_range (hn : 0 < n) (ht : 0 ≤ t) (hs : t^2/n ≤ 1) :
    t/2 ≤ level n t ∧ level n t ≤ t := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp := sqrt_pos.mpr hn'
  have hy : (t/√(n:ℝ))^2 ≤ 1 := by rwa [div_pow,sq_sqrt hn'.le]
  have hy' : 0 ≤ t/√(n:ℝ) := by positivity
  have h : t/√(n:ℝ)/2 ≤ tanh (t/√(n:ℝ)) := by
    linarith only [tanh_cubic hy',mul_le_mul_of_nonneg_right hy hy',hy']
  have hl := mul_le_mul_of_nonneg_left h hp.le
  have hu := mul_le_mul_of_nonneg_left (tanh_le_self hy') hp.le
  rw [← mul_div_assoc,mul_div_cancel₀ _ hp.ne'] at hl
  rw [mul_div_cancel₀ _ hp.ne'] at hu
  exact ⟨hl,hu⟩

theorem match_level (hn : 0 < n) (hx : 16 ≤ x) (hs : 4*x^2/n ≤ 1/100) :
    ∃ t : ℝ, x ≤ t ∧ t ≤ 2*x ∧ level n t = x ∧ t^2/n ≤ 1/100 := by
  have hx' : 0 ≤ x := by linarith
  have hc : Continuous (level n) := by
    have h : Continuous tanh := continuous_iff_continuousAt.mpr fun y => (tanh_deriv y).continuousAt
    unfold level
    fun_prop
  have hu : (2*x)^2/n ≤ 1/100 := by rwa [mul_pow,show (2:ℝ)^2=4 by norm_num]
  have hl : x^2/n ≤ 1/100 := by
    rw [mul_div_assoc] at hs
    linarith only [hs]
  have hh : x ∈ Set.Icc (level n x) (level n (2*x)) :=
    ⟨(level_range hn hx' (hl.trans (by norm_num))).2,
     by linarith only [(level_range hn (by positivity : 0 ≤ 2*x) (hu.trans (by norm_num))).1]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show x ≤ 2*x by linarith) hc.continuousOn hh
  exact ⟨t,ht.1,ht.2,he,(div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hx'.trans ht.1) ht.2 2) (by positivity)).trans hu⟩

theorem optimal_relative (hn : 0 < n) (hx : 16 ≤ x) (hs : 4*x^2/n ≤ 1/100) :
    ∃ t : ℝ, x ≤ t ∧ t ≤ 2*x ∧ level n t = x ∧ t^2/n ≤ 1/100 ∧
    ∃ a : Vec n, normSq a = 1 ∧ (∀ b : Vec n, normSq b = 1 → call b x ≤ call a x) ∧
    |call a x / prediction n t - 1| ≤ 60 * (x^2/n) := by
  obtain ⟨t,ht,hu,he,hp⟩ := match_level hn hx hs
  obtain ⟨a,ha,hm⟩ := call_max hn x
  refine ⟨t,ht,hu,he,hp,a,ha,hm,?_⟩
  have hd := hx.trans ht
  have hq : t^2/n ≤ 4*(x^2/n) := by
    rw [← mul_div_assoc,show 4*x^2 = (2*x)^2 by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hu 2) (by positivity)
  have hr := dimension_tilt hn hd hp
  have hl := hr.1
  have hw := (le_mul_of_one_le_right (call_nonneg a (level n t))
    (one_le_exp_iff.mpr (mul_nonneg (by positivity) (spread_nonneg a)))).trans (hr.2 a ha)
  rw [he] at hl hw
  have hg := prediction_pos n (show 4 ≤ t by linarith only [hd])
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hg,div_le_iff₀ hg]
  constructor
  · linarith only [hl,hm _ (equalRow_unit hn),mul_le_mul_of_nonneg_right hq hg.le,
      show 0 ≤ x^2/n*prediction n t by positivity]
  linarith only [hw,mul_le_mul_of_nonneg_right hq hg.le]

end SmallCaps.Tilt
