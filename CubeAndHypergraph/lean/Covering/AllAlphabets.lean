import Covering.UniformPrice
import Covering.VandermondeCode

/-! No restriction on the size or arithmetic of the alphabet. -/
noncomputable section
open Real Filter Topology
namespace Cube.Code
open Compress
variable {q n d l t R : ℕ}

lemma start_le (hr : 64 ≤ R) : beginAt R ≤ startDim R := by
  rw [beginAt,max_le_iff]
  refine ⟨?_,le_rfl⟩
  have h : 2 ≤ denseStart R := by
    unfold denseStart
    have h1 : 2 ≤ 13*R*(R^2+1)^2 :=
      (show 2 ≤ 13*R by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact h1.trans (Nat.le_self_pow (by decide) _)
  unfold startDim
  exact (show 16*R=8*R*2 by ring).le.trans (Nat.mul_le_mul_left _ h)

theorem uniform_price (hr : 64 ≤ R) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : startDim R ≤ d) (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+11*err R)*(√(t:ℝ)+√(416*(↑(d-l:ℕ):ℝ)*log d))^2 := by
  haveI : NeZero q := ⟨by omega⟩
  exact all_prices hr hq hl hd hn ((start_le hr).trans hs) ht hu (fun L b hL hb f => power hL le_rfl f _ b hb)

theorem uniform_one (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : startDim 64 ≤ d) :
    fee q n d l 1 ≤ 600*(↑(d-l:ℕ):ℝ)*log d := by
  haveI : NeZero q := ⟨by omega⟩
  have e := uniform_price (by decide : 64 ≤ 64) hq hl hd hn hs (by decide : 0 < 1)
    (number_pos hd.le)
  have dp : (2:ℝ) ≤ d := by exact_mod_cast hl.trans hd.le
  have dl := log_le_log (by norm_num : (0:ℝ)<2) dp
  have mp : 1 ≤ (↑(d-l:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d-l by omega)
  let x : ℝ := 416*(↑(d-l:ℕ):ℝ)*log d
  have xp : 196 ≤ x := by
    unfold x
    have hh : 1/2 ≤ log d := by linarith [log_two_gt_d9]
    linarith [mul_le_mul mp hh (by norm_num) (by positivity)]
  have ss : √x ≤ x/14 := by
    rw [sqrt_le_left (by linarith)]
    nlinarith
  apply e.trans
  rw [Nat.cast_one,sqrt_one,err,Nat.cast_ofNat]
  have ex := sq_sqrt (by linarith : 0 ≤ x)
  change (1+11*(1/(64:ℝ)))*(1+√x)^2 ≤ _
  rw [show (600:ℝ)*(↑(d-l:ℕ):ℝ)*log d = 600/416*x by unfold x; ring]
  nlinarith

theorem uniform_ratio (hr : 64 ≤ R) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d)
    (hn : d ≤ n) (hs : startDim R ≤ d) (ht : 0 < t) (hu : t ≤ number q d l)
    (hw : (R:ℝ)^2*(416*(↑(d-l:ℕ):ℝ)*log d) ≤ t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+14*err R := by
  haveI : NeZero q := ⟨by omega⟩
  have hp := frac_pos (q := q) hd.le ht
  have ep := err_pos hr
  have he := err_low hr
  rw [quotient,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  refine ⟨density_ge hn hd.le hu,(fee_le hd.le).mp ?_⟩
  apply (uniform_price hr hq hl hd hn hs ht hu).trans
  have rp : 0 < R := by omega
  have e : √(416*(↑(d-l:ℕ):ℝ)*log d) ≤ err R*√(t:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _),err]
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl e) 2)
    (by positivity : (0:ℝ) ≤ 1+11*err R)).trans
  rw [← one_add_mul,mul_pow,sq_sqrt (Nat.cast_nonneg _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith only [ep,mul_le_mul_of_nonneg_left he ep.le,
    mul_le_mul_of_nonneg_left he (sq_nonneg (err R))]

theorem uniform_limit (q n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ 2 ≤ l i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/(↑(d i-l i:ℕ)*log (d i))) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision (half_pos hx)
  filter_upwards [h,hd.eventually_ge_atTop (startDim r),
    ht.eventually_ge_atTop (416*(r:ℝ)^2)] with i hi hs hw
  obtain ⟨hq,hl,hld,hn,ht',hu⟩ := hi
  have ep := err_pos hr
  have lpos := log_pos (show (1:ℝ) < d i by exact_mod_cast (show 1 < d i by omega))
  have mp : 0 < d i - l i := by omega
  rw [le_div_iff₀ (by positivity)] at hw
  obtain ⟨a,b⟩ := uniform_ratio hr hq hl hld hn hs ht' hu (by linarith)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end Cube.Code
