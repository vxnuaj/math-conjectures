import SmallCaps.TailCompare

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}
variable {p w d m s : ℝ}

def optimum (p : ℝ) := 1+3*p^2+21/2*p^4
def tailConst := fine+1000000000

theorem tailConst_pos : 0 < tailConst := by unfold tailConst; linarith only [fine_pos]

theorem lead_eq (w : ℝ) : lead w = 3-(w-6)^2/12 := by
  unfold lead cost
  ring

theorem second_eq (w : ℝ) : nextTerm w = w+lead w^2/2 := by
  unfold nextTerm lead cost boost
  ring

theorem second_gap (hw : 0 ≤ w) (hb : w ≤ 60) : |nextTerm w-21/2| ≤ 1001*|w-6| := by
  have he : nextTerm w-21/2 = (w-6) - (w-6)^2*(lead w+3)/24 := by
    rw [second_eq,lead_eq]
    ring
  have hm : |lead w+3| ≤ 400 := by
    unfold lead cost
    rw [abs_le]
    constructor <;> linarith only [hw,hb,sq_nonneg w,pow_le_pow_left₀ hw hb 2]
  have hd : |w-6| ≤ 60 := abs_le.mpr ⟨by linarith only [hw],by linarith only [hb]⟩
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 24),abs_mul,abs_pow]
  have hs := mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg (w-6))) hm
    (abs_nonneg _) (by positivity)
  linarith only [hs]

theorem polynomial_cap (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 60) :
    series p w + (w-6)^2/24*p^2 ≤ optimum p + 7000000*p^5 := by
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp (second_gap hw hb)).2 (show 0 ≤ p^4 by positivity)
  have hm := sq_nonneg (|w-6| * p - 12012*p^3)
  rw [sub_sq,mul_pow,sq_abs] at hm
  unfold series optimum
  rw [lead_eq]
  linarith only [hm,hi,pow_le_pow_of_le_one hp hp' (by decide : 5 ≤ 6),
    show 0 ≤ p^5 by positivity]

theorem polynomial_flat (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 60)
    (hd : |w-6| ≤ 300*p^2) :
    optimum p - 400000*p^5 ≤ series p w := by
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp (second_gap hw hb)).1 (show 0 ≤ p^4 by positivity)
  have hm := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hm
  unfold series optimum
  rw [lead_eq]
  linarith only [hi,mul_le_mul_of_nonneg_right hm (sq_nonneg p),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ p^4 by positivity),
    pow_le_pow_of_le_one hp hp' (by decide : 5 ≤ 6),show 0 ≤ p^5 by positivity]

theorem near_upper (H : Band a t h) (hw : spacing t h ≤ 60) :
    rat a t + (spacing t h-6)^2/24*t⁻¹^2 ≤ optimum t⁻¹ + tailConst*t⁻¹^5 := by
  have hr := band_range H hw
  unfold tailConst
  linarith only [series_upper H hw,polynomial_cap hr.pos.le hr.p1 hr.wp hw,pow_pos hr.pos 5]

theorem flat_lower (H : Band (equalRow n) t h) (hh : h = 1/√n)
    (ha : aligned (equalRow n) t h) (hd : |spacing t h-6| ≤ 300*t⁻¹^2) :
    optimum t⁻¹ - (fine+400000)*t⁻¹^5 ≤ rat (equalRow n) t := by
  have ht := H.tpos
  have hw : spacing t h ≤ 60 := by
    have hp : t⁻¹ ≤ 1/1000 := by rw [inv_le_iff_one_le_mul₀ ht]; linarith only [H.large]
    linarith only [(abs_le.mp hd).2,pow_le_pow_left₀ (inv_pos.mpr ht).le hp 2]
  have hr := band_range H hw
  linarith only [series_lower H hw hh ha,polynomial_flat hr.pos.le hr.p1 hr.wp hw hd]

theorem challenger (ha : normSq a = 1) (ht : initial t) (hc : gaussTail t ≤ upperTail a t) :
    ∃ h, Band a t h ∧ spacing t h ≤ 60 := by
  have ht' : 1000 ≤ t := ht.1
  have hd : deficit a t ≤ 100 := by
    apply (challenge_bound ha ht' hc).trans
    have hm : 0 < t := by linarith only [ht']
    field_simp
    nlinarith only [ht']
  obtain ⟨h,H⟩ := band_exists ha ht' hd
  exact ⟨h,H,by linarith only [spacing_bound H ht.2 hc]⟩

theorem tail_upper (ha : normSq a = 1) (ht : initial t) :
    rat a t ≤ optimum t⁻¹ + tailConst*t⁻¹^5 := by
  rcases le_total (gaussTail t) (upperTail a t) with hc|hc
  · obtain ⟨h,H,hw⟩ := challenger ha ht hc
    exact (le_add_of_nonneg_right (by positivity)).trans (near_upper H hw)
  have hp : 0 < t := by linarith only [ht.1]
  apply ((div_le_one (tail_pos t)).mpr hc).trans
  unfold optimum
  have hm := tailConst_pos
  linarith only [sq_nonneg t⁻¹,show 0 ≤ t⁻¹^4 by positivity,show 0 ≤ tailConst*t⁻¹^5 by positivity]

end SmallCaps.GV

