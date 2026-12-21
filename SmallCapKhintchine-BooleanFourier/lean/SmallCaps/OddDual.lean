import SmallCaps.OddSeries

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v : ℝ}

def reflected (r : ℝ) := 1+2*(dual 0 r-part 0 r)
def reflD (r : ℝ) := 2*(part 1 r-dual 1 r)
def reflDD (r : ℝ) := 2*(dual 2 r-part 2 r)

theorem reflected_deriv (hr : 0 < r) : HasDerivAt reflected (reflD r) r := by
  have he := (((series_deriv even_inj 0 hr).fun_sub (series_deriv odd_inj 0 hr)).const_mul
    2).const_add 1
  convert he using 1 <;> try rfl
  unfold reflD dual part
  norm_num
  ring

theorem reflD_deriv (hr : 0 < r) : HasDerivAt reflD (reflDD r) r := by
  have he := ((series_deriv odd_inj 1 hr).fun_sub (series_deriv even_inj 1 hr)).const_mul 2
  convert he using 1 <;> try rfl
  unfold reflDD dual part
  norm_num
  ring

theorem exp_three : 16 < exp 3 := by
  rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num,exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)

theorem term_dual (hr : 1 ≤ r) (j : ℕ) :
    term 2 r (evenIdx j) < term 2 r (oddIdx j) := by
  have h1 : 0 < (oddIdx j:ℝ) := by unfold oddIdx; positivity
  have h2 : (evenIdx j:ℝ) ≤ 2*(oddIdx j:ℝ) := by
    exact_mod_cast (by unfold evenIdx oddIdx; omega : evenIdx j ≤ 2*oddIdx j)
  have h3 : 3 ≤ (evenIdx j:ℝ)^2 - (oddIdx j:ℝ)^2 := by
    unfold evenIdx oddIdx
    push_cast
    linarith [Nat.cast_nonneg j (α := ℝ)]
  have h4 : 16 < exp (-r*(oddIdx j:ℝ)^2 - -r*(evenIdx j:ℝ)^2) :=
    exp_three.trans_le (exp_le_exp.mpr (by
      linarith only [mul_le_mul hr h3 (by norm_num) (by linarith)]))
  rw [exp_sub,lt_div_iff₀ (exp_pos _)] at h4
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 4
  have h6 := mul_le_mul_of_nonneg_right h5 (exp_pos (-r*(evenIdx j:ℝ)^2)).le
  unfold term
  linarith only [h6,mul_lt_mul_of_pos_left h4 (pow_pos h1 4)]

theorem reflected_concave (hr : 1 ≤ r) : reflDD r < 0 := by
  have hp : 0 < r := by linarith
  have hh := Summable.tsum_lt_tsum (fun j => (term_dual hr j).le) (term_dual hr 0)
    (terms even_inj 2 hp) (terms odd_inj 2 hp)
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hh)

def prec (s : ℝ) := π*s^2
def dc (s : ℝ) := π/(4*s^2)

theorem modular (hs : 0 < s) :
    4*s*part 0 (prec s) = reflected (dc s) := by
  have he : ∀ a, part 0 (π*a) = oddSum a := by
    intro a
    unfold part seriesAt oddSum
    apply tsum_congr
    intro j
    simp [term,gauss,oddIdx,neg_mul]
  have hd : ∀ a, dual 0 (π*a) = Switch.tail (4*a) := by
    intro a
    unfold dual seriesAt Switch.tail
    apply tsum_congr
    intro j
    simp only [term,gauss,evenIdx,pow_zero,one_mul]
    push_cast
    congr 1
    ring
  unfold reflected dc prec
  rw [show π/(4*s^2) = π*(1/(4*s^2)) by ring,he,hd,he,
    show 4*(1/(4*s^2)) = 1/s^2 by field_simp]
  have hh := theta (sq_pos_of_pos hs)
  have h4 := theta (show 0 < 4*s^2 by positivity)
  rw [sqrt_sq hs.le] at hh
  rw [show √(4*s^2) = 2*s by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity)]; ring] at h4
  field_simp at hh h4
  rw [mul_comm (s^2) 4] at h4
  have he' := split_tail (show 0 < 1/(4*s^2) by positivity)
  rw [show 4*(1/(4*s^2))=1/s^2 by field_simp] at he'
  linarith only [hh,h4,he',congrArg (s*·) (split_tail (sq_pos_of_pos hs))]

end SmallCaps.OddLaw

