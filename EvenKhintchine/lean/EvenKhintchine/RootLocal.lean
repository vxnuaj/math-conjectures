import EvenKhintchine.RootBase
import EvenKhintchine.RootTable

noncomputable section
namespace EK.SqrtChord
open Real Minor
variable {x y z p : ℝ}

def score (p x : ℝ) := F (delta p) (adj p) (x^2)

private theorem local_chord (hp : 2 < p) (hq : p < 3) (hx : √6 ≤ x) (h : x < y) (h' : y < z)
    (hc : y-x ≤ 1/10) :
    0 ≤ chord x y z (score p x) (score p y) (score p z) := by
  let u := √6
  have hu0 : 0 < u := by unfold u; positivity
  have hu : u^2=6 := sq_sqrt (by norm_num)
  have hu1 : 12/5 ≤ u := by nlinarith
  change u ≤ x at hx
  have hx0 := hu0.trans_le hx
  have hy0 := hx0.trans h
  let v := y/u
  have hv : 1 ≤ v := (one_le_div hu0).mpr (by linarith)
  have hv0 : 0 < v := by linarith
  have hv1 : v*u=y := div_mul_cancel₀ _ hu0.ne'
  have hs : 2240/1000 ≤ x/v := by
    rw [le_div_iff₀ hv0]
    nlinarith only [hv1,hc,mul_le_mul_of_nonneg_left hu1 hv0.le,hv]
  have h1 : x/v < u := (div_lt_iff₀ hv0).mpr (by linarith)
  have h2 : u < z/v := (lt_div_iff₀ hv0).mpr (by linarith)
  have ha : 1 ≤ v^2 := by nlinarith
  obtain ⟨c,hcl,_,hm⟩ := scaled_major hp hq
  have hh := raw_chord hp hq ha hcl (hm _ ha) (by linarith : 0 < x/v)
    (by nlinarith) h1 h2 hu
  have hn := last_intervals hs h1 h2 hu (r:=0) le_rfl
  rw [mul_zero,add_zero] at hn
  have hw : 0 ≤ c*(6:ℝ)^(-delta p) := mul_nonneg (hm _ ha).hc.le (by positivity)
  have hl := (mul_nonneg hw hn).trans hh
  have he (r : ℝ) : v^2*(r/v)^2 = r^2 := by field_simp
  rw [he,he,← mul_pow,hv1] at hl
  have ha' : (0:ℝ) < v^2 := by positivity
  have hh' := mul_nonneg hv0.le (nonneg_of_mul_nonneg_right hl ha')
  unfold chord at *
  unfold score
  have he1 (r : ℝ) : v*(r/v-u) = r-y := by rw [mul_sub,mul_div_cancel₀ _ hv0.ne',hv1]
  have he2 : v*(u-x/v) = y-x := by rw [mul_sub,mul_div_cancel₀ _ hv0.ne',hv1]
  rwa [mul_add,← mul_assoc,← mul_assoc v (u-x/v),he1,he2] at hh'

private theorem extend_left {u l m v r : ℝ} (h : x < u) (h' : u < y) (hz : y < z)
    (h1 : 0 ≤ chord x u y l m v) (h2 : 0 ≤ chord u y z m v r) :
    0 ≤ chord x y z l v r := by
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr h')
  unfold chord at *
  linarith only [mul_nonneg (sub_nonneg.mpr hz.le) h1,
    mul_nonneg (show 0 ≤ y-x by linarith) h2]

theorem full_chord (hp : 2 < p) (hq : p < 3) (hx : √6 ≤ x) (h : x < y) (h' : y < z) :
    0 ≤ chord x y z (score p x) (score p y) (score p z) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (10*(y-x))
  induction k generalizing y z with
  | zero => push_cast at hk; linarith
  | succ k ih =>
    rcases le_or_gt (y-x) (1/10) with hl|hl
    · exact local_chord hp hq hx h h' hl
    push_cast at hk
    have ha : x < y-1/10 := by linarith
    have hb : y-1/10 < y := by linarith
    exact extend_left ha hb h' (ih ha hb (by linarith))
      (local_chord hp hq (hx.trans ha.le) hb h' (by linarith))

end EK.SqrtChord
