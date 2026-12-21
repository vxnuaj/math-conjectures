import EvenKhintchine.Rational
import EvenKhintchine.Wave
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace EK.Minor
open MeasureTheory Set Real
variable {s t n d v : ℝ}

def poly (x : ℝ) := (1253*x + 165*x^15 - 681)/10000
def B (v : ℝ) := poly (exp (-v))
def K (d s v : ℝ) := s^(-d) * exp (-s*v)
def F (d : ℝ) (Q : ℝ → ℝ) (s : ℝ) := ∫ v in Ioi 0, K d s v * Q v

theorem sign_scale (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ ((6:ℝ)/5)^(-d) ∧
      ∀ v : ℝ, 0 < v → c*B v ≤ (2*v)^(-d)*B v := by
  have hb (x y : ℝ) (hx : x ≤ y) : B y ≤ B x := by
    unfold B poly
    gcongr
  have h1 : 0 ≤ B (3/5) := by
    have h := exp_bound' (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num) (show 0 < 6 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    unfold B poly
    have hl : 547/1000 ≤ exp (-(3/5)) := by
      rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
      linarith
    linarith [pow_nonneg (exp_pos (-(3/5))).le 15]
  have h2 : B 1 ≤ 0 := by
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp 1]
    unfold B poly
    linarith [pow_le_pow_left₀ (exp_pos _).le he 15]
  obtain ⟨w,hw,hz⟩ := intermediate_value_Icc' (show (3:ℝ)/5 ≤ 1 by norm_num)
    (show ContinuousOn B _ by unfold B poly; fun_prop) (show 0 ∈ Icc (B 1) (B (3/5)) from ⟨h2,h1⟩)
  have hw' : 0 < w := by linarith [hw.1]
  refine ⟨(2*w)^(-d),by positivity,rpow_le_rpow_of_nonpos (by norm_num)
    (by linarith [hw.1]) (by linarith),?_⟩
  intro v hv
  rcases le_total v w with h|h
  · exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith)) (hz ▸ hb v w h : 0 ≤ B v)
  · exact mul_le_mul_of_nonpos_right (rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith)) (hz ▸ hb w v h : B v ≤ 0)

theorem laplace_B (d : ℝ) (hs : 0 < s) :
    IntegrableOn (fun v => K d s v * B v) (Ioi 0) ∧ F d B s = s^(-d) * L s := by
  let e := fun (a v : ℝ) => exp (-a*v)
  have hi (a : ℝ) (ha : 0 < a) : Integrable (e a) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have he (a : ℝ) (ha : 0 < a) : (∫ v in Ioi (0:ℝ), e a v) = 1/a := by
    unfold e
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
    simp
  have hh : (fun v => K d s v * B v) =
      fun v => s^(-d) * ((1253*e (s+1) v + 165*e (s+15) v - 681*e s v)/10000) := by
    ext v
    unfold K B poly e
    rw [← exp_nat_mul,show -(s+1)*v = -s*v + -v by ring,
      show -(s+15)*v = -s*v + (↑(15:ℕ):ℝ)* -v by push_cast;ring,exp_add,exp_add]
    ring
  have h1 := (hi (s+1) (by linarith)).const_mul 1253
  have h2 := (hi (s+15) (by linarith)).const_mul 165
  have h3 := (hi s hs).const_mul 681
  unfold F
  rw [hh]
  refine ⟨(((h1.add h2).sub h3).div_const _).const_mul _,?_⟩
  rw [integral_const_mul,integral_div,integral_sub (h1.fun_add h2) h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,he _ (by linarith),
    he _ (by linarith), he _ hs]
  unfold L; ring

private theorem K_tan (hd : 0 < d) (v : ℝ) (hs : 0 < s) (hn : 0 < n) :
    K d n v + (K d n v * (-d/n-v))*(s-n) ≤ K d s v := by
  have hl := log_le_sub_one_of_pos (div_pos hs hn)
  rw [log_div hs.ne' hn.ne'] at hl
  let u := (log s-log n)*(-d)-(s-n)*v
  have hh : (-d/n-v)*(s-n) ≤ u := by
    unfold u
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr hd.le),
      congrArg (fun x => d*x) (mul_inv_cancel₀ hn.ne')]
  have he : K d s v = K d n v * exp u := by
    unfold K u
    rw [rpow_def_of_pos hs,rpow_def_of_pos hn,← exp_add,← exp_add,← exp_add]
    congr 1; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ((add_le_add_left hh 1).trans (add_one_le_exp u))
    (show 0 ≤ K d n v by unfold K; positivity)]


structure Major (d c : ℝ) (Q : ℝ → ℝ) : Prop where
  hd : 0 < d
  hc : 0 < c
  lower : ∀ v : ℝ, 0 < v → c*B v ≤ Q v
  int : ∀ s : ℝ, 17/10 ≤ s → IntegrableOn (fun v => K d s v * Q v) (Ioi 0)

variable {c : ℝ} {Q : ℝ → ℝ}
def rest (c : ℝ) (Q : ℝ → ℝ) (v : ℝ) := Q v - c*B v

theorem split_minor (h : Major d c Q) (hs : 17/10 ≤ s) :
    Integrable (fun v => K d s v * rest c Q v) (volume.restrict (Ioi 0)) ∧
    F d Q s = F d (rest c Q) s + c*s^(-d)*L s := by
  obtain ⟨hi,he⟩ := laplace_B d (show 0 < s by linarith)
  have hf := hi.integrable.const_mul c
  have hh : (fun v => K d s v * rest c Q v) = fun v => K d s v * Q v - c*(K d s v*B v) := by
    ext; unfold rest; ring
  unfold F at *
  rw [hh, integral_sub (h.int _ hs) hf,integral_const_mul,he]
  exact ⟨(h.int _ hs).integrable.sub' hf,by ring⟩

theorem single (h : Major d c Q) (hs : 17/10 ≤ s) (hn : 6 ≤ n) (hle : s ≤ n) :
    0 ≤ F d Q s - F d Q n := by
  have hn' : 17/10 ≤ n := by linarith
  have hs' : 0 < s := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨hi,he⟩ := split_minor h hs
  obtain ⟨hj,hf⟩ := split_minor h hn'
  rw [sub_nonneg,he,hf]
  have hr := rpow_le_rpow_of_nonpos hs' hle (neg_nonpos.mpr h.hd.le)
  apply add_le_add
  · apply integral_mono_ae hj hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have ha : 0 ≤ rest c Q v := sub_nonneg.mpr (h.lower v hv')
    unfold K
    gcongr
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hr h.hc.le) (lower hs hn hle) (pos hn).le
      (mul_nonneg h.hc.le (rpow_nonneg hs'.le _))

theorem two (h : Major d c Q) (hs : 17/10 ≤ s) (hn : 6 ≤ n) (h1 : s < n) (h2 : n < t) :
    c*n^(-d)*((t-n)*(L s-L n)+(n-s)*(L t-L n)) ≤
      (t-n)*(F d Q s - F d Q n)+(n-s)*(F d Q t - F d Q n) := by
  have hn' : 17/10 ≤ n := by linarith
  have ht : 17/10 ≤ t := by linarith
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨hi,he⟩ := split_minor h hs
  obtain ⟨hj,hf⟩ := split_minor h hn'
  obtain ⟨hk,hg⟩ := split_minor h ht
  have k (v : ℝ) : 0 ≤ (t-n)*(K d s v-K d n v)+(n-s)*(K d t v-K d n v) := by
    linarith only [mul_le_mul_of_nonneg_left (K_tan h.hd v hs0 hn0) (sub_nonneg.mpr h2.le),
      mul_le_mul_of_nonneg_left (K_tan h.hd v ht0 hn0) (sub_nonneg.mpr h1.le)]
  have hr : 0 ≤ (t-n)*(F d (rest c Q) s-F d (rest c Q) n)+
      (n-s)*(F d (rest c Q) t-F d (rest c Q) n) := by
    unfold F
    rw [← integral_sub hi hj,← integral_sub hk hj,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi.sub' hj).const_mul _) ((hk.sub' hj).const_mul _)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hu : 0 ≤ rest c Q v := sub_nonneg.mpr (h.lower v hv)
    change 0 ≤ _
    linarith only [mul_nonneg (k v) hu]
  have k0 := k 0
  simp only [K,mul_zero,exp_zero,mul_one] at k0
  have ha := rpow_le_rpow_of_nonpos hs0 h1.le (neg_nonpos.mpr h.hd.le)
  have hb := lower hs (show 6 ≤ t by linarith) (h1.trans h2).le
  have hu := mul_nonneg (mul_nonneg h.hc.le (sub_nonneg.mpr h2.le))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  rw [he,hf,hg]
  linarith only [hr,hu,mul_nonneg (mul_nonneg h.hc.le (pos (show 6 ≤ t by linarith)).le) k0]
end EK.Minor
