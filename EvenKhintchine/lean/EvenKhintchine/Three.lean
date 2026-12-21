import EvenKhintchine.EntropyFour
import EvenKhintchine.Binomial

noncomputable section
namespace EK.Transition
open Filter Topology Real Set

def ratio3 (p : ℝ) := ((3:ℝ)/2)^(p/2) + 3*((1:ℝ)/6)^(p/2)

private theorem three_formula {p : ℝ} (hp : 0 < p) :
    moment (flat 3) p - moment (flat 2) p = (2:ℝ)^(p/2)/4*(ratio3 p-2) := by
  have h (n k : ℕ) (hn : 0 < n) : countTerm n p k =
      (((n:ℝ)-2*k)^2/n)^(p/2) := by
    unfold countTerm
    rw [show ((n:ℝ)-2*k)^2/n = |((n:ℝ)-2*k)/√n|^2 by
      rw [sq_abs,div_pow,sq_sqrt (by positivity)],← rpow_natCast_mul (abs_nonneg _)]
    norm_num; ring_nf
  have he : (2:ℝ)^(p/2)*ratio3 p = (3:ℝ)^(p/2)+3*((1:ℝ)/3)^(p/2) := by
    rw [ratio3,mul_add,mul_left_comm _ (3:ℝ),← mul_rpow (by norm_num) (by norm_num),
      ← mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [binomial,binomial]
  norm_num [Finset.sum_range_succ,h 3 _ (by decide),h 2 _ (by decide),Nat.choose,
    zero_rpow (by positivity : p/2 ≠ 0)]
  linarith only [he]

private theorem ratio3_strict : StrictConvexOn ℝ Set.univ ratio3 := by
  have h (x : ℝ) (hx : 0 < x) (hx' : log x ≠ 0) :
      StrictConvexOn ℝ Set.univ (fun p : ℝ => x^(p/2)) := by
    refine ⟨convex_univ,?_⟩
    intro u _ v _ huv a b ha hb hab
    simp only [rpow_def_of_pos hx,smul_eq_mul]
    rw [show log x*((a*u+b*v)/2) = a*(log x*(u/2)) + b*(log x*(v/2)) by ring]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) (fun he =>
      huv (by linarith [mul_left_cancel₀ hx' he])) ha hb hab
  refine ⟨convex_univ,?_⟩
  intro u hu v hv huv a b ha hb hab
  have h1 := (h (3/2) (by norm_num) (log_pos (by norm_num)).ne').2 hu hv huv ha hb hab
  have h2 := (h (1/6) (by norm_num) (log_neg (by norm_num) (by norm_num)).ne).2 hu hv huv ha hb hab
  simp only [ratio3,smul_eq_mul] at *
  linarith

private theorem neg3 : ∃ p ∈ Ioo (2:ℝ) 3, ratio3 p < 2 := by
  have h : HasDerivAt ratio3
      (log (3/2)*(1/2)*(3/2) + 3*(log (1/6)*(1/2)*(1/6))) 2 := by
    have hd := (hasDerivAt_id' (2:ℝ)).div_const 2
    unfold ratio3
    simpa only [div_self (two_ne_zero (α:=ℝ)), rpow_one] using! (HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 3/2) hd).add
      ((HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 1/6) hd).const_mul 3)
  have hn : log (3/2)*(1/2)*(3/2) + 3*(log (1/6)*(1/2)*(1/6)) < 0 := by
    have hh := log_neg (by norm_num : (0:ℝ) < (3/2)^3*(1/6)) (by norm_num)
    rw [log_mul (by norm_num) (by norm_num),log_pow] at hh
    push_cast at hh
    linarith
  obtain ⟨t,ht,hu,hv⟩ := ((h.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  change 0 < t at hu
  change t < 1 at hv
  have he : ratio3 2 = 2 := by norm_num [ratio3]
  simp only [smul_eq_mul,he] at ht
  exact ⟨2+t,⟨by linarith,by linarith⟩,sub_neg.mp (neg_of_mul_neg_right ht (by positivity))⟩

theorem three_crossing : ∃ q, Crossing 2 q := by
  obtain ⟨s,hs,hh⟩ := neg3
  have hu : 2 < ratio3 3 := by
    rw [ratio3]
    have h (x : ℝ) (hx : 0 < x) : x^((3:ℝ)/2) = x*√x := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num, rpow_add hx,rpow_one,sqrt_eq_rpow]
    rw [h _ (by norm_num),h _ (by norm_num)]
    have ha : (122:ℝ)/100 ≤ √(3/2) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hb : (4:ℝ)/10 ≤ √(1/6) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hc : Continuous ratio3 := by unfold ratio3; fun_prop (disch := norm_num)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hs.2.le hc.continuousOn
    (show (2:ℝ) ∈ Icc _ _ from ⟨hh.le,hu.le⟩)
  have hq' : q ∈ Ioo (2:ℝ) 3 :=
    ⟨hs.1.trans_le hq.1, lt_of_le_of_ne hq.2 (by rintro rfl;linarith)⟩
  have hm := (strictConvexOn_iff_slope_strict_mono_adjacent.mp ratio3_strict).2
  have h2 : ratio3 2 = 2 := by norm_num [ratio3]
  refine ⟨q,hq',?_,?_,?_⟩
  · intro p hp hpq
    have h := hm (mem_univ _) (mem_univ _) hp hpq
    rw [he,h2] at h
    have hn : ratio3 p < 2 := by
      by_contra! hh'
      exact not_lt.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hh') (sub_nonneg.mpr hpq.le)) (div_nonneg
        (sub_nonneg.mpr hh') (sub_nonneg.mpr hp.le))) h
    apply sub_neg.mp
    rw [three_formula (by linarith)]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hn)
  · exact sub_eq_zero.mp (by rw [three_formula (by linarith [hq'.1]),he,sub_self,mul_zero])
  · intro p hp _
    have h := hm (mem_univ _) (mem_univ _) hq'.1 hp
    rw [he,h2,sub_self,zero_div] at h
    rw [lt_div_iff₀ (sub_pos.mpr hp),zero_mul] at h
    have hn := h
    apply sub_pos.mp
    rw [three_formula (by linarith [hq'.1])]
    exact mul_pos (by positivity) hn
end EK.Transition
