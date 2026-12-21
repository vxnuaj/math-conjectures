import EvenKhintchine.FourExact
import EvenKhintchine.HCost

noncomputable section
namespace EK.Tie
open Real Finset Cube Hilbert
variable {n : ℕ} {t u a b : Fin n → ℝ}

theorem intersection {c d : ℝ} (hc : c ≤ 1/2) (hd : 0 < d) (he : d ≤ c)
    (ht : energy t=1) (hu : energy u=1) (hs : supported t c) (hv : supported u d) :
    (∑ i,(t i^2-u i^2)^2) ≤ (∑ i,(t i-u i)^2)/2 := by
  have hc' := hd.trans_le he
  let S := ∑ i,t i^2*u i^2
  have h1 : S ≤ d := by
    have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (show u i^2 ≤ d from (hv i).elim (fun h => h.le.trans hd.le) fun h => h.le) (sq_nonneg (t i))
    rwa [← sum_mul,show ∑ i,t i^2=1 from ht,one_mul] at hh
  have hi (i) : 2*c*d*(t i*u i) ≤ (c+d)*(t i^2*u i^2) := by
    rcases hs i with h0|h0
    · rw [sq_eq_zero_iff.mp h0];simp
    rcases hv i with h2|h2
    · rw [sq_eq_zero_iff.mp h2];simp
    rw [h0,h2]
    have hh : 2*(t i*u i) ≤ c+d := by linarith only [sq_nonneg (t i-u i),h0,h2]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hc'.le hd.le)]
  have h2 := sum_le_sum (s:=univ) fun i _ => hi i
  rw [← mul_sum,← mul_sum] at h2
  have h3 : 0 ≤ c+d-4*c*d := by
    linarith only [he,mul_le_mul_of_nonneg_right hc hd.le]
  have h4 : c+d-2*S+(∑ i,t i*u i) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*c*d)
    have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le (sub_nonneg.mpr he))
      (by linarith : 2*c-1 ≤ 0)
    change 2*c*d*(∑ i,t i*u i) ≤ (c+d)*S at h2
    linarith only [hh,h2,mul_le_mul_of_nonneg_left h1 h3]
  have h5 (i) : (t i^2-u i^2)^2=t i^4+u i^4-2*(t i^2*u i^2) := by ring
  have h6 (i) : (t i-u i)^2=t i^2+u i^2-2*(t i*u i) := by ring
  simp only [h5,h6,sum_add_distrib,sum_sub_distrib,← mul_sum,nz_fourth ht hs,
    nz_fourth hu hv,show ∑ i,t i^2=1 from ht,show ∑ i,u i^2=1 from hu]
  unfold S at h4
  linarith only [h4]

theorem target.level (h : target t) : ∃ c, 0 < c ∧ c ≤ 1/2 ∧ supported t c := by
  rcases h.2.2 with h|h
  · exact ⟨_,by norm_num,by norm_num,h⟩
  exact ⟨_,by norm_num,by norm_num,h⟩

theorem square_difference (ht : target t) (hu : target u) :
    (∑ i,(t i^2-u i^2)^2) ≤ (∑ i,(t i-u i)^2)/2 := by
  obtain ⟨c,hc,hc',hs⟩ := ht.level
  obtain ⟨d,hd,hd',hv⟩ := hu.level
  rcases le_total d c with he|he
  · exact intersection hc' hd he ht.1 hu.1 hs hv
  simpa only [sub_sq_comm (u _ ^2),sub_sq_comm (u _)] using
    intersection hd' hc he hu.1 ht.1 hv hs

theorem squaring (ha : energy a = 1) (ht : target t) :
    ∑ i,(a i^2-t i^2)^2 ≤ 4*distance a t := by
  rw [distance,mul_sum]
  apply sum_le_sum
  intro i _
  have h1 := Five.unit_bound (a:=fun i => |a i|) (by simpa [energy] using ha) i
  have h2 := Five.unit_bound ht.1 i
  have h3 : (|a i|+t i)^2 ≤ 4 := by nlinarith [ht.2.1 i,abs_nonneg (a i)]
  rw [← sq_abs (a i),sq_sub_sq,mul_pow]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

theorem dispersion (ha : energy a = 1) (hb : energy b = 1) (ht : target t) (hu : target u) :
    ∑ i,(a i^2-b i^2)^2 ≤ 3/2*angleLoss a b + 56*(distance a t+distance b u) := by
  have h0 := via_refs (fun i => a i^2) (fun i => b i^2) (fun i => t i^2) (fun i => u i^2)
  have h1 := via_refs t u (fun i => |a i|) (fun i => |b i|)
  simp only [sub_sq_comm (t _) |(_ : ℝ)|,sub_sq_comm (u _) |(_ : ℝ)|] at h1
  have h2 : (∑ i,(t i-u i)^2) ≤ 6/5*2*angleLoss a b + 12*(distance a t+distance b u) := by
    unfold distance
    linarith only [h1,lengths_cost ha hb]
  linarith only [h0,h2,square_difference ht hu,squaring ha ht,squaring hb hu,
    angle_nn ha hb,distance_nn a t,distance_nn b u]

end EK.Tie
