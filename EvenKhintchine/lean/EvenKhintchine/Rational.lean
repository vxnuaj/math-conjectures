import EvenKhintchine.Residual

noncomputable section
namespace EK.Minor

def L (s : ℝ) := (1253/(s+1)+165/(s+15)-681/s)/10000
def slope (s : ℝ) := (681/s^2-1253/(s+1)^2-165/(s+15)^2)/10000
private def f (a s : ℝ) := s/(s+a)
private def H (s n : ℝ) := 1253*f 1 s*f 1 n + 165*f 15 s*f 15 n - 681

variable {s t n : ℝ}
private lemma f_inc {a : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : s ≤ t) :
    f a s ≤ f a t := by
  have := hs.trans_le ht
  unfold f
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht ha.le]

private lemma h_inc {m : ℝ} (hs : 0 < s) (hn : 0 < n) (ht : s ≤ t) (hm : n ≤ m) :
    H s n ≤ H t m := by
  have := hs.trans_le ht
  have := hn.trans_le hm
  unfold H
  have hf (a x : ℝ) (ha : 0 < a) (hx : 0 < x) : 0 ≤ f a x := by unfold f; positivity
  gcongr <;> first | exact f_inc (by norm_num) hs ht | exact f_inc (by norm_num) hn hm |
    exact hf _ _ (by norm_num) (by linarith) |
    (apply mul_nonneg (by norm_num); exact hf _ _ (by norm_num) (by linarith))

private lemma secant (hs : 0 < s) (hn : 0 < n) :
    (L s-L n)*(s*n*10000) = (n-s)*H s n := by
  have h (a : ℝ) (ha : 0 < a) :
      (1/(s+a)-1/(n+a))*(s*n) = (n-s)*f a s*f a n := by
    unfold f; field_simp; ring
  have h0 : (1/s-1/n)*(s*n) = n-s := by field_simp
  unfold L H
  simp only [div_eq_mul_inv] at h h0 ⊢
  linarith only [h 1 (by norm_num),h 15 (by norm_num),h0]

theorem lower (hs : 17/10 ≤ s) (hn : 6 ≤ n) (hle : s ≤ n) : L n ≤ L s := by
  have h : 0 ≤ H s n := le_trans (by norm_num [H,f])
    (h_inc (by norm_num : (0:ℝ)<17/10) (by norm_num : (0:ℝ)<6) hs hn)
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have he := secant hs' hn'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸
    mul_nonneg (sub_nonneg.mpr hle) h : 0 ≤ (L s-L n)*(s*n*10000)) (by positivity))

theorem pos (hn : 6 ≤ n) : 0 < L n := by
  have hn' : 0 < n := by linarith
  have h : 681 < 1253*f 1 n := by
    linarith only [f_inc (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<6) hn,
      show f 1 6 = 6/7 by norm_num [f]]
  unfold f at h
  unfold L
  apply div_pos _ (by norm_num)
  apply pos_of_mul_pos_left _ hn'.le
  have he : 681/n*n = 681 := div_mul_cancel₀ _ hn'.ne'
  have he2 : 0 < 165/(n+15)*n := by positivity
  simp only [div_eq_mul_inv] at h he he2 ⊢
  linarith only [h,he,he2]

theorem tangent (hs : 3 ≤ s) (hn : 6 ≤ n) : L n + slope n*(s-n) ≤ L s := by
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have hh : 681 ≤ 1253*f 1 s*(f 1 n)^2+165*f 15 s*(f 15 n)^2 := by
    apply le_trans (show (681:ℝ) ≤ 1253*f 1 3*(f 1 6)^2+165*f 15 3*(f 15 6)^2 by norm_num [f])
    have h1 : 0 ≤ f 1 n := by unfold f; positivity
    have h2 : 0 ≤ f 15 n := by unfold f; positivity
    gcongr <;> first | exact f_inc (by norm_num) (by norm_num) hs |
      exact f_inc (by norm_num) (by norm_num) hn | (norm_num [f] <;> positivity)
  have h (a : ℝ) (ha : 0 < a) :
      (1/(s+a)-1/(n+a)+1/(n+a)^2*(s-n))*(s*n^2) = (s-n)^2*f a s*(f a n)^2 := by
    unfold f; field_simp; ring
  have h0 : (1/s-1/n+1/n^2*(s-n))*(s*n^2) = (s-n)^2 := by field_simp; ring
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < s*n^2 by positivity)
  unfold L slope
  simp only [div_eq_mul_inv] at h h0 ⊢
  linarith only [h 1 (by norm_num),h 15 (by norm_num),h0,
    mul_le_mul_of_nonneg_left hh (sq_nonneg (s-n))]

private lemma middle (hs : 22/10 ≤ s) (hs' : s < 3) : L 6+182/100000 ≤ L s := by
  have h : H s (22/10) ≤ 0 := (h_inc (by linarith) (by norm_num) hs'.le le_rfl).trans
    (by norm_num [H,f])
  have he := secant (by linarith : 0 < s) (by norm_num : (0:ℝ)<22/10)
  have hp : 0 ≤ (L s-L (22/10))*(s*(22/10)*10000) := by
    rw [he]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h
  have := nonneg_of_mul_nonneg_left hp (by linarith)
  exact le_trans (by norm_num [L]) (sub_nonneg.mp this)

theorem pair {r : ℝ} (hs : 17/10 ≤ s) (hn : 6 ≤ n) (h : s < n) (ht : n < t)
    (hr : 0 ≤ r) (h1 : s ≤ 22/10 → 11/1000 ≤ r)
    (h2 : 22/10 ≤ s → s ≤ 3 → 4/1000 ≤ r) :
    0 ≤ (t-n)*(L s-L n)+(n-s)*(L t-L n)+(t-n)*(n-s)/(t-s)*r := by
  rcases le_or_gt 3 s with hu|hu
  · exact tangent_pair h ht hr (tangent hu hn) (tangent (by linarith) hn)
  have ht6 : 6 < t := hn.trans_lt ht
  apply small_pair (u:=L 6) hs hu hn ht (lower hs le_rfl (by linarith))
    (fun h => middle h hu) (by norm_num [L]) (pos ht6.le).le _ _ h1 (fun h => h2 h hu.le)
  · linarith only [tangent (show 3 ≤ t by linarith) (le_refl 6),
      mul_le_mul_of_nonneg_right (show -slope 6 ≤ 73/100000 by norm_num [slope])
        (sub_nonneg.mpr ht6.le)]
  · linarith only [mul_le_mul_of_nonneg_left (tangent (show (3:ℝ) ≤ 6 by norm_num) hn)
        (sub_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_left (tangent (show 3 ≤ t by linarith) hn) (sub_nonneg.mpr hn)]
end EK.Minor
