import EvenKhintchine.TwoSlots

noncomputable section
namespace EK.Strip
open Real Set Cube Finset
variable {n : ℕ} {p r x y s t : ℝ} {a : Fin n → ℝ} {i j : Fin n}

theorem lower_scale (hp : 2 < p) (hu : p ≤ 3) (hr : 0 < r) (hr' : r ≤ 2) :
    r^3/2 ≤ r^p := by
  rcases le_total r 1 with h|h
  · have h1 := rpow_le_rpow_of_exponent_ge hr h hu
    rw [show r^(3:ℝ) = r^3 by norm_cast] at h1
    linarith [show 0 ≤ r^3 by positivity]
  · have h1 := rpow_le_rpow_of_exponent_le h hp.le
    rw [rpow_two] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left hr' (sq_nonneg r)]

private theorem rescale {G P : ℝ} (hp : 2 < p) (hu : p ≤ 3)
    (hr : 0 < r) (hr' : r ≤ 2) (hP : r/40 ≤ P) (h : (s*t)^2 * P /750 ≤ G)
    (he : r^2*(s*t) = x^2-y^2) :
    (x^2-y^2)^2/120000 ≤ r^p/2 * G := by
  have h1 : (s*t)^2*r/30000 ≤ G := by
    linarith only [h,mul_le_mul_of_nonneg_left hP (sq_nonneg (s*t))]
  have h2 : r^3/4 ≤ r^p/2 := by linarith only [lower_scale hp hu hr hr']
  rw [← he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul h2 h1 (by positivity) (by positivity))

theorem step_gain (hb : Band n p) (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0)
    (hr : 0 < r) (hr' : r ≤ 2) (hy : 0 ≤ y) (hxy : y ≤ x)
    (he : r^2=2*(x^2+y^2)) (ha : energy a ≤ 1) (hx : ∀ i, |a i| ≤ x) :
    (x^2-y^2)^2/120000 ≤
      moment (slots a i j (r/2) (r/2)) p - moment (slots a i j x y) p := by
  have h1 : x ≤ (5/7)*r := by
    by_contra! h
    nlinarith only [pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0),he,
      sq_nonneg x,sq_nonneg y]
  have h2 (k) : |scaled a r k| ≤ 5/7 := by
    rw [scaled,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact (hx k).trans h1
  have h3 : r^2 * energy (scaled a r) ≤ 1 := by
    simp only [energy,scaled,div_pow,← sum_div,mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)]
    exact ha
  let s := (x+y)/r
  let t := (x-y)/r
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hr.le,(div_le_one hr).mpr (by nlinarith [sq_nonneg (x-y)])⟩
  have hlt : t ≤ s := div_le_div_of_nonneg_right (by linarith) hr.le
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxy) hr.le,hlt.trans hs.2⟩
  have he' : s^2+t^2=1 := by
    unfold s t
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity)];linarith
  rw [pair_gain hij hi hj hr]
  refine rescale hb.1 hb.2.1 hr hr' (center_lower h2 hr hr' h3)
    (average_gain hb h2 hs ht he' hlt) ?_
  field_simp;ring

def boosted (a : Fin n → ℝ) (p : ℝ) := moment a p + fourth a/100000

theorem step_strict (hb : Band n p) (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0)
    (hy : 0 ≤ y) (hxy : y < x) (ha : ∑ k, slots a i j x y k^2 = 1)
    (hx : ∀ k, |a k| ≤ x) :
    ∃ b : Fin n → ℝ, ∑ k,b k^2 = 1 ∧ boosted (slots a i j x y) p < boosted b p := by
  have ht := hy.trans_lt hxy
  let r := √(2*(x^2+y^2))
  have hr : 0 < r := by unfold r;positivity
  have he : r^2=2*(x^2+y^2) := sq_sqrt (by positivity)
  rw [slots_pow hij hi hj _ _ (by decide)] at ha
  change energy a+x^2+y^2=1 at ha
  have hr' : r ≤ 2 := by nlinarith [energy_nn a]
  have hh := step_gain hb hij hi hj hr hr' hy hxy.le he
    (by nlinarith [sq_nonneg x,sq_nonneg y]) hx
  refine ⟨slots a i j (r/2) (r/2),?_,?_⟩
  · rw [slots_pow hij hi hj _ _ (by decide)]
    unfold energy at ha;linarith
  · unfold boosted fourth
    rw [slots_pow hij hi hj _ _ (by decide),slots_pow hij hi hj _ _ (by decide)]
    have h0 : 0 < x^2-y^2 := by nlinarith
    linarith only [congrArg (fun z => z^2) he,sq_pos_of_pos h0,hh]

end EK.Strip
