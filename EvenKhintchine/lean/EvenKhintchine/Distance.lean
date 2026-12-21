import EvenKhintchine.Separation

noncomputable section
namespace EK.Cert
open Real MeasureTheory Set Minor
variable {n p s t c x : ℝ} {i l h b : ℕ}

private theorem weight_lower (hp : 2 < p) (hq : p < 3) (hn : 6 ≤ n)
    (hc : c ≤ ((6:ℝ)/5)^(-delta p)) (hx : 268/100 ≤ x) :
    c*n^(-delta p)*(268/100) ≤ wt p x * x^4 := by
  have hn0 : 0 < n := by linarith
  have hx0 : 0 < x := by linarith
  have hd : 0 < delta p := by unfold delta; linarith
  have h := mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le (-delta p))
  rw [← mul_rpow (by norm_num) hn0.le] at h
  have hh := rpow_le_rpow_of_nonpos (by norm_num : 0 < ((268:ℝ)/100)^2)
    (show ((268:ℝ)/100)^2 ≤ 6/5*n by linarith) (neg_nonpos.mpr hd.le)
  apply le_trans (mul_le_mul_of_nonneg_right (h.trans hh) (by norm_num))
  unfold wt
  rw [← rpow_natCast x 4,← rpow_add hx0,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 268/100),
    ← rpow_add_one (by norm_num : (268:ℝ)/100 ≠ 0)]
  push_cast
  unfold delta
  rw [show 2*(-((p-2)/2))+1 = -1-p+4 by ring]
  exact rpow_le_rpow (by norm_num) hx (by linarith)

def sep (p s t x : ℝ) := wt p x * (wave s x-wave t x)^2

private theorem sep_cell (hp : 2 < p) (hq : p < 3) (hn : 6 ≤ n)
    (hc : c ≤ ((6:ℝ)/5)^(-delta p)) (hs : Block s l h b) (ht : 6 ≤ t)
    (hi : 108 ≤ i) (hx : point i ≤ x) (hy : x ≤ point (i+1)) :
    c*n^(-delta p)*(268/100)*sc (term l h b i) ≤ sep p s t x := by
  have hx' : 268/100 ≤ x := by
    unfold point at hx
    have h : (108:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hx0 : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_right (weight_lower hp hq hn hc hx') (sc_nn (term l h b i))
  apply le_trans h1
  rw [mul_assoc, mul_comm (x^4)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hy 4) (sc_nn _)).trans (cell hs ht hx hy))
    (rpow_nonneg hx0.le _)

theorem dist_grid (hp : 2 < p) (hq : p < 3) (hn : 6 ≤ n)
    (hc : c ≤ ((6:ℝ)/5)^(-delta p)) (hs : Block s l h b) (hs' : 1 ≤ s) (ht : 6 ≤ t) :
    c*n^(-delta p)*(268/4000)*sc (total l h b 132) ≤
      constant p * ∫ x, (wave s x-wave t x)^2 ∂nu p := by
  obtain ⟨hI,he⟩ := normalize hp hq (wave_distance (scale_law hp hq) hs' (show 1 ≤ t by linarith))
  rw [← he]
  have hi : IntegrableOn (sep p s t) (Ioi 0) := hI
  have ha : 0 < point 108 := by norm_num [point]
  have hb : 0 ≤ᵐ[volume.restrict (Ioi 0)] sep p s t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (rpow_nonneg (le_of_lt hx) _) (sq_nonneg _)
  have hu (m : ℕ) : Ioc (point 108) (point (108+m)) ⊆ Ioi 0 :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)
  suffices ∀ m : ℕ, c*n^(-delta p)*(268/4000)*sc (total l h b m) ≤
      ∫ x in Ioc (point 108) (point (108+m)), sep p s t x from
    (this _).trans (setIntegral_mono_set hi hb (Filter.Eventually.of_forall (hu 132)))
  intro m
  induction m with
  | zero => simp [total,sc]
  | succ m ih =>
    let j := 108+m
    have hj : 108 ≤ j := by unfold j;omega
    have hl : point 108 ≤ point j := by unfold point;gcongr
    have hr : point (j+1) = point j + 1/40 := by unfold point; push_cast;ring
    have hm : point j ≤ point (j+1) := by linarith
    have hh := hi.mono_set (show Ioc (point j) (point (j+1)) ⊆ Ioi 0 from
      Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (ha.le.trans hl)))
    rw [total,sc_add,mul_add,← Nat.add_assoc 108 m 1,← Ioc_union_Ioc_eq_Ioc hl hm,
      setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
        measurableSet_Ioc (hi.mono_set (hu m)) hh]
    apply add_le_add ih
    have hstep : (∫ _x in Ioc (point j) (point (j+1)),
        c*n^(-delta p)*(268/100)*sc (term l h b j)) =
        c*n^(-delta p)*(268/4000)*sc (term l h b j) := by
      rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hm),smul_eq_mul,hr]
      ring
    rw [← hstep]
    exact setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hh measurableSet_Ioc
      fun x hx => sep_cell hp hq hn hc hs ht hj hx.1.le hx.2

theorem distance (hp : 2 < p) (hq : p < 3) (hn : 6 ≤ n)
    (hc : c ≤ ((6:ℝ)/5)^(-delta p)) (hc0 : 0 < c)
    (hs : 17/10 ≤ s) (ht : 6 ≤ t) :
    let r := constant p * (∫ x, (wave s x-wave t x)^2 ∂nu p) / (c*n^(-delta p))
    0 ≤ r ∧ (s ≤ 22/10 → 11/1000 ≤ r) ∧ (22/10 ≤ s → s ≤ 3 → 4/1000 ≤ r) := by
  have hn' : 0 < n := by linarith
  have hd : 0 < c*n^(-delta p) := by positivity
  have hh (l h b : ℕ) (hu : Block s l h b) (k : ℕ) (hk : k*4000 ≤ 268*total l h b 132) :
      sc k * (c*n^(-delta p)) ≤ constant p * ∫ x, (wave s x-wave t x)^2 ∂nu p := by
    apply le_trans _ (dist_grid hp hq hn hc hu (by linarith) ht)
    rw [mul_comm, mul_assoc _ (268/4000:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hk' : (k:ℝ)*4000 ≤ 268*(total l h b 132:ℝ) := by exact_mod_cast hk
    unfold sc W; push_cast;linarith
  dsimp only
  refine ⟨div_nonneg (mul_nonneg (constant_pos hp hq).le
    (integral_nonneg fun x => sq_nonneg _)) hd.le,?_,?_⟩
  · intro h1
    have hu : Block s 1303 1484 11 := by
      constructor <;> norm_num
      · exact le_sqrt_of_sq_le (by linarith)
      · rw [sqrt_le_iff];constructor <;> linarith
      all_goals linarith
    rw [le_div_iff₀ hd,show (11:ℝ)/1000 = sc 11000000 by norm_num [sc,W]]
    exact hh _ _ _ hu _ first
  · intro h1 h2
    have hu : Block s 1483 1733 15 := by
      constructor <;> norm_num
      · exact le_sqrt_of_sq_le (by linarith)
      · rw [sqrt_le_iff];constructor <;> linarith
      all_goals linarith
    rw [le_div_iff₀ hd,show (4:ℝ)/1000 = sc 4000000 by norm_num [sc,W]]
    exact hh _ _ _ hu _ second
end EK.Cert
