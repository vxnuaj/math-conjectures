import EvenKhintchine.MomentsTen

/-! A cubic majorant on the range of a two-sign sum of variance one. -/
noncomputable section
namespace EK.Pair
open Real Set Finset Cube Five
variable {x d : ℝ}

private theorem third {f g h k : ℝ → ℝ} (df : D f g) (dg : D g h) (dh : D h k)
    (f1 : f 1 = 0) (f2 : f 2 = 0) (g1 : g 1 = 0)
    (hx : 0 < x) (hu : x < 2) (hn : x ≠ 1) (fx : f x = 0) :
    ∃ z, 0 < z ∧ k z = 0 := by
  rcases lt_or_gt_of_ne hn with h'|h'
  · obtain ⟨a,ha,fa⟩ := df.between hx h' fx f1
    obtain ⟨b,hb,fb⟩ := df.between zero_lt_one (by norm_num) f1 f2
    obtain ⟨c,hc,fc⟩ := dg.between (hx.trans ha.1) ha.2 fa g1
    obtain ⟨e,he,fe⟩ := dg.between zero_lt_one hb.1 g1 fb
    obtain ⟨z,hz,fz⟩ := dh.between ((hx.trans ha.1).trans hc.1) (hc.2.trans he.1) fc fe
    exact ⟨z,((hx.trans ha.1).trans hc.1).trans hz.1,fz⟩
  obtain ⟨a,ha,fa⟩ := df.between zero_lt_one h' f1 fx
  obtain ⟨b,hb,fb⟩ := df.between hx hu fx f2
  obtain ⟨c,hc,fc⟩ := dg.between zero_lt_one ha.1 g1 fa
  obtain ⟨e,he,fe⟩ := dg.between (zero_lt_one.trans ha.1) (ha.2.trans hb.1) fa fb
  obtain ⟨z,hz,fz⟩ := dh.between (zero_lt_one.trans hc.1) (hc.2.trans he.1) fc fe
  exact ⟨z,(zero_lt_one.trans hc.1).trans hz.1,fz⟩

def gain (d : ℝ) := (2:ℝ)^d-1
def model (d x : ℝ) := 1+d*(x-1)+(gain d-d)*(x-1)^2

theorem majorant (hd : 0 < d) (hu : d < 1) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    x^(1+d) ≤ x*model d x := by
  rcases hx.eq_or_lt with rfl|hx0
  · simp [zero_rpow (by positivity : (1:ℝ)+d ≠ 0)]
  rw [rpow_add hx0,rpow_one]
  apply mul_le_mul_of_nonneg_left _ hx
  by_cases hx1 : x = 1
  · simp [model,hx1]
  rcases hx'.eq_or_lt with rfl|hx2
  · unfold model gain;linarith only
  by_contra! hn
  let K := (model d x - x^d)/((x-1)^2*(x-2))
  have hN : (x-1)^2*(x-2)<0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)) (sub_neg.mpr hx2)
  have hk : 0 < K := div_pos_of_neg_of_neg (sub_neg.mpr hn) hN
  let A := 1-d+(gain d-d)+2*K
  let B := d-2*(gain d-d)-5*K
  let C := gain d-d+4*K
  let f := err A B C (-K) 0 0 d 1
  let g := err B (2*C) (3*(-K)) (4*0) (5*0) 0 (d-1) (1*d)
  have he (y : ℝ) : f y = model d y - y^d - K*((y-1)^2*(y-2)) := by
    unfold f err poly A B C model;ring
  have f1 : f 1 = 0 := by simp [he,model]
  have f2 : f 2 = 0 := by rw [he];unfold model gain;ring
  have g1 : g 1 = 0 := by unfold g err poly B C;rw [one_rpow];ring
  have fx : f x = 0 := by
    rw [he,show K*((x-1)^2*(x-2))=_ from div_mul_cancel₀ _ hN.ne,sub_self]
  obtain ⟨y,hy,hz⟩ := third (err_D A B C (-K) 0 0 d 1) (err_D _ _ _ _ _ _ _ _)
    (err_D _ _ _ _ _ _ _ _) f1 f2 g1 hx0 hx2 hx1 fx
  have hpos : 0 < 1*d*(d-1)*(d-1-1) := by
    rw [mul_assoc]
    exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  unfold err poly at hz
  linarith only [hk,hz,mul_pos hpos (rpow_pos_of_pos hy (d-1-1-1))]

theorem es_nn {n : ℕ} (a : Fin n → ℝ) :
    0 ≤ (es a).t ∧ 0 ≤ (es a).u ∧ 0 ≤ (es a).v := by
  induction n with
  | zero => simp [es]
  | succ n ih =>
    obtain ⟨ht,hu,hv⟩ := ih (drop a)
    simp only [es,ES.add]
    exact ⟨by positivity,by positivity,by positivity⟩

theorem gain_upper (hd : 0 < d) (hu : d < 1) : gain d ≤ d := by
  have h := rpow_one_add_le_one_add_mul_self (by norm_num : (-1:ℝ) ≤ 1) hd.le hu.le
  rw [one_add_one_eq_two] at h
  unfold gain;linarith

theorem low {n : ℕ} {a : Fin n → ℝ} (ha : energy a=1)
    (hs : ∑ i,|a i| ≤ √2) (hd : 0 < d) (hu : d < 1) :
    moment a (2*(1+d)) + 2*gain d*((∑ i,a i^4)-1/2) ≤ (2:ℝ)^d := by
  have h1 (s : Signs n) : value a s ^ 2 ≤ 2 := by
    have ht : |value a s| ≤ √2 := by
      refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ hs)
      apply sum_le_sum
      intro i _
      cases h : s i <;> simp [sign]
    simpa only [sq_abs,sq_sqrt (by norm_num : (0:ℝ)≤2)] using
      pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hh := avg_mono fun s => majorant hd hu (sq_nonneg _) (h1 s)
  have h2 : avg (fun s => (value a s^2)^(1+d)) = moment a (2*(1+d)) := by
    rw [← avg_pow,show 2*(1+d)/2=1+d by ring]
  have h3 : avg (fun s => value a s ^ 2 * model d (value a s ^ 2)) =
      1+gain d*(2-2*∑ i,a i^4)+(gain d-d)*48*(es a).v := by
    have he (y : ℝ) : y^2*model d (y^2) =
        y^2+gain d*(y^4-y^2)+(gain d-d)*(y^6-3*y^4+2*y^2) := by unfold model;ring
    have ht : (es a).t = 1 := (es_t a).trans ha
    obtain ⟨_,h4,h6,_⟩ := eval_moments a
    unfold pm m4 m6 at *
    rw [ht] at h4 h6
    simp only [he,avg_add,avg_mul,avg_sub,avg_sq,ha]
    rw [show avg (fun s => value a s^6)-3*avg (fun s => value a s^4)+2*1=48*(es a).v
      by linarith only [h4,h6],avg_fourth,ha]
    ring
  rw [h2,h3] at hh
  have hh' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gain_upper hd hu)) (es_nn a).2.2
  unfold gain at *
  linarith only [hh,hh']

end EK.Pair
