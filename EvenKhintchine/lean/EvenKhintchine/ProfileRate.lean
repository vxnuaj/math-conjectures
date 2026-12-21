import EvenKhintchine.OuterSlope

noncomputable section
namespace EK.Transition
open Real Set Filter Topology MeasureTheory
variable {p q : ℝ} {m k : ℕ}

theorem A_lower (hp : p ∈ Icc (2:ℝ) 3) : 1/48 ≤ A p := by
  have hi := A0_int hp
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x : ℝ => x^(3-p)*A0 x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ x^(3-p)*A0 x
    unfold A0;positivity
  refine le_trans ?_ (setIntegral_mono_set (s:=Ioc 0 1) hi h0
    (Eventually.of_forall Ioc_subset_Ioi_self))
  have hh : (∫ x in Ioc (0:ℝ) 1, x / 24) = 1/48 := by
    rw [integral_div,← intervalIntegral.integral_of_le zero_le_one,integral_id]
    norm_num
  rw [← hh]
  refine setIntegral_mono_on ((Continuous.integrableOn_Icc (by fun_prop)).mono_set
    Ioc_subset_Icc_self) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
  intro x hx
  have ha : x ≤ x^(3-p) := by
    simpa using rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith [hp.1] : 3-p ≤ 1)
  have hb : 1/24 ≤ A0 x := by
    unfold A0
    have h : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    linarith [add_one_le_exp (-(x^2)/2)]
  exact (le_of_eq (show x/24=x*(1/24) by ring)).trans
    (mul_le_mul ha hb (by norm_num) (hx.1.le.trans ha))

theorem outer_lower (hp : p ∈ Icc (2:ℝ) 3) : 1/24 ≤ outerLimit p :=
  le_trans (by linarith [area_gt]) (outerLimit_bounds hp).1

def ratioConst := 96 * (8000*major + delConst + rayConst)
def Accurate (k : ℕ) := 4096 ≤ lengthE k ∧ ratioConst ≤ √(lengthO k)

theorem rayConst_nn : 0 ≤ rayConst := by
  have h := area_pos
  have h1 := drift_nn
  unfold rayConst
  exact mul_nonneg (by positivity) (tsum_nonneg dom_nn)

theorem ratioConst_pos : 0 < ratioConst := by
  unfold ratioConst;linarith only [major_nn,delConst_pos,rayConst_nn]

theorem eventually_accurate : ∀ᶠ k in atTop, Accurate k :=
  (lengthE_top.eventually (eventually_ge_atTop 4096)).and
    ((scale_top lengthO_top).eventually (eventually_ge_atTop ratioConst))

theorem H_error (hn : 4096 ≤ lengthE k) (hp : p ∈ Icc (2:ℝ) 3) :
    |Hbase (lengthE k) p-A p| ≤ 8000*major/√(lengthO k) := by
  have hh := drop_error hn (by decide : 1 ≤ 2) hp
  rw [Nat.cast_one,one_mul] at hh
  have h0 : 1 ≤ (lengthE k:ℝ) := by exact_mod_cast (show 1 ≤ lengthE k by omega)
  have h1 : 0 < (lengthO k:ℝ) := by unfold lengthO;positivity
  have h2 : (lengthO k:ℝ)=(lengthE k:ℝ)+1 := by simp [lengthO]
  have hs : √(lengthO k) ≤ 2*(lengthE k:ℝ) := by
    nlinarith only [h0,h1,h2,sq_sqrt h1.le]
  refine hh.trans ?_
  rw [div_le_div_iff₀ (by linarith : 0 < (lengthE k:ℝ)) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs major_nn]

theorem T_error (hn : 32 ≤ lengthE k) (hp : p ∈ Icc (2:ℝ) 3) :
    |Tbase (lengthE k) p-outerLimit p| ≤ (delConst+rayConst)/√(lengthO k) := by
  have h := dropped_tail hn (even_E k) (by decide : 1 ≤ 2) hp
  rw [Pattern.tail_abs _ hp.1] at h
  have ht : |Tbase (lengthE k) p-jumpRay (lengthO k) p| ≤ delConst/(lengthO k:ℝ) := by
    rw [Tbase,neg_sub_left,abs_neg]
    exact h
  have h0 : 1 ≤ (lengthO k:ℝ) := by exact_mod_cast (show 1 ≤ lengthO k by unfold lengthO;omega)
  have hs : √(lengthO k) ≤ (lengthO k:ℝ) := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) (lengthO k))]
  have hh := ray_error (by unfold lengthO;omega : 0 < lengthO k) (odd_O k) hp
  rw [add_div]
  exact (abs_sub_le _ (jumpRay (lengthO k) p) _).trans (add_le_add
    (ht.trans (div_le_div_of_nonneg_left delConst_pos.le (by positivity) hs)) hh)

theorem Accurate.lower (hk : Accurate k) (hp : p ∈ Icc (2:ℝ) 3) :
    1/96 ≤ Hbase (lengthE k) p ∧ 1/96 ≤ Tbase (lengthE k) p := by
  have h0 : 0 < √(lengthO k) := ratioConst_pos.trans_le hk.2
  have h1 : 8000*major/√(lengthO k) ≤ 1/96 := by
    rw [div_le_div_iff₀ h0 (by norm_num)]
    have h := hk.2;unfold ratioConst at h
    linarith only [h,rayConst_nn,delConst_pos]
  have h2 : (delConst+rayConst)/√(lengthO k) ≤ 1/96 := by
    rw [div_le_div_iff₀ h0 (by norm_num)]
    have h := hk.2;unfold ratioConst at h
    linarith only [h,major_nn]
  exact ⟨by linarith only [(abs_le.mp (H_error hk.1 hp)).1,h1,A_lower hp],
    by linarith only [(abs_le.mp (T_error (le_trans (by decide) hk.1) hp)).1,h2,outer_lower hp]⟩

theorem Accurate.error (hk : Accurate k) (hp : p ∈ Icc (2:ℝ) 3) :
    |ratio k p-profile p| ≤ ratioConst/√(lengthO k) := by
  obtain ⟨h1,h2⟩ := hk.lower hp
  have h3 := (log_lip (by norm_num : (0:ℝ)<1/96) h1 (by linarith [A_lower hp] : 1/96 ≤ A p)).trans
    (div_le_div_of_nonneg_right (H_error hk.1 hp) (by norm_num))
  have h4 := (log_lip (by norm_num : (0:ℝ)<1/96) h2
    (by linarith [outer_lower hp] : 1/96 ≤ outerLimit p)).trans
      (div_le_div_of_nonneg_right (T_error (le_trans (by decide) hk.1) hp) (by norm_num))
  rw [ratio,profile,sub_sub_sub_comm,ratioConst]
  exact (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq (by ring))
end EK.Transition
