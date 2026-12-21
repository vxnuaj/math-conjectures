import Covering.Expense

/-! A finite estimate for the density, including the zero-tilt endpoint
in the one-hit problem. -/
noncomputable section
open Real
namespace Cube.Focus

variable {r q d n l t h : ℕ} [NeZero q] {C : ℝ}

theorem allowance (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q)
    (hl : l ≤ d) (hn : d ≤ n) (ht : t ≤ number q d l)
    (hb : h ≤ left q (d-l) (radius r d))
    (hc : 1 ≤ C) (hw : ∀ j, weight q d h (left q (d-l) (radius r d)) j ≤ C)
    (hH : 0 < size q d l h)
    (cx : C*((t-1:ℕ):ℝ) ≤ err r*size q d l h)
    (hN : ((t-1:ℕ):ℝ)*(d+1:ℝ)^2 ≤ err r*number q d l) :
    (number q d l:ℝ)*density q n d l t ≤
      (1+20*err r)*(√((t-1:ℕ):ℝ)+√(C*bill q d l r))^2 := by
  let L := length r d
  let b := left q (d-l) (radius r d)
  let c := right q (d-l) (radius r d)
  let R := width q l c L L
  let e := reserve q d
  have cp := zero_lt_one.trans_le hc
  have dp : 0 < d := lt_of_lt_of_le (show 0 < r by omega) (dim_low hr hd)
  have de : d ≤ e := Nat.le_mul_of_pos_right _ (by omega : 0 < digits q+1)
  have ep := dp.trans_le de
  have epos := err_pos hr
  have np : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hl)
  have pe : entropy d R e C ≤ C*bill q d l r := price hr hd hq hl cp.le
  have ey : 0 < entropy d R e C := by
    have : 0 < log 2 := log_pos (by norm_num)
    unfold entropy
    positivity
  apply minimize (Nat.cast_nonneg _) (ey.trans_le pe) (by positivity)
  intro u hu
  obtain ⟨bc,wc⟩ := widths q (d-l) (radius r d)
  have he := sufficient hr cp hu hb hw hq bc ep np (Nat.cast_pos.mpr hH)
    (central_mass hr hd hq hl) hN cx L L
  have hsol := (density_bound hn hl ht).mpr (two_stage (Fin n) he (length_pos r d))
  apply (mul_le_mul_of_nonneg_left hsol np.le).trans
  apply (economy hr hd wc np (by exact_mod_cast number_le q d l : (number q d l:ℝ) ≤ 2^e)
    (offer_large hc hu de t R)).trans
  unfold offer
  gcongr

theorem anchor_zero (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q)
    (hl : l ≤ d) (hn : d ≤ n) (ht : t ≤ number q d l)
    (cx : ((t-1:ℕ):ℝ) ≤ err r*d.choose l)
    (hN : ((t-1:ℕ):ℝ)*(d+1:ℝ)^2 ≤ err r*number q d l) :
    (number q d l:ℝ)*density q n d l t ≤
      (1+20*err r)*(√((t-1:ℕ):ℝ)+√(bill q d l r))^2 := by
  have hw (j) : weight q d 0 (left q (d-l) (radius r d)) j ≤ 1 := by
    unfold weight
    split <;> simp
  have hh := Nat.choose_pos hl
  rw [← size_zero q] at hh cx
  simpa only [one_mul] using allowance hr hd hq hl hn ht (Nat.zero_le _)
    le_rfl hw hh (by rw [one_mul]; exact cx) hN

theorem single (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q)
    (hl : l ≤ d) (hn : d ≤ n) :
    (number q d l:ℝ)*density q n d l 1 ≤ (1+20*err r)*bill q d l r := by
  have ep := err_pos hr
  have bp : 0 ≤ bill q d l r := by
    simpa using (entropy_nn _ _ _ (show (0:ℝ) ≤ 1 by norm_num)).trans
      (price hr hd hq hl (by norm_num))
  simpa [sq_sqrt bp] using anchor_zero hr hd hq hl hn (show 1 ≤ number q d l from number_pos hl)
    (by simp; positivity) (by simp; positivity)

end Cube.Focus
