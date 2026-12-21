import SmallCaps.SwitchCost

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

theorem aStar_pos (m : ℕ) : 0 < aStar m := by unfold aStar; positivity

theorem aStar_upper (hm : 0 < m) : (m:ℝ)*aStar m < 1/m := by
  unfold aStar
  field_simp
  linarith only [Nat.cast_nonneg m (α := ℝ)]

theorem V_drop (ho : Odd m) : V m - V (m+2) = m*u m^2*aStar m := by
  unfold aStar
  have he := V_step ho
  rw [V_formula m] at he ⊢
  field_simp
  linarith only [he]

theorem F_drop (ho : Odd m) (t : ℝ) :
    V m - Fval m t = 2*u m*loss m t - loss m t^2/m - R m t^2 := by
  have := ho.pos
  rw [V_formula,Fval_eq ho,loss]
  field_simp
  ring

theorem Roots.loss_id (h : Roots m x y) :
    (m:ℝ)*u m^2*aStar m = 2*u m*loss m y - loss m y^2/m - R m y^2 := by
  rw [← V_drop h.odd,← h.F,F_drop h.odd]

theorem Roots.loss_lower (h : Roots m x y) : m*u m*aStar m/2 < loss m y := by
  have hp := u_pos h.odd.pos
  have hr := R_positive m y
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h.loss_id,sq_pos_of_pos hr,show 0 ≤ loss m y^2/m by positivity]

theorem Roots.loss_unit (h : Roots m x y) (ht : y ≤ t) : loss m t < u m := by
  have hh := (level_mono h.odd).monotone ht
  have hl : u (m+2) < corr m t/m := h.floor.trans_le hh
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h.odd.pos
  rw [lt_div_iff₀ hp] at hl
  have hu := h.floor.trans (level_high h.odd y)
  unfold loss
  linarith only [hl,u_step h.odd,hu]

theorem Roots.loss_test (h : Roots m x y) (ht : y ≤ t) (ht' : 2 ≤ t)
    (ha : factor t ≤ a) (hb : loss m t ≤ m*u m*b) :
    (2-a-b)*loss m t ≤ m*u m*aStar m := by
  have h0 : (0:ℝ) < m := Nat.cast_pos.mpr h.odd.pos
  have hu := u_pos h.odd.pos
  have hd := loss_pos h.odd t
  have hw : V (m+2) ≤ Fval m t :=
    h.F.ge.trans ((Fval_mono h.odd).monotoneOn h.pos.le (h.pos.le.trans ht) ht)
  have hg : V m-Fval m t ≤ m*u m^2*aStar m := by
    rw [← V_drop h.odd]
    exact sub_le_sub_left hw _
  rw [F_drop h.odd] at hg
  have h1 : loss m t^2/m ≤ b*u m*loss m t := by
    rw [div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have h2 := (R_sq h.odd ht').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha hu.le) hd.le)
  apply le_of_mul_le_mul_left _ hu
  linarith only [h1,h2,hg]

theorem Roots.coarse (h : Roots m x y) (hm : 15 ≤ m) (ht : y ≤ t) (ht' : 2 ≤ t)
    (ha : factor t ≤ a) :
    (2-a-1/15)*loss m t ≤ m*u m*aStar m := by
  have hh : (15:ℝ) ≤ m := by exact_mod_cast hm
  apply h.loss_test ht ht' ha
  linarith only [h.loss_unit ht,mul_le_mul_of_nonneg_right hh (u_pos h.odd.pos).le]

theorem central_lower (ho : Odd m) (hm : 15 ≤ m) (ht : a ≤ 1-response t) (ha : 0 ≤ a) :
    7/4*u m*a ≤ loss m t := by
  have hh : (15:ℝ) ≤ m := by exact_mod_cast hm
  have hu := u_pos ho.pos
  have hg : 7/4*u m ≤ 2*u (m+2) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < m+1 by positivity)
    linarith only [u_step ho,mul_le_mul_of_nonneg_right hh hu.le,hu]
  exact (mul_le_mul hg ht ha (by have := u_pos (show 0 < m+2 by omega); positivity)).trans
    (central_loss ho _)

end SmallCaps.Switch

