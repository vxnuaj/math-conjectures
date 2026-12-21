import SmallCaps.SwitchDrop

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

theorem Roots.F_two (h : Roots m x y) (hm : 15 ≤ m) : 2 < y := by
  have ha : (m:ℝ)*aStar m < 1/15 := (aStar_upper h.odd.pos).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm))
  by_contra! hy
  have hu := u_pos h.odd.pos
  linarith only [h.coarse hm hy le_rfl at_two.2,central_lower h.odd hm at_two.1
    (by norm_num),mul_lt_mul_of_pos_right ha hu,hu]

theorem Roots.F_four (h : Roots m x y) (hm : 5000 ≤ m) : 4 < y := by
  have ha : (m:ℝ)*aStar m < 1/5000 := (aStar_upper h.odd.pos).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm))
  have hm' : 15 ≤ m := by omega
  by_contra! hy
  have hu := u_pos h.odd.pos
  linarith only [h.coarse hm' hy (by norm_num) at_four.2,central_lower h.odd hm'
    at_four.1 (by norm_num),mul_lt_mul_of_pos_right ha hu,hu]

theorem Roots.loss_half (h : Roots m x y) (hm : 15 ≤ m) :
    loss m y ≤ m*u m*aStar m := by
  have hh := (h.F_two hm).le
  have hf := (factor_mono Set.self_mem_Ici hh hh).trans at_two.2
  linarith only [h.coarse hm le_rfl hh hf,loss_pos h.odd y]

theorem Roots.loss_bound (h : Roots m x y) (hm : 15 ≤ m) (hf : factor y ≤ a) :
    (2-a-aStar m)*loss m y ≤ m*u m*aStar m :=
  h.loss_test le_rfl (h.F_two hm).le hf (h.loss_half hm)

theorem Roots.F_bracket (h : Roots m x y) (hm : 5000 ≤ m) :
    m*u m*aStar m/2 < loss m y ∧
    loss m y ≤ m*u m*aStar m/(2-1/400-aStar m) := by
  have hh := (h.F_four hm).le
  have hf : factor y ≤ 1/400 :=
    (factor_mono (show (2:ℝ) ≤ 4 by norm_num) (by linarith : 2 ≤ y) hh).trans at_four.2
  have ha : aStar m ≤ 1 := by
    unfold aStar
    apply div_le_self (by norm_num)
    nlinarith [Nat.cast_nonneg m (α := ℝ)]
  refine ⟨h.loss_lower,(le_div_iff₀ (by linarith : 0 < 2-1/400-aStar m)).mpr ?_⟩
  rw [mul_comm]
  exact h.loss_bound (by omega) hf

theorem Roots.F_gap (h : Roots m x y) : m*(u m-level m y) = loss m y := by
  unfold loss
  rw [(level_slope h.odd h.pos).2]
  ring

end SmallCaps.Switch

