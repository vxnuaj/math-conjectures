module
public import PlanarCover.OrderBalance
import Mathlib.Tactic.FieldSimp
/-! The equality deductions at the fixed-order leading constant. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands.Specimen
open Filter Topology Real

private lemma tendsto_small_sq {f g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 0))
    (v : ∀ᶠ n in atTop, (f n)^2 ≤ g n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have t := h.sqrt
  rw [Real.sqrt_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun n => abs_nonneg _) ?_
  filter_upwards [v] with n hn
  exact (Real.sqrt_sq_eq_abs (f n)).symm.trans_le (Real.sqrt_le_sqrt hn)

variable {z : ℕ → Specimen}

private lemma tendsto_core (o : Tendsto (fun i => (z i).N) atTop atTop)
    (h : Tendsto (fun i => (z i).rate) atTop (𝓝 (1/12))) :
    Tendsto (fun i => (z i).core) atTop (𝓝 (1/12)) := by
  have m := h.sub ((small_remainder.comp o).const_mul 2)
  rw [mul_zero,sub_zero] at m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' m h
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
  · simp only [Function.comp_apply,rate,core,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(z i).C_le]) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (z i).C_pos.le) (by positivity)

theorem order_stability (o : Tendsto (fun i => (z i).N) atTop atTop)
    (h : Tendsto (fun i => (z i).rate) atTop (𝓝 (1/12))) :
    Tendsto (fun i => (z i).X) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (z i).Y) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => ((z i).D:ℝ)/((z i).N:ℝ)^(1/3:ℝ)) atTop (𝓝 1) := by
  have t := tendsto_core o h
  have e : ∀ᶠ i in atTop, 0 < (z i).core := t.eventually (lt_mem_nhds (by norm_num))
  have m := tendsto_const_nhds (x := (1:ℝ)) |>.sub ((t.const_mul 12).pow 3)
  norm_num at m
  have a : Tendsto (fun i => (z i).X - (z i).Y) atTop (𝓝 0) :=
    tendsto_small_sq m (e.mono fun i j => ((z i).defect j).2.2.1)
  have b : Tendsto (fun i => 1-3*(z i).A) atTop (𝓝 0) :=
    tendsto_small_sq m (e.mono fun i j => ((z i).defect j).2.2.2)
  have u : Tendsto (fun i => (z i).X + (z i).Y) atTop (𝓝 1) := by
    have p := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp o).inv_tendsto_atTop
    have q := tendsto_const_nhds (x := (1:ℝ)) |>.sub (p.const_mul 2)
    rw [mul_zero,sub_zero] at q
    apply q.congr'
    filter_upwards [e] with i hi
    have np := (z i).N_pos
    simp only [X,Y,Function.comp_apply,Pi.inv_apply]
    field_simp
    linarith only [((z i).defect hi).1]
  have l : Tendsto (fun i => (z i).X) atTop (𝓝 (1/2)) := by
    have p := (u.add a).div_const 2
    rw [add_zero] at p
    exact p.congr fun _ => by ring
  have r : Tendsto (fun i => (z i).Y) atTop (𝓝 (1/2)) := by
    have p := (u.sub a).div_const 2
    rw [sub_zero] at p
    exact p.congr fun _ => by ring
  refine ⟨l,r,?_⟩
  have c : Tendsto (fun i => (z i).C/(z i).N) atTop (𝓝 (1/12)) := by
    have v := (((tendsto_const_nhds (x := (1:ℝ))).sub b).mul l).div_const 6
    rw [show ((1:ℝ)-0)*(1/2)/6=1/12 by norm_num] at v
    apply v.congr'
    filter_upwards [e] with i hi
    have np := (z i).N_pos
    have xp := ((z i).defect hi).2.1
    unfold A X
    field_simp
    ring
  have v := h.div c (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/12 ≠ 0)] at v
  refine v.congr fun i => ?_
  have np := (z i).N_pos
  have cp := (z i).C_pos
  change (z i).rate / ((z i).C/(z i).N) = _
  rw [rate,show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add np,Real.rpow_one]
  field_simp

end Cover.Voltage.Bands.Specimen
end
