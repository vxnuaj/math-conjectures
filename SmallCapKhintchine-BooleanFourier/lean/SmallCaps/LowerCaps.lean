import SmallCaps.SharpRecovery
import SmallCaps.SwitchRootF

noncomputable section
namespace SmallCaps.Switch
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

theorem lower_Finterval (ho : Odd m) : Finterval m (u (m+2)) := by
  refine ⟨le_rfl,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [u_step ho,u_pos (show 0 < m+2 by omega)]

theorem lower_Kinterval (ho : Odd m) : Kinterval m (1/√(↑(m+2:ℕ):ℝ)) := by
  refine ⟨le_rfl,one_div_lt_one_div_of_lt (sqrt_pos_of_pos (Nat.cast_pos.mpr ho.pos)) ?_⟩
  exact sqrt_lt_sqrt (by positivity) (Nat.cast_lt.mpr (by omega))

theorem loss_four_upper (ho : Odd m) : loss m 4 < u m/100 := by
  have hd := loss_pos ho 4
  have hu := u_pos ho.pos
  have h₁ : 4*loss m 4 < R m 4 := sub_pos.mp (gain_pos ho (by norm_num : (0:ℝ) ≤ 4))
  have h₂ := (R_sq ho (by norm_num : (2:ℝ) ≤ 4)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right at_four.2 hu.le) hd.le)
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [h₂,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0),mul_pos hu hd]

theorem F_four_drop (ho : Odd m) (hm : 15 ≤ m) :
    u m^2/10000 < V m - Fval m 4 := by
  have hd := loss_pos ho 4
  have hu := u_pos ho.pos
  have h₁ := central_lower ho hm at_four.1 (by norm_num)
  have h₂ := (R_sq ho (by norm_num : (2:ℝ) ≤ 4)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right at_four.2 hu.le) hd.le)
  have h₃ : loss m 4^2/m ≤ loss m 4^2 :=
    div_le_self (sq_nonneg _) (by exact_mod_cast ho.pos)
  rw [F_drop ho]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ hu.le,
    mul_le_mul_of_nonneg_left (loss_four_upper ho).le hd.le,sq_pos_of_pos hu]

theorem F_four_below (ho : Odd m) (hm : 56000 ≤ m) : Fval m 4 < V (m+4) := by
  have hu := u_pos ho.pos
  have hp : (56000:ℝ) ≤ m := by exact_mod_cast hm
  have hv := walk_gap_steps ho 2
  rw [show m+2*2=m+4 by omega,Nat.cast_ofNat] at hv
  conv at hv => rhs; rw [V_formula]
  have hh : ((m:ℝ)^2)/10000 > 2*m := by nlinarith
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (m:ℝ))
  linarith only [hv,mul_lt_mul_of_pos_right hh (sq_pos_of_pos hu),
    mul_le_mul_of_nonneg_right (F_four_drop ho (by omega)).le (sq_nonneg (m:ℝ))]

/-- At the lower caps the outside envelopes reduce to the next odd walk. -/
theorem outside_lower_K (ho : Odd m) (hm : 56000 ≤ m) :
    G m (1/√(↑(m+2:ℕ):ℝ)) < M (m+4) := by
  rw [← beta_start, G_beta _ start_pos]
  have he := (cross_strict ho start_pos).trans_le ((Fval_mono ho).monotoneOn
    start_pos.le (show (0:ℝ) ≤ 4 by norm_num) (by nlinarith [start_sq]))
  exact lt_of_pow_lt_pow_left₀ 2 (M_pos (show 0 < m+4 by omega)).le
    (he.trans (F_four_below ho hm))

theorem outside_lower_F (ho : Odd m) (hm : 56000 ≤ m) (ht : slope m (u (m+2)) t) :
    J m (u (m+2)) t < V (m+4) := by
  have hs : t ≤ 4 := by
    have hp : (1:ℝ) ≤ m := by exact_mod_cast ho.pos
    have hu := u_pos (show 0 < m+2 by omega)
    have h₁ : u m ≤ 2*u (m+2) := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hp)
      linarith only [u_step ho,mul_le_mul_of_nonneg_right hp hu.le]
    have h₂ := loss_four_upper ho
    unfold loss at h₂
    apply (corr_increasing ho).le_iff_le.mp
    linarith only [h₁,h₂,u_step ho,ht.2,hu]
  rw [← slope_level ho ht,← Fval]
  exact ((Fval_mono ho).monotoneOn ht.1.le (by norm_num : (0:ℝ) ≤ 4) hs).trans_lt
    (F_four_below ho hm)

end SmallCaps.Switch

