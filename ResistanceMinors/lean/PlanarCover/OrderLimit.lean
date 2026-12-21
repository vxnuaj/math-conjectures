module
public import PlanarCover.RealClass
/-! Fixed-order limit and the corresponding uniform asymptotic obstruction. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Filter Topology
variable {n : ℕ}

def atOrder (n : ℕ) : Set ℝ := {r | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
  (G : V → Finset V), Fintype.card V = n ∧ SimpleConnected G ∧
    ∃ a b, a ≠ b ∧ r = (distance G a b:ℝ) * capacity G a b}

def orderOpt (n : ℕ) := sSup (atOrder n)

theorem order_limits (hn : 66 ≤ n) :
    (n:ℝ)^(4/3:ℝ)/12 - n < orderOpt n ∧ orderOpt n ≤ (n:ℝ)^(4/3:ℝ)/12 + 2*n := by
  have g (z) (i : z ∈ atOrder n) : z ≤ (n:ℝ)^(4/3:ℝ)/12 + 2*n := by
    obtain ⟨V,_,_,G,h,sc,a,b,ne,rfl⟩ := i
    simpa only [h] using Bands.order_upper sc ne
  obtain ⟨V,_,_,G,h,sc,a,b,ne,t⟩ := Bands.order_lower hn
  have j : (distance G a b:ℝ) * capacity G a b ∈ atOrder n :=
    ⟨V,_,_,G,h,sc,a,b,ne,rfl⟩
  exact ⟨t.trans_le (le_csSup ⟨_,g⟩ j),csSup_le ⟨_,j⟩ g⟩

lemma small_remainder : Tendsto (fun n : ℕ => (n:ℝ)/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (r^3))]
      with n hn
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact hn
  apply h.inv_tendsto_atTop.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [Pi.inv_apply,show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add p,Real.rpow_one]
  field_simp

theorem order_limit :
    Tendsto (fun n : ℕ => orderOpt n/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 (1/12:ℝ)) := by
  have a : Tendsto (fun _ : ℕ => (1/12:ℝ)) atTop (𝓝 (1/12:ℝ)) := tendsto_const_nhds
  have t := a.sub small_remainder
  have u := a.add (small_remainder.const_mul 2)
  rw [sub_zero] at t
  rw [mul_zero,add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t u ?_ ?_
  · filter_upwards [eventually_ge_atTop 66] with n hn
    have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have p : (0:ℝ) < (n:ℝ)^(4/3:ℝ) := by positivity
    rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    linarith only [(order_limits hn).1]
  · filter_upwards [eventually_ge_atTop 66] with n hn
    have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have p : (0:ℝ) < (n:ℝ)^(4/3:ℝ) := by positivity
    rw [div_le_iff₀ p,add_mul,mul_assoc 2,div_mul_cancel₀ _ p.ne']
    linarith only [(order_limits hn).2]

theorem minor_asymptotic {c : ℝ} (h : c < 1/12) :
    ∀ᶠ k : ℕ in atTop, c < optimum k/(k:ℝ)^(4/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 66,
    small_remainder.eventually (gt_mem_nhds (sub_pos.mpr h))] with k hk t
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w : (0:ℝ) < (k:ℝ)^(4/3:ℝ) := by positivity
  change (k:ℝ)/(k:ℝ)^(4/3:ℝ) < 1/12-c at t
  rw [lt_div_iff₀ w]
  linarith only [(div_lt_iff₀ w).mp t,order_implies_minor hk]

end Cover.Voltage
end

