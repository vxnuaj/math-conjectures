import Covering.QuadraticLimit

/-! Integer demands, including positivity and feasibility uniform in the ambient dimension. -/
noncomputable section
open Real Filter Topology
namespace Cube.Focus
variable {q l : ℕ} {τ ε : ℝ}

theorem quadratic_floor (hq : 2 ≤ q) (hl : l ≤ 1) (ht : 0 < τ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n ≥ d, let t := ⌊τ*(d:ℝ)^2⌋₊
      0 < t ∧ t ≤ number q d l ∧ (number q d l:ℝ)*density q n d l t/(d:ℝ)^2 <
        (√τ+√((q:ℝ)^(3-l)*log 2*(1-1/(q:ℝ))))^2 + ε := by
  haveI : NeZero q := ⟨by omega⟩
  have h0 : Tendsto err atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hx : Tendsto (fun r => curve q l (err r) τ) atTop (𝓝 (curve q l 0 τ)) :=
    curve_limit q l h0 tendsto_const_nhds
  obtain ⟨r,hr,hs⟩ := ((eventually_ge_atTop 64).and
    (hx.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  have ha : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (r^5),eventually_ge_atTop (r*(2*digits q+3)),
    ha.eventually_ge_atTop (216*r*((q:ℝ)*(1+err r))^(3-l)*τ),
    ha.eventually_ge_atTop (400000*(r:ℝ)*τ), ha.eventually_ge_atTop (1/τ),
    ha.eventually_ge_atTop (100000*τ)] with d di dz dx dw dd db n hn
  have d10 : 10 ≤ d := by have := dim_low hr di; omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have dp : 0 < (d:ℝ) := zero_lt_one.trans_le d1
  let t := ⌊τ*(d:ℝ)^2⌋₊
  have nt : (t:ℝ) ≤ τ*d^2 := Nat.floor_le (by positivity)
  have tp : 1 ≤ t := by
    apply Nat.le_floor
    rw [Nat.cast_one,mul_comm]
    exact (div_le_iff₀ ht).mp (le_trans dd (le_self_pow₀ d1 (by decide)))
  have tu : t ≤ number q d l := by
    have tr : (100000:ℝ)*t ≤ 100000*number q d l := by
      calc
        _ ≤ 100000*(τ*d^2) := by gcongr
        _ ≤ (d:ℝ)^3*d^2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_trans db (le_self_pow₀ d1 (by decide)))
            (sq_nonneg _)
        _ = (d:ℝ)^5 := by ring
        _ ≤ _ := by exact_mod_cast big_rows d10 hq hl
    exact_mod_cast le_of_mul_le_mul_left tr (by norm_num)
  refine ⟨tp,tu,(quadratic hr di hq hl hn tu nt dz dx dw).trans_lt ?_⟩
  have he' : curve q l (err r) τ < (√τ+√((q:ℝ)^(3-l)*log 2*(1-1/(q:ℝ))))^2 + ε := by
    simpa only [show curve q l 0 τ = _ from
      (show curve q l 0 τ = (√τ+√((q:ℝ)^(3-l)*log 2*(1-1/(q:ℝ))))^2 by
        simp [curve,coefficient])] using hs
  apply lt_of_le_of_lt _ he'
  have ep := err_pos hr
  have le := (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr nt
  unfold curve
  gcongr

end Cube.Focus
