import Covering.QuadraticCost

/-! A limsup estimate, stated by eventual inequalities so it has no
boundedness side conditions. -/
noncomputable section
open Real Filter Topology
namespace Cube.Focus

lemma curve_limit {a : Filter ℕ} {y T : ℕ → ℝ} {x z : ℝ} (q l : ℕ)
    (hy : Tendsto y a (𝓝 x)) (ht : Tendsto T a (𝓝 z)) :
    Tendsto (fun i => curve q l (y i) (T i)) a (𝓝 (curve q l x z)) := by
  have hc : Tendsto (fun i => coefficient q l (y i)) a (𝓝 (coefficient q l x)) := by
    unfold coefficient
    exact ((((tendsto_const_nhds.mul (tendsto_const_nhds.add hy)).pow _).mul
      tendsto_const_nhds).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hy)))
  exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hy)).mul
    ((ht.sqrt.add hc.sqrt).pow _)

variable {q l : ℕ} {τ ε : ℝ}

theorem quadratic_limit (hq : 2 ≤ q) (hl : l ≤ 1)
    (n d t : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, d i ≤ n i ∧ 0 < t i ∧ t i ≤ number q (d i) l)
    (ht : Tendsto (fun i => (t i:ℝ)/(d i:ℝ)^2) atTop (𝓝 τ))
    (he : 0 < ε) :
    ∀ᶠ i in atTop, (number q (d i) l:ℝ)*density q (n i) (d i) l (t i)/(d i:ℝ)^2 <
      (√τ+√((q:ℝ)^(3-l)*log 2*(1-1/(q:ℝ))))^2 + ε := by
  haveI : NeZero q := ⟨by omega⟩
  let B := curve q l 0 τ + ε
  have he' : curve q l 0 τ < B := lt_add_of_pos_right _ he
  have h0 : Tendsto err atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hx : Tendsto (fun r => curve q l (err r) τ) atTop (𝓝 (curve q l 0 τ)) :=
    curve_limit q l h0 tendsto_const_nhds
  obtain ⟨r,hr,hs⟩ := ((eventually_ge_atTop 64).and (hx.eventually (gt_mem_nhds he'))).exists
  have hs' : curve q l (err r) τ < B := hs
  have hv : Tendsto (fun i => curve q l (err r) ((t i:ℝ)/(d i:ℝ)^2)) atTop
      (𝓝 (curve q l (err r) τ)) := curve_limit q l tendsto_const_nhds ht
  have ha : Tendsto (fun i => (d i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  let T := τ+1
  have heq : (√τ+√((q:ℝ)^(3-l)*log 2*(1-1/(q:ℝ))))^2 + ε = B := by
    simp [B,curve,coefficient]
  rw [heq]
  filter_upwards [h,hd.eventually_ge_atTop (r^5),hd.eventually_ge_atTop (r*(2*digits q+3)),
    ha.eventually_ge_atTop (216*r*((q:ℝ)*(1+err r))^(3-l)*T),
    ha.eventually_ge_atTop (400000*(r:ℝ)*T),
    ht.eventually (gt_mem_nhds (show τ < T from lt_add_one τ)),
    hv.eventually (gt_mem_nhds hs')] with i hi di dz dx dw ht' hv'
  have dp : 0 < d i := (show 0 < r by omega).trans_le (dim_low hr di)
  have hi' : (t i:ℝ) ≤ T*(d i:ℝ)^2 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (d i:ℝ)^2)).mp (le_of_lt ht')
  exact lt_of_le_of_lt (quadratic hr di hq hl hi.1 hi.2.2 hi' dz dx dw) hv'

theorem binary_curve (n d t : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, d i ≤ n i ∧ 0 < t i ∧ t i ≤ 2^d i)
    (ht : Tendsto (fun i => (t i:ℝ)/(d i:ℝ)^2) atTop (𝓝 τ)) (he : 0 < ε) :
    ∀ᶠ i in atTop, 2^(d i)*density 2 (n i) (d i) 0 (t i)/(d i:ℝ)^2 <
      (√τ+2*√(log 2))^2 + ε := by
  have g := quadratic_limit (by decide : 2 ≤ 2) (l := 0) (by decide)
    n d t hd (by simpa only [num_zero] using h) ht he
  have e : √((2:ℝ)^(3-0:ℕ)*log 2*(1-1/(2:ℝ))) = 2*√(log 2) := by
    rw [show (2:ℝ)^(3-0:ℕ)*log 2*(1-1/(2:ℝ)) = 2^2*log 2 by norm_num; ring,
      sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  simpa only [num_zero,Nat.cast_pow,Nat.cast_ofNat,e] using g

end Cube.Focus
