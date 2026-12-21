import Covering.IteratePrice

/-! Uniform estimates where both the alphabet and the number of
successive projections may depend on the dimension. -/
open Real Filter Topology
noncomputable section
namespace Cube.Compress
variable {n q d l t r j : ℕ} [NeZero q]

theorem sparse_log (hq : 2 ≤ q) (hj : 2*(j+1) ≤ l) (hd : l < d) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2)) :
    fee q n d l t ≤ (√(t:ℝ)+√(4*loss (step j q) d (d-l)))^2 + 53*t/(d:ℝ)^2 := by
  apply reduce_log (step_ge hq j) (by omega) hd hn ht hu
  exact iterate_cost hq (by omega) (by omega) (by omega) ht hu

theorem finite_log (hr : 64 ≤ r) (hq : 2 ≤ q) (hj : 2*(j+1) ≤ l) (hd : l < d)
    (hn : d ≤ n) (ht : 0 < t) (hu : t ≤ number q d l) (hs : startDim r ≤ d)
    (hw : (r:ℝ)^2*(4*loss (step j q) d (d-l)) ≤ t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+6*err r := by
  have hp := frac_pos (q := q) hd.le ht
  rw [quotient,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  refine ⟨density_ge hn hd.le hu,?_⟩
  rcases le_or_gt t (number q (d-2) (l-2)) with h|h
  · have hc := (sparse_log hq hj hd hn ht h).trans (root_loss hr (dim_ge hr hs) hw)
    apply ((fee_le hd.le).mp hc).trans
    have ep := err_pos hr
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  exact above_cap hr hq (by omega) hd hn hu hs h

theorem iterated (q n d l t j : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ 2*(j i+1) ≤ l i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/(↑(d i-l i:ℕ)*log ((d i:ℝ)*step (j i) (q i)))) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision hx
  filter_upwards [h,hd.eventually_ge_atTop (startDim r),
    ht.eventually_ge_atTop (32*(r:ℝ)^2)] with i hi hs hw
  obtain ⟨hq,hj,hld,hn,ht',hu⟩ := hi
  haveI : NeZero (q i) := ⟨by omega⟩
  have e := loss_pos (show 2 ≤ d i by omega) (show 0 < step (j i) (q i) by have := step_ge hq (j i); omega)
    (Nat.sub_pos_of_lt hld)
  unfold loss at e
  rw [le_div_iff₀ (by linarith)] at hw
  obtain ⟨a,b⟩ := finite_log hr hq hj hld hn ht' hu hs (by unfold loss; linarith)
  rw [Real.dist_eq,abs_lt]
  have := err_pos hr
  constructor <;> linarith

end Cube.Compress
