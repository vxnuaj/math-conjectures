import Covering.CapSlice
import Covering.DenseFaces
import Covering.CubeLimit

/-! The subquadratic range for all covering dimensions at least two,
uniform in the ambient dimension and with a variable alphabet. -/
noncomputable section
open Filter Real Topology
namespace Cube.Compress

def startDim (r : ℕ) := 8*r*denseStart r

variable {r q d n l t : ℕ} [NeZero q]

omit [NeZero q] in
lemma dim_ge (hr : 64 ≤ r) (hd : startDim r ≤ d) : r ≤ d := by
  have rp : 0 < r := by omega
  have hs : 0 < denseStart r := by unfold denseStart; positivity
  exact le_trans (show r ≤ 8*r by omega) ((Nat.le_mul_of_pos_right _ hs).trans hd)

theorem above_cap (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d)
    (hn : d ≤ n) (hu : t ≤ number q d l) (hs : startDim r ≤ d)
    (ht : number q (d-2) (l-2) < t) :
    density q n d l t ≤ (1+6*err r)*frac q d l t := by
  have ep := err_pos hr
  have lift : (1+err r)*frac q d l t ≤ (1+6*err r)*frac q d l t :=
    mul_le_mul_of_nonneg_right (by linarith) frac_nn
  by_cases hm : 8*r*(d-l) ≤ d
  · exact (near_cap hr hl hd hn hu hm ht.le).trans lift
  have big : denseStart r ≤ d-l :=
    (Nat.le_of_mul_le_mul_left (hs.trans (le_of_not_ge hm)) (by omega : 0 < 8*r))
  rcases le_total 1 (frac q d l t*((r:ℝ)^2+1)^2) with h|h
  · exact (dense_cap hr hq hd hn hu big h).trans lift
  exact (density_bound hn hd.le hu).mpr (small_cap hr hq hl hd.le hn ht h)

theorem finite (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d)
    (hn : d ≤ n) (ht : 0 < t) (hu : t ≤ number q d l) (hs : startDim r ≤ d)
    (hw : (r:ℝ)^2*loss q d (d-l) ≤ t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+6*err r := by
  have hp := frac_pos (q := q) hd.le ht
  rw [quotient,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  refine ⟨density_ge hn hd.le hu,?_⟩
  rcases le_or_gt t (number q (d-2) (l-2)) with h|h
  · apply (below_cap hr hq hl hd hn (dim_ge hr hs) ht h hw).trans
    have ep := err_pos hr
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  exact above_cap hr hq hl hd hn hu hs h

theorem two_stars (q n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ 2 ≤ l i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/(↑(d i-l i:ℕ)*log ((d i:ℝ)*q i))) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision hx
  filter_upwards [h,hd.eventually_ge_atTop (startDim r),
    ht.eventually_ge_atTop (8*(r:ℝ)^2)] with i hi hs hw
  obtain ⟨hq,hl,hld,hn,ht',hu⟩ := hi
  haveI : NeZero (q i) := ⟨by omega⟩
  have e := loss_pos (hl.trans hld.le) (show 0 < q i by omega) (Nat.sub_pos_of_lt hld)
  unfold loss at e
  rw [le_div_iff₀ (by linarith)] at hw
  obtain ⟨a,b⟩ := finite hr hq hl hld hn ht' hu hs (by unfold loss; linarith)
  rw [Real.dist_eq,abs_lt]
  have := err_pos hr
  constructor <;> linarith

end Cube.Compress
