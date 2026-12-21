import EvenKhintchine.SliceBalance
import EvenKhintchine.SliceCharge

noncomputable section
namespace EK.Slice
open Finset Cube Real

variable {n : ℕ} {w v : Fin n → ℝ} {q k u : ℝ}

def score (w : Fin n → ℝ) (k u q : ℝ) :=
  observe w k (fun y => |k-u*y|^(q+2))

structure Coordinate (v : Fin n → ℝ) : Prop where
  toNormal : Normal v
  third : sums v 3 = 1
  sign : ∀ z, value v z=1 ∨ value v z= -1

theorem score_one (hn : 7 ≤ n) (ho : Odd n) (hw : Normal w) (hv : Coordinate v)
    (hq : 0 < q) (hr : q < 1) (hu : 0 < u) (ht : u ≤ 1) :
    score w 1 u q + 2*factor q*u^3*intensity n 1*(4*(1-sums w 3)) ≤
    score v 1 u q + factor q*u^4*
      (2*intensity n 1*budget n q (1-sums w 3) (1-sums w 4)
        (initial n (1-sums w 3) (1-sums w 4))) := by
  let l := decide (39 ≤ n)
  have hb : mark w 1 (poly l q) ≤ 2*intensity n 1*budget n q (1-sums w 3) (1-sums w 4)
        (initial n (1-sums w 3) (1-sums w 4)) := by
    unfold budget l
    split
    · next hs =>
      rw [decide_eq_false (by omega)]
      exact short_charge hn ho hs hw hq.le hr.le
    · rw [decide_eq_true (by omega)]
      exact long_charge (by omega) hw hq.le hr.le
  have h := value_compare (by omega) hw hv.toNormal hv.third hv.sign hq hr.le hu ht
    zero_le_one _ (central l hq hr.le hu ht)
  rw [mul_one] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (factor_pos hq).le (by positivity))))

theorem score_scale (w : Fin n → ℝ) (u q : ℝ) (hk : 0 < k) :
    score w k u q = k^q*k^2*observe w k (fun y => |1-u/k*y|^(q+2)) := by
  rw [score,observe,observe,← avg_mul]
  apply avg_congr
  intro z
  have he (y : ℝ) : k-u*y = k*(1-u/k*y) := by field_simp
  rw [he,abs_mul,abs_of_pos hk,mul_rpow hk.le (abs_nonneg _),rpow_add hk,rpow_two]
  ring

set_option maxHeartbeats 800000 in
theorem score_outer (hn : 7 ≤ n) (ho : Odd n) (hw : Normal w) (hv : Coordinate v)
    (hq : 0 < q) (hr : q < 1) (hu : 0 < u) (ht : u ≤ 1) (hk : k=3 ∨ 5 ≤ k) :
    score w k u q + 2*factor q*u^3*intensity n k*(4*k^q*(1-sums w 3)) ≤
    score v k u q + factor q*u^4*(k^q/k^4)*
      (2*intensity n k*ceiling q k (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4))) := by
  have h3 : 3 ≤ k := by rcases hk with he|he <;> linarith
  have h0 : 0 < k := by linarith
  have hf := factor_pos hq
  have hs : 0 < u/k := by positivity
  have hl : u/k ≤ 1/3 := by rw [div_le_iff₀ h0];linarith
  have h := value_compare (by omega) hw hv.toNormal hv.third hv.sign hq hr.le hs
    (by linarith) h0.le (fun y => far q (u/k*y)) (other_layers hq hr hs hl)
  have hb := outer_charge hn ho hw hq.le hr.le hk (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu.le,ht⟩)
  rw [score_scale _ _ _ h0,score_scale _ _ _ h0]
  generalize observe w k (fun y => |1-u/k*y|^(q+2)) = x,
    observe v k (fun y => |1-u/k*y|^(q+2)) = y at h ⊢
  generalize mark w k (fun y => far q (u/k*y)) = z at h hb
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    (k^q*k^2)*h + (factor q*u^4*(k^q/k^4))*hb

theorem ceiling_eq (q L H : ℝ) (hk : 0 < k) :
    k^q/k^4*ceiling q k L H + margin q L H k = 79/20*k^q*L := by
  unfold ceiling margin debit
  field_simp
  ring

theorem score_layer (hn : 7 ≤ n) (ho : Odd n) (hw : Normal w) (hv : Coordinate v)
    (hq : 0 < q) (hr : q < 1) (hu : 0 < u) (ht : u ≤ 1) (j : ℕ) :
    score w (level j) u q +
        2*factor q*u^3*((1-sums w 3)/20)*(intensity n (level j)*(level j)^q) +
        2*factor q*u^4*(intensity n (level j)*balance n q (1-sums w 3) (1-sums w 4)
          (initial n (1-sums w 3) (1-sums w 4)) (level j)) ≤
    score v (level j) u q := by
  have hi (k) := intensity_nn (by omega : 3 ≤ n) k
  have hf := factor_pos hq
  have hl := hw.region.nn.1
  have spare' (k : ℝ) (hk : 0 < k) :
      0 ≤ factor q*u^3*(1-u)*intensity n k*k^q*(1-sums w 3) := by
    have := hi k
    have := sub_nonneg.mpr ht
    positivity
  rcases eq_zero_or_pos j with h|h
  · rw [h,level_zero,balance,if_pos rfl,one_rpow]
    have hh := spare' 1 zero_lt_one
    rw [one_rpow] at hh
    linarith only [hh,score_one hn ho hw hv hq hr hu ht]
  have hk := level_strong h
  have h0 : 1 < level j := by rcases hk with he|he <;> linarith
  rw [balance,if_neg h0.ne']
  have he := ceiling_eq q (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4))
    (zero_lt_one.trans h0)
  linear_combination score_outer hn ho hw hv hq hr hu ht hk +
    (2*factor q*u^4*intensity n (level j))*he +
    (79/10)*spare' (level j) (zero_lt_one.trans h0)

def total (n : ℕ) (q : ℝ) := ∑ j ∈ range n, intensity n (level j)*(level j)^q

theorem score_sum (hn : 7 ≤ n) (ho : Odd n) (hw : Normal w) (hv : Coordinate v)
    (hq : 0 < q) (hr : q < 1) (hu : 0 < u) (ht : u ≤ 1) :
    (∑ j ∈ range n, score w (level j) u q) +
        2*factor q*u^3*((1-sums w 3)/20)*total n q ≤
    ∑ j ∈ range n, score v (level j) u q := by
  have hb := balance_sum hn hq hr.le hw.region (initial_nn hn ho hw)
  have hh := sum_le_sum (s:=range n) fun j _ => score_layer hn ho hw hv hq hr hu ht j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hf := factor_pos hq
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hb)) hh

end EK.Slice
