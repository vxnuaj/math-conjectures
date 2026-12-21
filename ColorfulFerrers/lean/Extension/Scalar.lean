import Ferrers
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

theorem capped {b C r : ℝ} (hb : b ≤ 1) (hc : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1)
    (h : b ≤ C * (-Real.log r)) : b ≤ (C + 1) * (1 - r) := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at he
  have hu := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left he hc)) hr.le
  rw [mul_assoc, sub_mul, inv_mul_cancel₀ hr.ne', one_mul] at hu
  nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr')]

/-- Average the conditional estimates for a single split. Here e is the
    second moment excess per ordered pair, with zero diagonal. -/
theorem aggregate {J : Type} [Fintype J] (p L : J → ℝ) (b e : J → J → ℝ)
    (C t : ℝ) (hc : 0 ≤ C) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hl : ∀ i, 0 ≤ L i) (he : ∀ i, e i i = 0)
    (diag : ∀ i, b i i ≤ C * L i)
    (off : ∀ i j, i ≠ j →
      b i j ≤ (2*C+1)*(L i + L j) + (C+1)*e i j)
    (budget : (∑ i, L i) + (∑ i, ∑ j, p i * p j * e i j) / 2 ≤ t) :
    (∑ i, ∑ j, p i * p j * b i j) ≤ 2*(C+1)*t := by
  let f : J → J → ℝ := fun i j =>
    p i * p j * (if i = j then C/2 else 2*C+1) * L i
  have splitBound : (∑ i, ∑ j, p i * p j * b i j) ≤
      ∑ i, ∑ j, (f i j + f j i + (C+1)*(p i * p j * e i j)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [f, ↓reduceIte, he]
      exact (mul_le_mul_of_nonneg_left (diag i) (mul_nonneg (hp i) (hp i))).trans_eq
        (by ring)
    simp only [f, if_neg hij, if_neg (Ne.symm hij)]
    exact (mul_le_mul_of_nonneg_left (off i j hij) (mul_nonneg (hp i) (hp j))).trans_eq
      (by ring)
  have row (i : J) : (∑ j, f i j) ≤ (C+1)*L i := by
    have hpi : p i ≤ 1 := hs ▸ (show p i ≤ ∑ j, p j from
      single_le_sum (f := p) (fun j _ => hp j) (mem_univ i))
    have hf : (∑ j, f i j) =
        (C/2*(p i)^2 + (2*C+1)*p i*(1-p i))*L i := by
      calc
        _ = ∑ j, ((p i * (2*C+1) * L i) * p j +
            if i = j then (C/2-(2*C+1)) * (p i)^2 * L i else 0) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · subst j
            simp only [f, ↓reduceIte]
            ring
          simp only [f, if_neg h]
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, hs, sum_ite_eq, if_pos (mem_univ i)]; ring
    rw [hf]
    apply mul_le_mul_of_nonneg_right _ (hl i)
    have a : p i ^ 2 ≤ 1 := by nlinarith [hp i]
    have g : p i * (1 - p i) ≤ 1/4 := by nlinarith [sq_nonneg (p i - 1/2)]
    linarith [mul_le_mul_of_nonneg_left a hc,
      mul_le_mul_of_nonneg_left g (show 0 ≤ 2*C+1 by linarith)]
  have rows := sum_le_sum (s := univ) fun i _ => row i
  rw [← mul_sum] at rows
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  apply splitBound.trans
  simp only [sum_add_distrib, ← mul_sum, flip]
  linarith [mul_le_mul_of_nonneg_left budget (show 0 ≤ C+1 by linarith)]


theorem cost {a b c d u i x y r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) (hi : 0 < i)
    (hx : 0 < x) (hy : 0 < y) (h : u * i ≤ c * d * Real.exp (-r)) :
    -Real.log (x/u) + -Real.log (y/i) + r ≤
    -Real.log (a/c) + -Real.log (b/d) - Real.log (x*y/(a*b)) := by
  have hn := Real.log_le_log (mul_pos hu hi) h
  rw [Real.log_mul hu.ne' hi.ne',Real.log_mul (mul_pos hc hd).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_mul hc.ne' hd.ne'] at hn
  rw [Real.log_div hx.ne' hu.ne',Real.log_div hy.ne' hi.ne',
    Real.log_div ha.ne' hc.ne',Real.log_div hb.ne' hd.ne',
    Real.log_div (mul_pos hx hy).ne' (mul_pos ha hb).ne',
    Real.log_mul ha.ne' hb.ne',Real.log_mul hx.ne' hy.ne']
  linarith only [hn]

theorem cap_loss {c v b t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hb : b ≤ 1)
    (hv : 0 < v) (e : v ≤ 1) (h : b ≤ c*(t-Real.log v)) :
    b ≤ (c+1)*(t+(1-v)) := by
  have hh : b*(v*Real.exp (-t)) ≤ c*(1-v*Real.exp (-t)) := by
    let z := v * Real.exp (-t)
    have hp : 0 < z := mul_pos hv (Real.exp_pos _)
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at he
    have hel : t - Real.log v = -Real.log z := by
      rw [Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_exp];ring
    rw [hel] at h
    have m := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left he hc)) hp.le
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ hp.ne',one_mul] at m
    exact m
  · have l : 0 ≤ 1-v*Real.exp (-t) :=
      sub_nonneg.mpr (mul_le_one₀ e (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
    have lo : 1-v*Real.exp (-t) ≤ t+(1-v) := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) hv.le]
    linarith [mul_le_mul_of_nonneg_right hb l, mul_le_mul_of_nonneg_left lo (show 0 ≤ c+1 by linarith)]

end Ferrers.Stab
