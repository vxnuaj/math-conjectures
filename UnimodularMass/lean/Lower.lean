import Split

noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass
variable {n r : ℕ}
namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u)
include h

theorem doubleDet (tu : A.IsTotallyUnimodular) :
    (S A p).det ≤ (S A h.doubled).det ∧ (S A h.doubled).det ≤ 2^r * (S A p).det := by
  rw [regularizedBases tu,regularizedBases tu,mul_sum]
  have bounds (i : Fin (n+r)) :
      jointVar p r i ≤ jointVar h.doubled r i ∧
      jointVar h.doubled r i ≤ 2 * jointVar p r i := by
    unfold jointVar
    cases finSumFinEquiv.symm i with
    | inl j =>
      simp only [Sum.elim_inl,h.doubleVar]
      constructor <;> linarith [(p j).vnn]
    | inr => norm_num
  constructor
  · exact sum_le_sum fun s _ =>
      prod_le_prod (fun i _ => jointVar_nn _ _ _) (fun i _ => (bounds i).1)
  apply sum_le_sum
  intro s hs
  have e := (mem_powersetCard.mp (mem_filter.mp hs).1).2
  have H := prod_le_prod (s := s) (fun i _ => jointVar_nn h.doubled r i)
    (fun i _ => (bounds i).2)
  rwa [prod_mul_distrib,prod_const,e] at H

theorem doubleBudget (tu : A.IsTotallyUnimodular) :
    budget A p ≤ budget A h.doubled ∧
    budget A h.doubled ≤ budget A p + r * log 2 / 2 := by
  have e := log_le_log (detPositive A p) (h.doubleDet tu).1
  have d := log_le_log (detPositive A h.doubled) (h.doubleDet tu).2
  rw [log_mul (by positivity) (detPositive A p).ne',log_pow] at d
  unfold budget
  constructor <;> linarith

def sizeTerm (l u : Vec n) := ∑ i, log (width (l i) (u i))

theorem doubleSize :
    sizeTerm (l+l) (u+u) ≤ sizeTerm l u + n * log 2 := by
  have hw (i) : 0 < width (l i + l i) (u i + u i) := by
    unfold width; push_cast
    linarith [(Int.cast_le (R := ℝ)).mpr (h.endpoints i)]
  calc
    _ ≤ ∑ i, (log (width (l i) (u i)) + log 2) := by
      apply sum_le_sum
      intro i _
      have e : width (l i+l i) (u i+u i) ≤ width (l i) (u i) * 2 := by
        unfold width; push_cast; linarith
      have g := log_le_log (hw i) e
      rwa [log_mul (by have := (hw i).trans_le e; intro z; rw [z] at this; linarith)
        (by norm_num)] at g
    _ = _ := by simp [sizeTerm,sum_add_distrib]

theorem iterateBound (tu : A.IsTotallyUnimodular) (hb : Central A p b) (d : Param n)
    (k : ℕ) :
    (2:ℝ)^k * (-log (part A p l u b d) - budget A p - r * log 2 / 2) ≤
      sizeTerm l u - budget A p + k * (n * log 2) := by
  induction k generalizing p l u b d with
  | zero =>
    have g := h.startingBound tu hb d
    change -log _ ≤ sizeTerm l u at g
    have e : 0 ≤ r * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    rw [pow_zero,Nat.cast_zero]
    linarith
  | succ k ih =>
    obtain ⟨a,m⟩ := h.doubleBox.optimizer tu (h.doubleCentral hb)
    have E := ih h.doubleBox (h.doubleCentral hb) a
    have H := h.doubleBudget tu
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (show 2 * (-log (part A p l u b d) -
      budget A p - r * log 2 / 2) ≤ -log (part A h.doubled (l+l) (u+u) (b+b) a) -
        budget A h.doubled - r * log 2 / 2 by
          linarith [h.splitBound tu hb m d,H.2]) (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
    exact E.trans (by linarith [h.doubleSize,H.1])

theorem logBound (tu : A.IsTotallyUnimodular) (hb : Central A p b) (d : Param n) :
    -log (part A p l u b d) ≤ budget A p + r * log 2 / 2 := by
  have h0 : Tendsto (fun j : ℕ => 1 / (2:ℝ)^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have h1 : Tendsto (fun j : ℕ => (j:ℝ) / 2^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have lim : Tendsto (fun j : ℕ => (sizeTerm l u - budget A p + j*(n*log 2)) / 2^j)
      atTop (𝓝 0) := by
    convert (h0.const_mul (sizeTerm l u - budget A p)).add (h1.mul_const (n * log 2)) using 1
    · funext j; ring
    · norm_num
  have z : -log (part A p l u b d) - budget A p - r * log 2 / 2 ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards with k
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h.iterateBound tu hb d k
  linarith

end SupportBox

theorem finiteLower {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    (hp : Bounded p) {b : Vec r} (hb : Central A p b) :
    1 / (√(4 * π * exp 1))^r / √(S A p).det ≤ mass A p b := by
  obtain ⟨l,u,h⟩ := supportBox hp
  have e := h.logBound tu hb 0
  rw [h.plainPart,SupportBox.budget] at e
  have D := detPositive A p
  apply (log_le_log_iff (by positivity) (massPositive tu hb)).mp
  rw [log_div (by positivity) (by positivity),log_div one_ne_zero (by positivity),
    log_one,log_pow,log_sqrt (by positivity),log_sqrt D.le,
    show 4 * π * exp 1 = 2*(2 * π * exp 1) by ring,
    log_mul (by norm_num) (by positivity)]
  linarith

theorem originalLower (r n : ℕ) (A : Mat r n) (tu : A.IsTotallyUnimodular)
    (p : Fin n → Law) (b : Vec r) (hb : Central A p b) :
    1 / (√(4 * π * exp 1))^r / √(S A p).det ≤ mass A p b := by
  choose f finite eq atoms vars using fun i => approximation (p i)
  let q (k : ℕ) (i : Fin n) := f i k
  have d := (detLimit A p q vars).sqrt
  have pos := (sqrt_pos.mpr (detPositive A p)).ne'
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.div d pos) (massLimit A p q atoms b)
  filter_upwards with k
  apply finiteLower tu (p := q k) (fun i => finite i k)
  unfold Central
  simp only [q,eq]
  exact hb

/-- Both estimates with the assumptions, quantifiers and constants of the original problem. -/
theorem original : Claim := by
  intro r n A tu p
  exact ⟨originalUpper r n A tu p,originalLower r n A tu p⟩

end Mass
