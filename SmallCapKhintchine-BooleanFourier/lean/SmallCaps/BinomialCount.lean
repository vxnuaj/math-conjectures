import SmallCaps.BinomialTail

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

/-! A natural-number certificate. At every step b is the current
binomial coefficient. The recursive call keeps a running count. -/

def selected (p q n i : ℕ) := decide (p*n ≤ q*(2*i-n)^2)

def loopCount (p q n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | left+1, j, b, total =>
    loopCount p q n left (j+1) (b*(n-j)/(j+1)) (if selected p q n j then total+b else total)

def count (p q n : ℕ) := loopCount p q n (n+1) 0 1 0

def term (p q n i : ℕ) := if selected p q n i then n.choose i else 0

theorem count_sound (p q n l j total : ℕ) :
    loopCount p q n l j (n.choose j) total =
      total + ∑ i ∈ range l, term p q n (j+i) := by
  induction l generalizing j total with
  | zero => simp [loopCount]
  | succ l ih =>
    have he : n.choose j * (n-j) / (j+1) = n.choose (j+1) := by
      rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [loopCount,he,ih,sum_range_succ']
    rw [add_zero,show (∑ i ∈ range l, term p q n (j+(i+1))) =
      ∑ i ∈ range l, term p q n (j+1+i) by
        apply sum_congr rfl
        intro i _
        rw [show j+(i+1)=j+1+i by omega]]
    unfold term
    split <;> omega

theorem count_eq (p q n : ℕ) : count p q n = ∑ i ∈ range (n+1), term p q n i := by
  simpa only [count,Nat.choose_zero_right,zero_add] using count_sound p q n (n+1) 0 0

def threshold (p q : ℕ) := √((p:ℝ)/q)

theorem threshold_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < threshold p q := by unfold threshold; positivity

theorem threshold_sq {q : ℕ} (p : ℕ) : threshold p q ^ 2 = (p:ℝ)/q :=
  sq_sqrt (by positivity)

theorem selected_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (i : ℕ) :
    selected p q n i = true ↔ threshold p q * √(n:ℝ) ≤ level n i := by
  have hr := mul_pos (threshold_pos hp hq) (show 0 < √(n:ℝ) by positivity)
  rw [selected,decide_eq_true_eq]
  rcases le_total n (2*i) with hi|hi
  · have he : level n i = ((2*i-n:ℕ):ℝ) := by
      rw [Nat.cast_sub hi]
      unfold level
      push_cast
      rfl
    rw [he,← sq_le_sq₀ hr.le (by positivity),mul_pow,threshold_sq,sq_sqrt (by positivity),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (q:ℝ)]
    norm_cast
  rw [Nat.sub_eq_zero_of_le hi,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero]
  have hl : level n i ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hi)
  exact iff_of_false (not_le.mpr (Nat.mul_pos hp hn)) (not_le.mpr (hl.trans_lt hr))

theorem row_count {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) :
    upperTail (equalRow n) (threshold p q) = (count p q n : ℝ)/2^n := by
  rw [row_law hn,count_eq,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [term,selected_iff hp hq hn,mass,Nat.cast_ite,Nat.cast_zero]
  split <;> simp

end SmallCaps.Binomial

