import EvenKhintchine.LatticeScore
import EvenKhintchine.Odd

noncomputable section
namespace EK.Lattice
open Real Set Finset Cube
variable {m : ℕ} {q p t : ℝ}

def raw (m : ℕ) (p : ℝ) := avg (fun s : Signs m => |walk s|^p)
def twoAt (p t k : ℝ) := ((k+t)^p+(k-t)^p)/2
def raised (m : ℕ) (p t : ℝ) :=
  avg (fun s : Signs m => (|walk s+t|^p+|walk s-t|^p)/2)
def B (q k : ℝ) := r q / 2 * ((k+1)^(q+1)-(k-1)^(q+1))

theorem raw_moment (hm : 0 < m) (q : ℝ) :
    raw m (q+2) = (m:ℝ)^(r q)*moment (flat m) (q+2) := by
  have hs : (√(m:ℝ))^(q+2) = (m:ℝ)^(r q) := by
    rw [sqrt_eq_rpow,← rpow_mul (by positivity),r]
    ring_nf
  change _ = _ * avg (fun s => |value (flat m) s|^(q+2))
  rw [← avg_mul,← hs]
  apply avg_congr
  intro s
  rw [← mul_rpow (by positivity) (abs_nonneg _), ← abs_of_nonneg (sqrt_nonneg (m:ℝ)),← abs_mul]
  have h : √(m:ℝ)*value (flat m) s = walk s := by
    rw [value,mul_sum,walk]
    refine sum_congr rfl ?_
    intro i _
    unfold flat
    field_simp
  rw [h]

theorem raw_off (he : Even m) (hp : 0 < p) :
    raw m p = off m (fun k => k^p) := by
  have hh := split_avg he (fun x => |x|^p) (fun k => k^p) 0
    (by simp [Real.zero_rpow hp.ne']) (fun _ _ => rfl)
  simpa only [mul_zero,zero_add,raw] using hh

theorem raised_off (he : Even m) (p : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    raised m p t = atZero m*t^p + off m (twoAt p t) := by
  apply split_avg he (fun x => (|x+t|^p+|x-t|^p)/2)
  · simp [abs_of_nonneg ht.1]
  intro x hx
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ x+t),
      abs_of_nonneg (by linarith [ht.2] : 0 ≤ x-t)];rfl
  · rw [abs_of_neg h] at hx ⊢
    rw [abs_of_neg (by linarith [ht.2] : x+t < 0),
      abs_of_neg (by linarith [ht.1] : x-t < 0),twoAt,neg_add,neg_sub,
      show t-x = -x+t by ring,show -x + -t= -x-t by ring,add_comm]

theorem raw_step (m : ℕ) (p : ℝ) : raw (m+1) p = raised m p 1 := by
  rw [raw,avg_step,raised]
  apply avg_congr
  intro s
  simp only [walk_step,sign,if_true,Bool.false_eq_true,if_false]
  rw [add_comm 1,add_comm (-1),← sub_eq_add_neg]

theorem next_raw (he : Even m) (p : ℝ) :
    raw (m+1) p = atZero m + off m (twoAt p 1) := by
  rw [raw_step,raised_off he p (right_mem_Icc.mpr zero_le_one),one_rpow,mul_one]

theorem raw_exchange (he : Even m) (q : ℝ) :
    r q*raw (m+1) (q+2) = ((m:ℝ)+1)*(atZero m*r q + off m (B q)) := by
  have h := exchange_off he (fun x => x^(q+1))
  rw [one_rpow] at h
  have hh : off m (twoAt (q+2) 1) =
      2⁻¹ * off m (fun k => (k+1)*(k+1)^(q+1)+(k-1)*(k-1)^(q+1)) := by
    rw [← off_mul]
    apply off_congr he
    intro k hk
    rw [twoAt,show q+2=q+1+1 by ring,rpow_add_one (by linarith : k+1 ≠ 0),
      rpow_add_one (by linarith : k-1 ≠ 0)]
    ring
  rw [next_raw he,hh,← h]
  unfold B
  rw [off_mul]
  ring

end EK.Lattice
