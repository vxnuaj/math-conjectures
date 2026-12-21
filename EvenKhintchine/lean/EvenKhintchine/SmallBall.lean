import EvenKhintchine.Coupling

noncomputable section
namespace EK.Strip
open Finset Real Cube
variable {n k : ℕ} {r : ℝ} {a : Fin n → ℝ}

def kernel (x : ℝ) := 1/max 1 |x|
def height (n : ℕ) := 1+log ((6*n+1:ℕ):ℝ)
def close (x : ℝ) := hit (4/5) x

theorem P_eq (a : Fin n → ℝ) : P a = avg (fun s => close (value a s)) := by
  simp only [P,prob,sub_zero,close]

theorem bucket_nn (k : ℕ) (x : ℝ) : 0 ≤ bucket k x := add_nonneg (hit_nn ..) (hit_nn ..)

theorem bucket_hit (x : ℝ) : 1 ≤ bucket ⌊6*|x|⌋₊ x := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ 6*|x|)
  have h2 := Nat.lt_floor_add_one (6*|x|)
  rw [bucket]
  rcases le_total 0 x with hx|hx
  · refine le_add_of_le_of_nonneg ?_ (hit_nn ..)
    rw [hit,if_pos]
    unfold cell
    rw [abs_of_nonneg hx] at *
    rw [abs_le];constructor <;> linarith
  · apply le_add_of_nonneg_of_le (hit_nn ..)
    rw [hit,if_pos]
    unfold cell
    rw [abs_of_nonpos hx] at *
    rw [abs_le];constructor <;> linarith

theorem avg_range (N : ℕ) (f : ℕ → Signs n → ℝ) :
    avg (fun s => ∑ i ∈ range N, f i s) = ∑ i ∈ range N, avg (f i) := by
  simp only [avg,← sum_div];rw [sum_comm]

theorem cover_center (ha : ∀ i, |a i| ≤ 5/7) (hr : 0 < r) :
    prob a 0 (2/r) ≤ 2*(12/r+1)*P a := by
  let N := ⌊12/r⌋₊+1
  have h (x : ℝ) : hit (2/r) (x-0) ≤ ∑ k ∈ range N, bucket k x := by
    rw [sub_zero,hit]
    split
    · next hx =>
      refine (bucket_hit x).trans (single_le_sum (fun k _ => bucket_nn k x) ?_)
      rw [mem_range,Nat.lt_succ_iff]
      apply Nat.floor_mono
      linarith only [hx,show (6:ℝ)*(2/r)=12/r by ring]
    · exact sum_nonneg fun _ _ => bucket_nn ..
  apply le_trans (avg_mono fun s => h (value a s))
  rw [avg_range]
  refine (sum_le_sum (fun i _ => bucket_bound ha i)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hP : 0 ≤ P a := prob_nn ..
  have hn : (N:ℝ) ≤ 12/r+1 := by
    unfold N
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  linarith only [mul_le_mul_of_nonneg_right hn hP]

theorem center_lower (ha : ∀ i, |a i| ≤ 5/7) (hr : 0 < r) (hr' : r ≤ 2)
    (he : r^2 * energy a ≤ 1) : r/40 ≤ P a := by
  have hf (x : ℝ) : 1 - r^2/4*x^2 ≤ hit (2/r) (x-0) := by
    rw [sub_zero,hit]
    split
    · exact sub_le_self _ (by positivity)
    · next h =>
      have h1 := (div_lt_iff₀ hr).mp (lt_of_not_ge h)
      have h2 := pow_le_pow_left₀ (by norm_num) h1.le 2
      rw [mul_pow,sq_abs] at h2
      linarith only [h2]
  have hh := (avg_mono fun s => hf (value a s)).trans (cover_center ha hr)
  rw [avg_sub,avg_const,avg_mul,avg_sq] at hh
  have h1 : 3/4*r ≤ 2*(12+r)*P a := by
    have h2 : 3/4 ≤ 2*(12/r+1)*P a := by linarith only [he,hh]
    have h3 := mul_le_mul_of_nonneg_left h2 hr.le
    rw [show r * (2*(12/r+1)*P a) = 2*(12+r)*P a by field_simp] at h3
    linarith only [h3]
  have hP : 0 ≤ P a := prob_nn ..
  linarith only [h1,hP,mul_le_mul_of_nonneg_right hr' hP]

theorem value_bound (ha : ∀ i, |a i| ≤ 5/7) (s : Signs n) : |value a s| ≤ n := by
  refine (abs_sum_le_sum_abs (fun i => a i*sign (s i)) univ).trans ?_
  have hh (i : Fin n) : |a i*sign (s i)| ≤ 1 := by
    have h := ha i
    cases hs : s i <;> simp [sign] <;> linarith
  simpa using (sum_le_sum (s:=univ) fun i _ => hh i)

theorem kernel_cover {x : ℝ} (hx : |x| ≤ n) :
    kernel x ≤ ∑ k ∈ range (6*n+1), (7/((k:ℝ)+1))*bucket k x := by
  have hk : ⌊6*|x|⌋₊ ∈ range (6*n+1) := by
    rw [mem_range,Nat.floor_lt (by positivity)]
    push_cast;linarith
  refine le_trans ?_ (single_le_sum (fun k _ => mul_nonneg (by positivity) (bucket_nn k x)) hk)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (bucket_hit x))
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Nat.floor_le (by positivity : 0 ≤ 6*|x|),le_max_left (1:ℝ) |x|,le_max_right (1:ℝ) |x|]

theorem kernel_upper (ha : ∀ i, |a i| ≤ 5/7) :
    avg (fun s => kernel (value a s)) ≤ 14*height n*P a := by
  apply le_trans (avg_mono fun s => kernel_cover (value_bound ha s))
  rw [avg_range]
  simp only [avg_mul]
  refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (bucket_bound ha k)
    (by positivity : 0 ≤ 7/((k:ℝ)+1)))).trans ?_
  rw [← sum_mul]
  have he : ∑ k ∈ range (6*n+1), (7:ℝ)/((k:ℝ)+1) = 7*(harmonic (6*n+1):ℝ) := by
    simp [harmonic,div_eq_mul_inv,mul_sum]
  rw [he,height]
  have hP : 0 ≤ P a := prob_nn ..
  linarith only [mul_le_mul_of_nonneg_right (harmonic_le_one_add_log (6*n+1)) hP]
end EK.Strip
