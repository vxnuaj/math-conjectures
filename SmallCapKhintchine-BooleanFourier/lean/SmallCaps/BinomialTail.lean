import SmallCaps.BinomialMass

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

theorem row_law (hn : 0 < n) (t : ℝ) :
    upperTail (equalRow n) t = ∑ j ∈ range (n+1), if t*√(n:ℝ) ≤ level n j then mass n j else 0 := by
  let F := fun z : ℝ => if t*√(n:ℝ) ≤ z then (1:ℝ) else 0
  have he (x : Cube n) : (if t ≤ lin (equalRow n) x then (1:ℝ) else 0) = F (walk x) := by
    have hh : lin (equalRow n) x = walk x/√(n:ℝ) := by
      rw [lin,walk,Finset.sum_div]
      unfold equalRow
      exact sum_congr rfl fun i _ => by ring
    simp only [hh,F,le_div_iff₀ (show 0 < √(n:ℝ) by positivity)]
  unfold upperTail
  simp_rw [he]
  rw [walk_law _ F,bin,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold level F mass
  split <;> simp

theorem level_mono (n : ℕ) : Monotone (level n) := by
  intro i j hij
  unfold level
  linarith only [show (i:ℝ) ≤ j from Nat.cast_le.mpr hij]

theorem row_boundary (hn : 0 < n) (t : ℝ) :
    upperTail (equalRow n) t = 0 ∨
    ∃ j ≤ n, t*√(n:ℝ) ≤ level n j ∧
      upperTail (equalRow n) t = ∑ i ∈ Ico j (n+1), mass n i := by
  rw [row_law hn]
  by_cases he : ∃ j : ℕ, j ≤ n ∧ t*√(n:ℝ) ≤ level n j
  · right
    let j := Nat.find he
    obtain ⟨hi,hu⟩ := Nat.find_spec he
    refine ⟨j,hi,hu,?_⟩
    rw [← Finset.sum_filter]
    congr 1
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    exact ⟨fun h => ⟨Nat.find_min' he ⟨by omega,h.2⟩,h.1⟩,
      fun h => ⟨h.2,hu.trans (level_mono n h.1)⟩⟩
  left
  apply sum_eq_zero
  intro j hj
  rw [if_neg (fun h => he ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),h⟩)]

theorem lattice_moment (hj : j ≤ n) :
    (∑ i ∈ Ico j (n+1), level n i * mass n i) = (j:ℝ) * mass n j := by
  let f := fun i : ℕ => (i:ℝ) * mass n i
  have he (i : ℕ) (hi : i ∈ Ico j (n+1)) : level n i * mass n i = -(f (i+1)-f i) := by
    unfold f level
    push_cast
    linarith only [mass_right (Nat.le_of_lt_succ (mem_Ico.mp hi).2)]
  rw [sum_congr rfl he,sum_neg_distrib,sum_Ico_sub f (by omega)]
  simp only [f,mass,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,
    zero_div,mul_zero,zero_sub,neg_neg]

theorem lattice_markov (hj : j ≤ n) :
    level n j * (∑ i ∈ Ico j (n+1), mass n i) ≤ (j:ℝ)*mass n j := by
  rw [← lattice_moment hj,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (level_mono n (mem_Ico.mp hi).1) (mass_nn _ _)

theorem bound_factor (ht : 0 < t) (hk : t*√(n:ℝ) ≤ level n j) (hn : 16 ≤ √(n:ℝ)) :
    2*(j:ℝ) ≤ level n j*√(n:ℝ)*(1/t+1/16) := by
  have hs : 0 < √(n:ℝ) := by linarith only [hn]
  have hp : 0 < level n j := (mul_pos ht hs).trans_le hk
  have he : (n:ℝ) ≤ level n j*√(n:ℝ)/t := by
    rw [le_div_iff₀ ht]
    have hi := mul_le_mul_of_nonneg_right hk hs.le
    rw [mul_assoc,← sq,sq_sqrt (by positivity)] at hi
    linarith only [hi]
  rw [mul_add,mul_one_div,mul_one_div]
  unfold level at *
  linarith only [he,mul_le_mul_of_nonneg_left hn hp.le]

theorem walk_bound (ht : 0 < t) (hn : 256 ≤ n)
    (hx : 2*x*((n:ℝ)+1) ≤ n*t^2-1) :
    upperTail (equalRow n) t * exp x ≤ 81/200*(1/t+1/16) := by
  have hn' : 0 < n := by omega
  have hs : 16 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    norm_num
    exact_mod_cast hn)
  rcases row_boundary hn' t with h|⟨j,hj,hk,he⟩
  · rw [h,zero_mul]; positivity
  have hp := (mul_pos ht (show 0 < √(n:ℝ) by positivity)).trans_le hk
  have hj' : (n+1)/2 ≤ j := by
    have hu : n ≤ 2*j := by exact_mod_cast (sub_nonneg.mp hp.le)
    omega
  have hl : x ≤ exponent n j := by
    rw [exponent,le_div_iff₀ (by positivity)]
    have hi := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow,sq_sqrt (by positivity)] at hi
    linarith only [hi,hx]
  have hm := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl)
    (mul_nonneg (mass_nn n j) (sqrt_nonneg (n:ℝ)))).trans (weighted_atom (by omega) hj' hj)
  have hf := bound_factor ht hk hs
  rw [he]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right (lattice_markov hj) (exp_pos x).le,
    mul_le_mul_of_nonneg_right hf (mul_nonneg (mass_nn n j) (exp_pos x).le),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ level n j*(1/t+1/16) by positivity)]

end SmallCaps.Binomial

