import SmallCaps.BinomialCount
import SmallCaps.Hybrid

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

/-! The two-magnitude family in Pinelis's 2012 preprint, (12). -/

def numer (n : ℕ) := n + (n-2)^2
def pinLevel (n : ℕ) := threshold (numer n) n
def pinRow (n : ℕ) := hybrid n 1 (((n:ℝ)-2)/(n*pinLevel n)) (1/pinLevel n)
def pinMass (n : ℕ) := ((n:ℝ)+1)/2^(n+1)

theorem pin_pos (hn : 0 < n) : 0 < pinLevel n :=
  threshold_pos (by unfold numer; omega) hn

theorem pin_square (hn : 2 ≤ n) :
    n * pinLevel n ^ 2 = (n:ℝ) + ((n:ℝ)-2)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [pinLevel,threshold_sq,mul_div_cancel₀ _ hp.ne',numer,Nat.cast_add,Nat.cast_pow,Nat.cast_sub hn]
  norm_num

theorem pin_unit (hn : 2 ≤ n) : normSq (pinRow n) = 1 := by
  have hp : 0 < n := by omega
  have ht := pin_pos hp
  rw [pinRow,normSq,Fin.sum_univ_add]
  simp only [hybrid, Fin.append_left,Fin.append_right,sum_const,card_univ,
    Fintype.card_fin,Nat.cast_one,nsmul_eq_mul,one_mul,sqrt_one,div_one]
  field_simp
  linarith only [pin_square hn]

theorem walk_max (x : Cube n) : walk x ≤ (n:ℝ) := by
  have hi (i : Fin n) (_ : i ∈ univ) : X x i ≤ 1 := by unfold X; split <;> norm_num
  simpa only [walk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using sum_le_sum hi

theorem pin_event (hn : 3 ≤ n) (x : Cube n) (y : Cube 1) :
    pinLevel n ≤ lin (pinRow n) (Fin.append x y) ↔
      (n:ℝ)-2 ≤ walk x ∧ 1 ≤ walk y := by
  have hp : 0 < n := by omega
  have ht := pin_pos hp
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hw : walk y = 1 ∨ walk y = -1 := by
    simp only [walk,Fin.sum_univ_one,X]
    split <;> simp
  rw [pinRow,hybrid_lin,Y,Nat.cast_one,sqrt_one,inv_one,one_mul]
  field_simp
  have hs := pin_square (show 2 ≤ n by omega)
  rcases hw with hw|hw
  · rw [hw]
    constructor
    · intro h
      refine ⟨?_,le_rfl⟩
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)-2 by linarith only [hn'])
      linarith only [h,hs]
    rintro ⟨h,_⟩
    linarith only [hs,mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)-2 by linarith only [hn'])]
  rw [hw]
  constructor
  · intro h
    exfalso
    linarith only [h,hs,mul_le_mul_of_nonneg_left (walk_max x)
      (show 0 ≤ (n:ℝ)-2 by linarith only [hn'])]
  rintro ⟨_,h⟩
  linarith only [h]

theorem walk_one : E (fun y : Cube 1 => if (1:ℝ) ≤ walk y then (1:ℝ) else 0) = 1/2 := by
  rw [walk_law 1 (fun z => if 1 ≤ z then (1:ℝ) else 0)]
  norm_num [bin,sum_range_succ]

theorem walk_top (hn : 0 < n) :
    E (fun x : Cube n => if (n:ℝ)-2 ≤ walk x then (1:ℝ) else 0) = ((n:ℝ)+1)/2^n := by
  rw [walk_law n (fun z => if (n:ℝ)-2 ≤ z then (1:ℝ) else 0)]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  congr 1
  have he (i : ℕ) (hi : i ∈ range l) :
      ¬ ((l+1:ℕ):ℝ)-2 ≤ 2*i-((l+1:ℕ):ℝ) := by
    have hh : (i:ℝ) < l := by exact_mod_cast mem_range.mp hi
    push_cast
    linarith only [hh]
  rw [bin,sum_range_succ,sum_range_succ,sum_eq_zero (fun i hi => by rw [if_neg (he i hi),mul_zero])]
  rw [if_pos (by push_cast; linarith),if_pos (by push_cast; linarith)]
  rw [show l.succ.choose (l+1) = 1 by exact Nat.choose_self _,← Nat.choose_symm (show l ≤ l+1 by omega),
    show l+1-l=1 by omega,Nat.choose_one_right]
  push_cast
  ring

theorem pin_prob (hn : 3 ≤ n) : upperTail (pinRow n) (pinLevel n) = pinMass n := by
  have he (x : Cube n) : E (fun y : Cube 1 =>
      if pinLevel n ≤ lin (pinRow n) (Fin.append x y) then (1:ℝ) else 0) =
      1/2*(if (n:ℝ)-2 ≤ walk x then (1:ℝ) else 0) := by
    by_cases h : (n:ℝ)-2 ≤ walk x
    · simpa only [pin_event hn,h,true_and,if_true,mul_one] using walk_one
    simp [pin_event hn,h,E]
  rw [upperTail,split_cube]
  simp_rw [he]
  rw [E_mul,walk_top (by omega),pinMass,pow_succ]
  ring

end SmallCaps.Binomial

