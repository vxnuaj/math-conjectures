import EvenKhintchine.SliceScore
import EvenKhintchine.LayerDistance

noncomputable section
namespace EK.Slice
open Finset Cube Lattice Real

variable {n m : ℕ} {q : ℝ}

theorem odd_level (ho : Odd m) (z : Signs m) :
    ∃ j < m, |walk z| = level j := by
  obtain ⟨t,rfl⟩ := (signs m).surjective z
  have hh (i : Fin m) : sign (signs m t i) = 1-2*(if i ∈ t then (1:ℝ) else 0) := by
    by_cases h : i ∈ t <;> norm_num [EK.sign, signs,h]
  have ht : walk (signs m t) = (m:ℝ)-2*#t := by
    simp only [walk,hh,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,filter_mem_eq_inter,Finset.univ_inter]
  obtain ⟨a,ha⟩ := ho
  have hm : #t ≤ m := by simpa using card_le_univ t
  have he : (m:ℝ)=2*a+1 := by exact_mod_cast ha
  rw [ht,he]
  rcases le_or_gt #t a with h|h
  · refine ⟨a-#t,by omega,?_⟩
    have hy : (#t:ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith),level,Nat.cast_sub h]
    ring
  refine ⟨#t-(a+1),by omega,?_⟩
  have hy : (a:ℝ)+1 ≤ #t := by exact_mod_cast h
  rw [abs_of_nonpos (by linarith),level,Nat.cast_sub h]
  push_cast;ring

theorem sum_spikes (ho : Odd m) (hn : m ≤ n) (z : Signs m) :
    ∑ j ∈ range n, (spike (level j) (walk z)+spike (level j) (-walk z)) = 1 := by
  obtain ⟨j,hj,he⟩ := odd_level ho z
  rw [sum_eq_single_of_mem j (mem_range.mpr (hj.trans_le hn))]
  · have h1 := level_one j
    unfold spike
    rcases le_or_gt 0 (walk z) with h|h
    · rw [abs_of_nonneg h] at he
      rw [if_pos he,if_neg (by linarith),add_zero]
    rw [abs_of_neg h] at he
    rw [if_pos he,if_neg (by linarith),zero_add]
  intro i _ hi
  have h1 := level_one i
  have hu : level i ≠ level j := by
    intro h
    unfold level at h
    exact hi (by exact_mod_cast (show (i:ℝ)=j by linarith))
  unfold spike
  split_ifs <;> norm_num
  all_goals exfalso;apply hu;linarith [le_abs_self (walk z),neg_le_abs (walk z),
    show |walk z| ≤ level i by rw [abs_le];constructor <;> linarith]

def reverseAll (m : ℕ) := flip (n:=m) (fun _ => True)

theorem reverse_walk (z : Signs m) : walk (reverseAll m z) = -walk z := by
  rw [walk,walk,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases h : z i <;> simp [reverseAll,flip,EK.sign,h]

theorem reverse_value (a : Fin m → ℝ) (z : Signs m) :
    value a (reverseAll m z) = -value a z := by
  rw [value,value,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases h : z i <;> simp [reverseAll,flip,EK.sign,h]

theorem avg_range (n : ℕ) (f : ℕ → Signs m → ℝ) :
    avg (fun z => ∑ j ∈ range n, f j z) = ∑ j ∈ range n, avg (f j) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_levels (ho : Odd m) (hn : m ≤ n) (f : Signs m → ℝ)
    (hf : ∀ z, f (reverseAll m z) = f z) :
    avg f = 2*∑ j ∈ range n, avg (fun z => spike (level j) (walk z)*f z) := by
  have he (j : ℕ) :
      avg (fun z => spike (level j) (-walk z)*f z) =
      avg (fun z => spike (level j) (walk z)*f z) := by
    rw [avg,avg]
    congr 1
    apply Fintype.sum_equiv (reverseAll m)
    intro z
    rw [reverse_walk,hf]
  have ht (z) : f z = ∑ j ∈ range n, (spike (level j) (walk z)*f z+
      spike (level j) (-walk z)*f z) := by
    simp_rw [← add_mul,← sum_mul,sum_spikes ho hn,one_mul]
  rw [avg_congr ht,avg_range,two_mul]
  simp only [avg_add,he,sum_add_distrib]

theorem row_sum (ho : Odd (m+1)) (w : Fin (m+1) → ℝ) (u q : ℝ) :
    moment (Layer.row u w) (q+2) = 2*∑ j ∈ range (m+1), score w (level j) u q := by
  change avg (fun z => |value (Layer.row u w) z|^(q+2)) = _
  rw [avg_levels ho le_rfl _ (fun z => by rw [reverse_value,abs_neg])]
  congr 1
  refine sum_congr rfl fun j _ => avg_congr fun z => ?_
  have ht : value (Layer.row u w) z = walk z-u*value w z := by
    simp only [Layer.row,value,walk,sub_mul,one_mul,sum_sub_distrib,← mul_assoc, mul_sum]
  rw [ht]
  unfold spike
  split
  · next h => rw [h]
  · simp

theorem total_raw (hn : 3 ≤ n) (ho : Odd n) (q : ℝ) :
    raw (n-2) q = 2*((n:ℝ)-2)*total n q := by
  have hm : Odd (n-2) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-1,by omega⟩
  have h0 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n:ℝ)-2 := by linarith
  unfold raw total
  rw [avg_levels hm (Nat.sub_le n 2) _ (fun z => by rw [reverse_walk,abs_neg]),
    mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [intensity,← mul_assoc,mul_div_cancel₀ _ h2.ne',mass,expect,← avg_mul']
  apply avg_congr
  intro z
  unfold spike
  split
  · next h => rw [h,abs_of_nonneg (zero_le_one.trans (level_one j))]
  · simp

theorem total_lower (hn : 3 ≤ n) (ho : Odd n) (hq : 0 < q) (hr : q ≤ 1) :
    ((n:ℝ)-2)^(q/2) ≤ 32*((n:ℝ)-2)*total n q := by
  have hm : 0 < n-2 := by omega
  have hh := raw_moment hm (q-2)
  rw [sub_add_cancel,show r (q-2)=q/2 by unfold r;ring,total_raw hn ho] at hh
  have hg := mul_le_mul_of_nonneg_left (small_moment _ (flat_unit hm) hq hr)
    (show 0 ≤ ((n-2:ℕ):ℝ)^(q/2) by positivity)
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] at hh hg
  linarith only [hh,hg]

end EK.Slice
