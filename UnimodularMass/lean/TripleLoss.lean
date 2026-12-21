import WorstLoss
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Triples
open Info Worst
variable {s k d : ℕ}

def gapLog (s : ℕ) := (s:ℝ)/3 * log (9/8) - log 3

theorem exactLoss (hs : 0 < s) :
    (logN (A s) 0 1 (b s 0 1) + logN (A s) 0 1 (b s 0 2) + logN (A s) 0 1 (b s 3 3))/3 -
      logN (A s) 0 1 (b s 1 2) = gapLog s := by
  simp only [logN,(sameCounts hs _ _).2,leftCount hs,middleCount hs,rightCount hs,
    centerCount hs,Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,log_one,log_pow,
    log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : (2:ℝ)^s ≠ 0)]
  rw [gapLog,log_div (by norm_num) (by norm_num)]
  have a : log 9 = 2 * log 3 := by convert (log_pow (3:ℝ) 2) using 1 <;> norm_num
  have c : log 8 = 3 * log 2 := by convert (log_pow (2:ℝ) 3) using 1 <;> norm_num
  rw [a,c]
  ring

theorem exactRatio (hs : 0 < s) :
    exp ((logN (A s) 0 1 (b s 0 1) + logN (A s) 0 1 (b s 0 2) +
      logN (A s) 0 1 (b s 3 3))/3) / (fiber (A s) (Icc 0 1) (b s 1 2)).card =
      (9/8:ℝ)^((s:ℝ)/3) / 3 := by
  have pos : 0 < ((fiber (A s) (Icc 0 1) (b s 1 2)).card:ℝ) := by
    rw [(sameCounts hs _ _).2,centerCount hs]; positivity
  have e := congrArg exp (exactLoss hs)
  unfold logN at e
  rw [exp_sub,exp_log pos,gapLog,exp_sub,exp_log (by norm_num),
    mul_comm ((s:ℝ)/3)] at e
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 9/8)]
  exact e

theorem gapMem (hs : 0 < s) (rk : 6*s+1 ≤ k) (dm : 2*s+2 ≤ d) :
    gapLog s ∈ countLosses k d := by
  let Y : Fin 3 → Vec (rows s) := ![b s 0 1,b s 0 2,b s 3 3]
  let p : Fin 3 → ℝ := fun _ => 1/3
  have hp : OnSet univ p := ⟨by intros; unfold p; norm_num,fun _ e =>
    False.elim (e (mem_univ _)),by norm_num [p]⟩
  have sub : univ.image Y ⊆ (Icc (0 : Vec (width s)) 1).image (A s).mulVec := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have pos : 0 < (fiber (A s) (Icc 0 1) (Y i)).card := by
      fin_cases i <;> simp [Y,(sameCounts hs _ _).2,leftCount hs,middleCount hs,rightCount hs]
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact mem_image.mpr ⟨x,mem_filter.mp hx⟩
  refine ⟨rows s,width s,A s,0,1,b s 1 2,univ.image Y,_,⟨binaryTU _,Subset.refl _,
    by rw [tripleRank]; exact rk,by rw [(geometry s).1]; exact dm⟩,pushLaw hp Y,sub,?_,?_⟩
  · intro j
    rw [expect _ _ Y (fun y => (y j:ℝ))]
    have e := congrArg (fun z : Vec (rows s) => (z j : ℝ)) (affine s)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
    push_cast at e
    simp [Y,p,Fin.sum_univ_succ]
    linarith
  rw [expect _ _ Y (logN (A s) 0 1),← exactLoss hs]
  simp [Y,p,Fin.sum_univ_succ]
  ring

end Mass.Triples
