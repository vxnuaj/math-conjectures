/-
Core §17.2. Exact prices on A3 (mid B1 B1)^h mid A3,
for every positive h and every in-regime parameter pair.
-/
import Msverify.K3.Q1.Earlier.Thread
import Msverify.K3.Q1.Earlier.Master
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


namespace Extremal

def word (h : ℕ) (i : Fin (3*h+3)) : Letter :=
  if i.val = 0 ∨ i.val = 3*h+2 then a3 else if i.val%3 = 1 then mid else b1

def first (h : ℕ) : Fin (3*h+3) := ⟨1,by omega⟩
def left (h : ℕ) : Fin (3*h+3) := ⟨2,by omega⟩
def right (h : ℕ) : Fin (3*h+3) := ⟨3*h,by omega⟩
def stop (h : ℕ) : Fin (3*h+3) := ⟨3*h+1,by omega⟩
def last (h : ℕ) : Fin (3*h+3) := ⟨3*h+2,by omega⟩
def block (h : ℕ) := Iic (right h) \ Iic (first h)

variable {h : ℕ}

theorem ends (hh : 1 ≤ h) : Ends (word h) (last h) (first h) (left h) (right h) := by
  constructor
  · refine ⟨by simp [word,last,out],fun i _ => ?_⟩
    simp only [last,Fin.le_def]
    omega
  · simp [first,word,out]
  · intro i hi
    simp only [word] at hi
    simp only [first,Fin.le_def]
    split_ifs at hi <;> simp [out] at hi
    omega
  · have hn : h ≠ 0 := by omega
    simp [left,word,hn,B]
  · simp [right,word,show 3*h ≠ 0 by omega,B]
  intro i hi
  simp only [word] at hi
  simp only [left,right,Fin.le_def]
  split_ifs at hi <;> simp [B] at hi
  omega

theorem c1 (hh : 1 ≤ h) : C1 (word h) (first h) := by
  intro i hi
  exact lt_of_lt_of_le (show first h < left h by simp [first,left,Fin.lt_def])
    ((ends hh).bound i hi).1

theorem c3 (h : ℕ) : C3 (word h) (first h) (left h) := by
  intro i _
  simp only [first,left,Fin.lt_def]
  omega

def triplet (i : ℕ) := if i%3 = 0 then mid else b1

theorem repetitions (h : ℕ) (f : Letter → ℕ) :
    (∑ i : Fin (3*h), (f (triplet i.val) : ℝ)) =
      h*((f mid : ℝ)+2*(f b1 : ℝ)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ]
    simp only [Fin.sum_univ_castSucc,Fin.val_last,Fin.val_castSucc]
    rw [ih]
    norm_num [triplet,Nat.add_mod]
    ring

theorem stats (h : ℕ) (f : Letter → ℕ) :
    cnt (word h) univ f = 2*(f a3 : ℝ) + (h+1)*(f mid : ℝ) + 2*h*(f b1 : ℝ) := by
  unfold cnt
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hf (i : Fin (3*h)) :
      word h i.succ.castSucc.castSucc = triplet i.val := by
    change (if i.val+1 = 0 ∨ i.val+1 = 3*h+2 then a3 else
      if (i.val+1)%3 = 1 then mid else b1) = _
    rw [if_neg (by omega),if_congr (show (i.val+1)%3 = 1 ↔ i.val%3 = 0 by omega) rfl rfl]
    rfl
  have h0 : word h (0 : Fin (3*h+1)).castSucc.castSucc = a3 := by simp [word]
  have h1 : word h (Fin.last (3*h+1)).castSucc = mid := by
    change (if 3*h+1 = 0 ∨ 3*h+1 = 3*h+2 then a3 else
      if (3*h+1)%3 = 1 then mid else b1) = _
    rw [if_neg (by omega),if_pos (by omega)]
  have h2 : word h (Fin.last (3*h+2)) = a3 := by simp [word]
  simp only [hf,h0,h1,h2,repetitions]
  ring

theorem interior (hh : 1 ≤ h) :
    cnt (word h) (Ioo (left h) (right h)) ex + 2 = cnt (word h) univ ex := by
  let s := Ioo (left h) (right h)
  have hl : first h ∉ s := by simp [s,first,left,Fin.lt_def]
  have hs : stop h ∉ s := by simp [s,stop,right,Fin.lt_def]
  have hn : first h ≠ stop h := by simp [first,stop]; omega
  have he : cnt (word h) (insert (first h) (insert (stop h) s)) ex =
      cnt (word h) univ ex := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert,s,mem_Ioo,first,stop,left,right,Fin.ext_iff,Fin.lt_def] at hi
    simp only [word]
    split_ifs <;> simp [ex,bit,out]
    omega
  have hf : word h (first h) = mid := by simp [word,first]
  have hg : word h (stop h) = mid := by
    change (if 3*h+1 = 0 ∨ 3*h+1 = 3*h+2 then a3 else
      if (3*h+1)%3 = 1 then mid else b1) = _
    rw [if_neg (by omega),if_pos (by omega)]
  rw [← he]
  change cnt (word h) s ex + 2 = _
  rw [cnt,cnt,sum_insert (show first h ∉ insert (stop h) s by simp [hn,hl]),sum_insert hs,hf,hg]
  norm_num [ex,out,bit]
  ring

theorem prices (p : Parameters) (hh : 1 ≤ h) :
    bal (word h) univ = 4 ∧
    (t0 p (word h) (last h)).rhs = p.beta*(h+2)-1-p.alpha ∧
    (t1 p (word h) (last h) (first h) (left h) (right h)).rhs = 2*p.beta-1-p.alpha ∧
    (t1 p (word h) (last h) (first h) (left h) (right h)).pass := by
  have hv : bal (word h) univ = 4 := by
    norm_num [bal,stats,ta,tf,A,B,ex,km,t,bit,out]
    ring
  have hn : cnt (word h) univ na = 2 := by norm_num [stats,na,A,bit]
  have hk : cnt (word h) univ km + cnt (word h) (Ioo (left h) (right h)) ex + 2 -
      cnt (word h) univ tf = 2 := by
    have hx := interior hh
    norm_num [stats,tf,B,ex,km,t,bit,out] at hx ⊢
    linarith
  refine ⟨hv,?_,?_,t1_extremal (ends hh) (c1 hh) (c3 h) hv hn hk⟩
  · rw [t0_rhs,R0,hv,hn]
    norm_num [stats,km,bit]
    ring
  rw [t1_rhs,R0,hv,hn]
  linarith [congrArg (fun r => p.beta*r) hk]

theorem master_block (p : Parameters) (hh : 1 ≤ h) :
    Span (word h) (block h) ∧ Covers (word h) (block h) ∧
    Rows p (word h) (master p (word h) (last h) (block h)) ∧
    (master p (word h) (last h) (block h)).rhs = 2*p.beta-1-p.alpha ∧
    (master p (word h) (last h) (block h)).pass := by
  have he := ends hh
  have hs : Span (word h) (block h) :=
    ⟨right h,Iic (first h),B_entry he.right,.inr ⟨_,he.exit,rfl⟩,
      Iic_subset_Iic.mpr (c1 hh _ he.right).le,rfl⟩
  have hc : Covers (word h) (block h) := fun i hi =>
    mem_sdiff.mpr ⟨mem_Iic.mpr (he.bound i hi).2,fun h' => (c1 hh i hi).not_ge (mem_Iic.mp h')⟩
  have hn : cnt (word h) (block h) n3 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [block,mem_sdiff,mem_Iic,first,right,Fin.le_def] at hi
    have hz : ¬ (i.val = 0 ∨ i.val = 3*h+2) := by omega
    rw [word,if_neg hz]
    split <;> simp [n3,bit]
  have hx : cnt (word h) (Ioo (left h) (right h)) ex = cnt (word h) (block h) ex := by
    apply sum_subset
    · intro i hi
      simp only [block,mem_sdiff,mem_Ioo,mem_Iic,first,right,left,Fin.le_def,Fin.lt_def] at hi ⊢
      omega
    intro i hi ho
    have hi' : i = left h ∨ i = right h := by
      simp only [block,mem_sdiff,mem_Ioo,mem_Iic,first,right,left,Fin.le_def,Fin.lt_def,
        Fin.ext_iff] at hi ho ⊢
      omega
    rcases hi' with rfl | rfl
    · simp [ex,bit,B_entry he.left]
    simp [ex,bit,B_entry he.right]
  have hr : (master p (word h) (last h) (block h)).rhs = 2*p.beta-1-p.alpha := by
    rw [master_rhs hc,← hx,hn,mul_zero,sub_zero]
    simpa only [t1_rhs] using (prices p hh).2.2.1
  exact ⟨hs,hc,master_rows he.last hs,hr,
    ⟨master_cols he.last,by rw [hr]; linarith [p.beta_lt_one,p.beta_le_alpha]⟩⟩

end Extremal

end
end Msverify.K3.Q1.Earlier
