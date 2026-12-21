import BackwardStep
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {V : Sq n} {t a b : ℝ} {G : Param n → ℝ}

def radiusSq (n : ℕ) := 9*(n:ℝ)^3
def bonus (n m : ℕ) := 9 + 36*n*log (1 + (m:ℝ)/ridge n)
def terminal (t : ℝ) (x : Param n) := if len x ≤ radiusSq n then exp t else 1

theorem bonusPos (n m : ℕ) : 0 < bonus n m := by
  have a : 0 ≤ (m:ℝ)/ridge n := by unfold ridge; positivity
  have b := log_nonneg (show 1 ≤ 1 + (m:ℝ)/ridge n by linarith)
  unfold bonus
  positivity

theorem base (hn : 0 < n) : Certificate 0 (ridge n • (1 : Sq n)) 0 0 := by
  haveI : Invertible (ridge n) := invertibleOfNonzero (ridgePos hn).ne'
  refine ⟨strongStart hn,?_,le_rfl,le_rfl,?_,?_⟩
  · simp only [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,Nat.cast_zero,add_zero,mul_comm]
    exact le_rfl
  · simp [log_pow]
  rw [Matrix.inv_smul _ _ (by simp),invOf_eq_inv]
  simp [trace_smul,div_eq_mul_inv,mul_comm]

theorem terminalStep (hn : 0 < n) (ht : 0 ≤ t) : controls 0 t (terminal t : Param n → ℝ) := by
  refine ⟨fun x => ?_,_,_,_,base hn,fun x => ?_⟩
  · unfold terminal; split
    · exact one_le_exp_iff.mpr ht
    exact le_rfl
  let V := ridge n • (1 : Sq n)
  let u := V⁻¹ *ᵥ x
  have p := (strongStart hn).pos
  have l : 0 ≤ quad V⁻¹ x := qnn p.inv.posSemidef _
  have top : potential V 0 0 t x ≤ t := by
    have nn : 0 ≤ (n:ℝ)*len u := mul_nonneg (by positivity) (lenNN _)
    unfold potential
    unfold u at nn
    linarith only [l,mul_nonneg ht nn]
  rw [terminal]
  split
  · rw [log_exp]; exact top
  next big =>
    rw [log_one]
    apply le_of_not_gt
    intro e
    have sm := active (base hn) ht e
    have eq : x = ridge n • u := by
      have hx : V *ᵥ u = x := mulInv p _
      simpa only [V,smul_mulVec,one_mulVec] using hx.symm
    have le : len x ≤ radiusSq n := by
      rw [eq,len,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      change (n:ℝ)*len u < 1 at sm
      unfold radiusSq ridge
      unfold len at sm
      linarith only [mul_le_mul_of_nonneg_left sm.le (show 0 ≤ 9*(n:ℝ)^3 by positivity)]
    exact big le

theorem budget (hn : 0 < n) (c : Certificate m V a b) :
    potential V a b (bonus n m) 0 ≥ 1 := by
  have hr := ridgePos hn
  have e : a ≤ 2*n*log (1+(m:ℝ)/ridge n) := by
    have v := volume c.strong.pos (show 0 < ridge n + m by positivity)
      (by rw [Fintype.card_fin]; exact c.mass)
    rw [Fintype.card_fin] at v
    rw [show 1+(m:ℝ)/ridge n = (ridge n+m)/ridge n by
      rw [add_div,div_self hr.ne'],log_div (by positivity) hr.ne']
    linarith only [c.entropy,mul_le_mul_of_nonneg_left v (show 0 ≤ (2:ℝ) by norm_num)]
  have f : 2*(n:ℝ)*b ≤ 8/9 := by
    have t := c.strong.pos.inv.posSemidef.trace_nonneg
    have k : 3*b ≤ 4*(n/ridge n) := by linarith only [t,c.variance]
    have z := (le_div_iff₀ hr).mp (by rw [mul_div_assoc]; exact k : 3*b ≤ 4*n/ridge n)
    unfold ridge at z
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    linarith
  have g := mul_le_mul_of_nonneg_left f (bonusPos n m).le
  simp only [potential,mulVec_zero,len,dotProduct_zero,mul_zero,sub_zero,quad]
  unfold bonus at g ⊢
  linarith only [e,g]
end Mass.Bridge
