import AssignmentProduct
noncomputable section
open Finset Real
namespace Mass.Assignment
open Stable
variable {ι β J : Type} [Fintype ι] [Fintype J]
  {S : J → Finset β} {v : J → β → ι → ℕ} {p : J → β → ℝ} {b : ι → ℕ} {z : ι → ℝ}

theorem logPowers (hz : ∀ i, 0 < z i) (a : ι → ℕ) :
    log (powers a z) = ∑ i, (a i : ℝ) * log (z i) := by
  rw [powers,log_prod (fun i _ => (pow_pos (hz i) _).ne')]
  simp only [log_pow]

theorem meanLog (hz : ∀ i, 0 < z i) (hav : averages S p v b) :
    ∑ j, ∑ y ∈ S j, log (powers (v j y) z)*p j y = log (powers b z) := by
  simp only [logPowers hz,sum_mul]
  simp_rw [sum_comm (s := S _) (t := (univ : Finset ι))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← hav i,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def entropy (S : J → Finset β) (p : J → β → ℝ) := ∑ j, Hfin (S j) (p j)

theorem slotLower (hp : ∀ j, OnSet (S j) (p j)) (hav : averages S p v b)
    (hz : ∀ i, 0 < z i) (g : J → β → ℝ) :
    entropy S p + target S p g + log (powers b z) ≤
      ∑ j, log (form (S j) (v j) (fun y => exp (g j y)) z) := by
  rw [← meanLog hz hav,entropy,target,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [add_assoc,← sum_add_distrib]
  have pp (x : β) : 0 < powers (v j x) z := prod_pos fun i _ => pow_pos (hz i) _
  have a := Info.variational (W := fun x => exp (g j x)*powers (v j x) z) (hp j)
    (fun x _ => mul_pos (exp_pos _) (pp x))
  simp only [log_mul (exp_pos _).ne' (pp _).ne',log_exp,add_mul] at a
  exact a

variable [DecidableEq J]

theorem rewardCap (hp : ∀ j, OnSet (S j) (p j)) (hav : averages S p v b) (g : J → β → ℝ) :
    cap (Fintype.piFinset S) (counts v) (reward id g) b (exp (entropy S p + target S p g)) := by
  intro z hz
  unfold reward
  simp only [id_eq,exp_sum]
  rw [product S v (fun j y => exp (g j y))]
  have pp (j) : 0 < form (S j) (v j) (fun y => exp (g j y)) z :=
    formPos (Info.lawMember (hp j)) (fun _ _ => exp_pos _) hz _
  have cp : 0 < powers b z := prod_pos fun i _ => pow_pos (hz i) _
  rw [← log_le_log_iff (mul_pos (exp_pos _) cp) (prod_pos fun i _ => pp i),
    log_prod (fun i _ => (pp i).ne'),log_mul (exp_pos _).ne' cp.ne',log_exp]
  exact slotLower hp hav hz g
end Mass.Assignment
