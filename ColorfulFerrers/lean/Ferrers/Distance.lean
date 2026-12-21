import Ferrers.Short
open Finset
noncomputable section
namespace Ferrers
variable {m : ℕ} (t : ℝ)

def wt (t : ℝ) (i j : Fin m) : ℝ :=
  if i < j then 1 / (t + ((j.val - i.val : ℕ) : ℝ)) else 0

theorem wt_nonneg (ht : 0 < t) (i j : Fin m) : 0 ≤ wt t i j := by
  unfold wt; split <;> positivity

theorem wt_sq (ht : 0 < t) (i : Fin m) : ∑ j, wt t i j ^ 2 ≤ 1 / t := by
  let f (k : ℕ) := 1 / (t + ((k - (i.val+1) : ℕ) : ℝ))
  have h (j : Fin m) : wt t i j ^ 2 ≤ f j.val - f (j.val+1) := by
    by_cases e : i < j
    · rw [wt,if_pos e]
      have l : i.val < j.val := e
      unfold f
      rw [show j.val+1-(i.val+1) = j.val-i.val by omega,
        show j.val-i.val = j.val-(i.val+1)+1 by omega,Nat.cast_add,Nat.cast_one,← add_assoc]
      let a := t + ((j.val - (i.val+1) : ℕ) : ℝ)
      have ha : 0 < a := by unfold a;positivity
      change (1/(a+1))^2 ≤ 1/a - 1/(a+1)
      field_simp
      linarith
    · rw [wt,if_neg e,zero_pow (by decide : 2 ≠ 0),sub_nonneg]
      unfold f
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_right (by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ _) (i.val+1)) _
  have eq : ∑ j : Fin m, (f j.val - f (j.val+1)) = f 0 - f m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)),sum_range_sub']
  refine (sum_le_sum (fun j _ => h j)).trans (eq.le.trans ?_)
  exact (sub_le_self _ (show 0 ≤ f m by unfold f; positivity)).trans (by simp [f])

def bill (C : Finset (Fin m)) := ∑ i, ∑ j, if i ∈ C ∧ j ∉ C then wt t i j else 0

theorem bill_le (ht : 0 < t) (C : Finset (Fin m)) :
    6 * ((wrongOnes C).card : ℝ) - t ≤ 16 * bill t C := by
  let k : ℝ := (wrongOnes C).card
  have hk : 0 ≤ k := by unfold k; positivity
  have b : 0 < t + 2*k := by positivity
  let r := fun p : Fin m × Fin m => if p.1 ∈ C ∧ p.2 ∉ C then wt t p.1 p.2 else 0
  have e : bill t C = ∑ p, r p := (Fintype.sum_prod_type r).symm
  have bound : k^2 / (t+2*k) ≤ bill t C := by
    rw [e]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (closeInv C))
      (fun a _ _ => by unfold r; split <;> [exact wt_nonneg _ ht _ _;exact le_rfl]))
    have kn : k^2 ≤ ((closeInv C).card : ℝ) := by unfold k;exact_mod_cast short_count C
    refine (div_le_div_of_nonneg_right kn b.le).trans ?_
    rw [← mul_one_div,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨i,j⟩ h
    obtain ⟨a,b',e',l⟩ := (mem_filter.mp h).2
    simp only [r,if_pos (And.intro a b'),wt,if_pos e']
    apply one_div_le_one_div_of_le (by positivity)
    have d : j.val - i.val ≤ 2 * (wrongOnes C).card := Nat.sub_le_iff_le_add'.mpr l
    exact add_le_add_right (by unfold k;exact_mod_cast d) _
  rw [div_le_iff₀ b] at bound
  change 6*k-t ≤ _
  apply le_of_mul_le_mul_right _ b
  nlinarith only [bound,sq_nonneg (2*k-t)]
end Ferrers
