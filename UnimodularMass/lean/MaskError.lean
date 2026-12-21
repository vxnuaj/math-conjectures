import LabelCoupling
import DiscardSlots
import StochasticRepair
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}

def mask (x : Labels h m) : Grid h m ℝ := fun j i => bit (x j) i

theorem maskBounds (x : Labels h m) : mask x ∈ Set.Icc 0 1 :=
  ⟨fun _ _ => Nat.cast_nonneg _,fun j i => by
    change (bit (x j) i : ℝ) ≤ 1
    exact_mod_cast bitSmall (x j) i⟩

theorem maskRow (x : Labels h m) (i : Fin h) :
    Repair.row (mask x) i = ∑ a : Label h, Dummy.number x a * bit a i := by
  simp only [Dummy.number,sum_mul,ite_mul,zero_mul,one_mul]
  rw [sum_comm]
  simp [Repair.row,mask]

theorem maskGoal (hp : Matching z S w A p L) (i : Fin h) :
    Repair.goal A p mask i = ∑ a : Label h, Dummy.mass (probs z S w) a * bit a i := by
  simp only [Dummy.mass,sum_mul,Repair.goal,Repair.row,mask,mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Label h)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← hp.matchAt j]
  exact (transferSum hp.law (fun a (ha : a ∉ univ) => False.elim (ha (mem_univ _)))
    (fun a => (bit a i:ℝ))).symm

theorem centered {n r : Label h → ℝ} (e : ∑ a, n a = ∑ a, r a) (i : Fin h) :
    |(∑ a, n a * bit a i) - ∑ a, r a * bit a i| ≤ (∑ a, |n a-r a|)/2 := by
  have v : (∑ a, (n a-r a)*((bit a i:ℝ)-1/2)) =
      (∑ a, n a * bit a i) - ∑ a, r a * bit a i := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,e]
    ring
  rw [← v,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul,show |(bit a i:ℝ)-1/2| = 1/2 by unfold bit; split <;> norm_num]
  exact le_of_eq (by ring)

theorem incidenceError (hc : Cuts S w) (hp : Matching z S w A p L)
    (dev : ∀ x ∈ A, Dummy.dev (probs z S w) x ≤ 2*E) :
    Repair.error A p (Repair.goal A p mask) mask ≤ h*E := by
  have e (x) (hx : x ∈ A) : Repair.loss (Repair.goal A p mask) (mask x) ≤ (h:ℝ)*E := by
    have b (i : Fin h) (_ : i ∈ univ) :
        |Repair.row (mask x) i-Repair.goal A p mask i| ≤ E := by
      rw [maskRow,maskGoal hp]
      refine (centered ((Dummy.numbers x).trans (Dummy.massSum (slots hc z)).symm) i).trans ?_
      exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (dev x hx)
    exact (sum_le_sum b).trans (by simp)
  exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (e x hx) (hp.law.nn x)).trans
    (by rw [← sum_mul,hp.law.norm,one_mul])
end Mass.Tables
