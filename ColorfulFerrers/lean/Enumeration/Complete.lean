import Enumeration.Gram

/-!
# Complete colorful enumeration

We evaluate the containment probability of the distinguished tree in
two ways. Its weight and the restricted projection determinant have
matching powers of every distinguished weight.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration

section General
variable {I : Type} [Fintype I] [DecidableEq I] (V : I → Type)
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

/-- Complete enumeration with arbitrary positive vertex weights. -/
theorem weighted_mass (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) :
    mass w (fun _ => False) =
      ∏ i, ((∏ a, w i a) ^ ((∏ j ∈ univ.erase i, Fintype.card (V j)) -
        ∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) *
        (∑ a, w i a) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1))) := by
  let o : Point V := fun i => Classical.arbitrary (V i)
  let p := normal w hw
  have pos (i : I) : 0 < ∑ a, w i a :=
    sum_pos (fun a _ => hw i a) univ_nonempty
  have tot (i : I) : ∑ a, p.p i a = 1 := by
    simp only [p, normal, ← sum_div, div_self (pos i).ne']
  have h := (div_eq_iff (mass_positive w hw).ne').mp (bridge w hw o (interior o))
  rw [interior_det o p tot] at h
  apply mul_left_cancel₀ (show
      (∏ i, p.p i (o i) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1))) ≠ 0 from
    (prod_pos fun i _ => pow_pos (p.pos i _) _).ne')
  rw [← h, shell_mass, prod_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [shell_coordinate o i (w i) (hw i), mul_comm ((∏ a, w i a) ^ _), ← mul_assoc]
  simp only [p, normal, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne')]

/-- Equation (7), including singleton color classes. -/
theorem complete_mass :
    mass (V := V) (fun _ _ => 1) (fun _ => False) =
      ∏ i, (Fintype.card (V i) : ℝ) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  rw [weighted_mass V _ (fun _ _ => one_pos)]
  simp

end General

section Bipartite
variable (V : Bool → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

theorem erase_false : (univ : Finset Bool).erase false = {true} := by decide
theorem erase_true : (univ : Finset Bool).erase true = {false} := by decide

/-- Complete two-color mass with positive vertex weights. -/
theorem weighted_bipartite (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) :
    mass w (fun _ => False) =
      ((∏ a, w false a) * (∏ b, w true b)) *
      ((∑ a, w false a) ^ (Fintype.card (V true) - 1) *
        (∑ b, w true b) ^ (Fintype.card (V false) - 1)) := by
  have h (i : Bool) : Fintype.card (V i) - (Fintype.card (V i) - 1) = 1 := by
    have := Fintype.card_pos (α := V i)
    omega
  rw [weighted_mass V w hw, Fintype.prod_bool]
  simp only [erase_false, erase_true, prod_singleton, h, pow_one]
  ac_rfl

/-- The complete bipartite mass is `m^(n-1) n^(m-1)` for all positive part sizes. -/
theorem bipartite_mass :
    mass (V := V) (fun _ _ => 1) (fun _ => False) =
      (Fintype.card (V false) : ℝ) ^ (Fintype.card (V true) - 1) *
      (Fintype.card (V true) : ℝ) ^ (Fintype.card (V false) - 1) := by
  rw [complete_mass V, Fintype.prod_bool, erase_true, erase_false, prod_singleton,
    prod_singleton, mul_comm]

end Bipartite
end Ferrers.Enumeration
