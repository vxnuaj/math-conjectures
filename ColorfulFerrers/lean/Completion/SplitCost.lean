import Completion.Parameters

/-! The split estimates with an arbitrary enumeration for the unordered sum.
No renormalization is made on the remaining grid. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Stab Signed

theorem cap_estimate {b t C : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C) (h : b ≤ min 1 (C*t)) :
    b ≤ (C+1)*(1-Real.exp (-t)) := by
  exact capped (le_min_iff.mp h).1 hc (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    (by rw [Real.log_exp,neg_neg]; exact (le_min_iff.mp h).2)

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (p : Law V) (o : Point V)

theorem subunit_gap (S : Rel V) (x y : Point V) (h : 0 < Hbox p o univ S)
    (hf : ¬BoxTestOn (box x y) S) :
    minor p o univ S / Hbox p o univ S ≤
      1 - ∏ i ∈ free (box x y), p.odds i (x i) (y i) := by
  rw [← price_eq]
  exact le_of_not_gt (fun hg => failed_not_pass x y S ((Signed.failed_iff x y S).mpr hf)
    (high_pass p o x y univ S (fun a b hab => by rw [show a=b from funext fun i => hab i (mem_univ _)])
      ⟨h,hg⟩))

variable {s : Finset I} {i : I} {S : Rel V}

theorem split_cost (hi : i ∈ s) (h : 0 < minor p o s S)
    (e : V i ≃ Fin (Fintype.card (V i))) :
    (∑ a, deficit p o (s.erase i) (atLabel i a S)) +
    (∑ a, ∑ b, if e a < e b then p.p i a * p.p i b * excess p o s S i a b else 0) ≤
      deficit p o s S := by
  refine le_trans (le_of_eq (congrArg (_ + ·) ?_)) (budget p o hi h)
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy (e a) (e b) with l|k|l
  · simp [l,l.not_gt]
  · obtain rfl := e.injective k
    have t := slice_pos p o hi h a
    simp only [lt_self_iff_false,↓reduceIte,zero_add,excess,charge,repeat_step,
      div_self (mul_pos t t).ne',sub_self,mul_zero]
  have flip (q : Bool) : step q i b a S = step q i a b S := by
    funext z; cases q <;> simp [step,and_comm,or_comm]
  simp only [l,l.not_gt,↓reduceIte,zero_add,excess,charge,flip]
  rw [mul_comm (p.p i b) (p.p i a),mul_comm (minor _ _ _ (atLabel i b _))]

theorem joint_cost (A B : Rel V) (ha : 0 < minor p o s A) (hb : 0 < minor p o s B)
    (hv : 0 < minor p o s (fun x => A x ∨ B x) * minor p o s (fun x => A x ∧ B x) /
      (minor p o s A * minor p o s B)) :
    deficit p o s (fun x => A x ∨ B x) + deficit p o s (fun x => A x ∧ B x) +
      crossMass p o A B s ≤ deficit p o s A + deficit p o s B -
        Real.log (minor p o s (fun x => A x ∨ B x) * minor p o s (fun x => A x ∧ B x) /
          (minor p o s A * minor p o s B)) := by
  have hp := (lt_div_iff₀ (mul_pos ha hb)).mp hv
  rw [zero_mul] at hp
  have x := pos_of_mul_pos_left hp (D_nn p o s _)
  have y := pos_of_mul_pos_right hp (D_nn p o s _)
  exact cost ha hb (ha.trans_le (kernel_bound o s p A)) (hb.trans_le (kernel_bound o s p B))
    (x.trans_le (kernel_bound o s p _)) (y.trans_le (kernel_bound o s p _)) x y
    (joint p o A B s)
end Ferrers.Article
