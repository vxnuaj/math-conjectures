import Completion.GraphGap

/-! The two-color failure event is exactly a checkerboard. In particular
drawing with replacement introduces a factor four, even for unequal laws. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Bipartite
open Stab Article
variable {A B : Type} (E : Finset (A × B))

set_option maxHeartbeats 1200000 in
theorem failed_iff {a c : A} {b d : B} :
    failed univ (omitted E) (points A B (a,b)) (points A B (c,d)) ↔
      Rectangle E a c b d ∨ Rectangle E c a b d := by
  let P : Rel (Bits Bool) := fun z => omitted E (pick (points A B (a,b)) (points A B (c,d)) z)
  have h : Ample univ P ↔ Squares univ P := by
    refine ⟨Ample.squares,fun s => ample_iff.mpr ⟨s,?_⟩⟩
    intro _ i _ _ _
    exact at_most_one _ (by cases i <;> decide) _
  change ¬Ample univ P ↔ _
  rw [h,← not_iff_not,not_not]
  constructor
  · intro sq
    have t := sq false true (mem_univ _) (mem_univ _) Bool.false_ne_true false true false true
      (origin Bool)
    simp only [step,P,omitted,pick,points_left,points_right,update_self,
      update_of_ne Bool.false_ne_true,update_of_ne (Ne.symm Bool.false_ne_true),
      Bool.false_eq_true,↓reduceIte,le_Prop_eq] at t
    unfold Rectangle
    tauto
  intro hn i j _ _ ne s t u v x
  unfold Rectangle at hn
  cases i <;> cases j <;> try contradiction
  all_goals
    change Bool at s t u v
    cases s <;> cases t <;> cases u <;> cases v <;>
      simp only [step,P,omitted,pick,points_left,points_right,update_self,
        update_of_ne Bool.false_ne_true,update_of_ne (Ne.symm Bool.false_ne_true),
        Bool.false_eq_true,↓reduceIte,le_Prop_eq] <;> tauto

variable [Fintype A] (x : A → ℝ)

def pattern (a c : A) (b d : B) : ℝ := if Rectangle E a c b d then 1 else 0

theorem directed_product (b d : B) :
    (∑ a, ∑ c, x a * x c * pattern E a c b d) =
    (∑ a ∈ exclusiveRows E b d, x a) * ∑ c ∈ exclusiveRows E d b, x c := by
  unfold exclusiveRows
  rw [sum_filter,sum_filter,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [pattern,Rectangle]
  split_ifs <;> simp_all

theorem conditional (b d : B) :
    (∑ a, ∑ c, x a * x c * (if failed univ (omitted E) (points A B (a,b))
      (points A B (c,d)) then 1 else 0)) =
      2 * ((∑ a ∈ exclusiveRows E b d, x a) * ∑ c ∈ exclusiveRows E d b, x c) := by
  have h (a c : A) : (if failed univ (omitted E) (points A B (a,b))
      (points A B (c,d)) then (1:ℝ) else 0) = pattern E a c b d + pattern E c a b d := by
    simp only [failed_iff,pattern]
    by_cases t : Rectangle E a c b d
    · have n : ¬Rectangle E c a b d := fun u => t.1 u.2.1
      simp [t,n]
    simp [t]
  simp_rw [h,mul_add,sum_add_distrib]
  rw [← directed_product,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (x _) (x _)]

variable [Fintype B] [Nonempty A] [Nonempty B] {x : A → ℝ} {y : B → ℝ}
  (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)

theorem graph_beta :
    beta (normal (weight x y) (weight_pos hx hy)) (omitted E) =
      4 * checkDensity x y E := by
  rw [beta_eq,Stab.failure,prob,← (points A B).sum_comp,Fintype.sum_prod_type_right]
  let p := normal (weight x y) (weight_pos hx hy)
  let Z := (∑ a, x a)^2 * (∑ b, y b)^2
  have h (a c : A) (b d : B) : Stab.wt p (points A B (a,b)) * Stab.wt p (points A B (c,d)) =
      y b * y d * (x a * x c) / Z := by
    simp only [Stab.wt,Fintype.prod_bool,p,normal,weight,points_right,points_left,Z]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow]
    ring
  rw [checkDensity,← mul_div_assoc,show (4:ℝ) = 2*2 by norm_num,mul_assoc,twice,
    mul_sum,sum_div]
  refine sum_congr rfl fun b _ => ?_
  have reidx (v : Point (Label A B) → ℝ) : ∑ z, v z = ∑ d, ∑ a, v (points A B (a,d)) := by
    rw [←(points A B).sum_comp, Fintype.sum_prod_type_right]
  simp_rw [reidx]
  rw [sum_comm,mul_sum,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_left_comm,← conditional E x b d]
  simp only [mul_sum,sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [h a c b d]
  unfold Z
  ring

end Ferrers.Bipartite
